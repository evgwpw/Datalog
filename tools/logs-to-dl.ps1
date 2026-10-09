# logs-to-dl.ps1 — конвертер Serilog JSON-логов в CSV-факты для Datalog (2027).
#
# Вход:  каталог с log-*.txt (JSON-lines, поля @Timestamp/Level/Message/Fields/...)
# Выход: <out>\log_event.csv, http_call.csv, sql_cmd.csv, queue_alert.csv
#        (в каталоге каждого исходного файла: примеры/факты не смешиваются по дням)
#
# Timestamp нормализуется в epoch-секунды (Int) — для окон/сравнений в Datalog.
# Предикаты:
#   log_event(ts, level, source)        — каждая строка лога
#   http_call(ts, method, host, status, ms)  — HttpClient RequestEnd (Fields)
#   sql_cmd(ts, proc, elapsed_ms, thread)    — EF Core Executed DbCommand
#   queue_alert(ts, queue, host, reason, last_processed) — ERS-мониторинг Warning
#
# Использование:
#   powershell -File tools/logs-to-dl.ps1 -LogDir C:\temp\Logs\request.dev.rual.ru_ers -OutDir tmp_logs

param(
    [Parameter(Mandatory = $true)][string]$LogDir,
    [Parameter(Mandatory = $true)][string]$OutDir
)

$ErrorActionPreference = 'Stop'
$inv = [System.Globalization.CultureInfo]::InvariantCulture
if (-not (Test-Path $OutDir)) { New-Item -ItemType Directory -Path $OutDir | Out-Null }

function ConvertTo-Epoch([string]$ts) {
    # "2026-09-01T09:37:52.6447487+03:00" -> epoch-секунды (Int)
    try {
        $dt = [DateTimeOffset]::Parse($ts)
        return [int64]$dt.ToUnixTimeSeconds()
    } catch { return 0 }
}

function CsvSafe([string]$s) {
    if ($null -eq $s) { return '' }
    if ($s -match '[",\r\n]') { return '"' + ($s -replace '"', '""') + '"' }
    return $s
}

$logEvents  = New-Object System.Collections.Generic.List[string]
$httpCalls  = New-Object System.Collections.Generic.List[string]
$sqlCmds    = New-Object System.Collections.Generic.List[string]
$queueAlerts = New-Object System.Collections.Generic.List[string]

# Заголовки
$logEvents.Add('ts,level,source')
$httpCalls.Add('ts,method,host,status,ms')
$sqlCmds.Add('ts,proc,elapsed_ms,thread')
$queueAlerts.Add('ts,queue,host,reason,last_processed')

$files = Get-ChildItem -Path $LogDir -Filter '*.txt' | Sort-Object Name
$totalLines = 0
$badLines = 0

foreach ($f in $files) {
    foreach ($line in [IO.File]::ReadLines($f.FullName)) {
        if ([string]::IsNullOrWhiteSpace($line)) { continue }
        $totalLines++
        try {
            $j = $line | ConvertFrom-Json
        } catch { $badLines++; continue }

        $ts = ConvertTo-Epoch $j.'@Timestamp'
        $level = if ($j.Level) { $j.Level } else { 'Unknown' }
        # Fields — строка в одинарных кавычках (не JSON): разбираем regex'ом по сырой строке
        $source = ''
        if ($line -match "'SourceContext':'([^']+)'") { $source = $matches[1] }
        $logEvents.Add(('{0},{1},{2}' -f $ts, (CsvSafe $level), (CsvSafe $source)))

        # HTTP: MessageTemplate 'End processing HTTP request...' + Fields HttpMethod/Uri/StatusCode/ElapsedMilliseconds
        if ($j.MessageTemplate -like 'End processing HTTP request*') {
            $method = ''; $uri = ''; $status = 0; $ms = 0
            if ($line -match "'HttpMethod':'([^']+)'") { $method = $matches[1] }
            if ($line -match "'Uri':'([^']+)'") { $uri = $matches[1] }
            if ($j.StatusCode) { $status = [int]$j.StatusCode }
            if ($line -match "'ElapsedMilliseconds':([0-9.]+)") { $ms = [double]::Parse($matches[1], $inv).ToString("F3", $inv) }
            $uriHost = ''
            try { $uriHost = ([Uri]$uri).Host } catch { $uriHost = $uri }
            if ($method -ne '') {
                $httpCalls.Add(('{0},{1},{2},{3},{4}' -f $ts, $method, (CsvSafe $uriHost), $status, $ms))
            }
        }

        # SQL: MessageTemplate 'Executed DbCommand...' + Fields commandText/elapsed/ThreadId
        if ($j.MessageTemplate -like 'Executed DbCommand*') {
            $proc = ''; $elapsed = 0; $thread = 0
            if ($line -match "'commandText':'EXECUTE\s+\[?dbo\]?\.?\[?(\w+)") { $proc = $matches[1] }
            elseif ($line -match "'commandText':'(\w+)\s+(\w+)") { $proc = ($matches[1] + ' ' + $matches[2]) }
            if ($line -match "'elapsed':'?([0-9]+)") { $elapsed = [int]$matches[1] }
            if ($line -match "'ThreadId':(\d+)") { $thread = [int]$matches[1] }
            if ($proc -ne '') {
                $sqlCmds.Add(('{0},{1},{2},{3}' -f $ts, (CsvSafe $proc), $elapsed, $thread))
            }
        }

        # Queue alert: Message 'ERS предупреждение от мониторинга: ...'
        if ($j.Message -like 'ERS предупреждение*' -or $j.MessageTemplate -like 'ERS предупреждение*') {
            # Message: "No processing for 59 minutes; Low processing rate: 0,02 < 1" | Queue: "request.create" | ...
            $reason = ''; $queue = ''; $alertHost = ''; $lastProc = ''
            $q = [char]34
            # первый закавыченный сегмент после ': ' = причина
            $reasonRe  = ': ' + $q + '([^' + $q + ']+)'
            $queueRe   = 'Queue: ' + $q + '([^' + $q + ']+)'
            $hostRe    = 'Host: ' + $q + '([^' + $q + ']+)'
            $lastRe    = 'Last Processed: ' + $q + '([^' + $q + ']*)'
            if ($j.Message -match $reasonRe)  { $reason = $matches[1] }
            if ($j.Message -match $queueRe)   { $queue = $matches[1] }
            if ($j.Message -match $hostRe)    { $alertHost = $matches[1] }
            if ($j.Message -match $lastRe)    { $lastProc = $matches[1] }
            $queueAlerts.Add(('{0},{1},{2},{3},{4}' -f $ts, (CsvSafe $queue), (CsvSafe $alertHost), (CsvSafe $reason), (CsvSafe $lastProc)))
        }
    }
}

[IO.File]::WriteAllLines((Join-Path $OutDir 'log_event.csv'),  $logEvents)
[IO.File]::WriteAllLines((Join-Path $OutDir 'http_call.csv'),  $httpCalls)
[IO.File]::WriteAllLines((Join-Path $OutDir 'sql_cmd.csv'),    $sqlCmds)
[IO.File]::WriteAllLines((Join-Path $OutDir 'queue_alert.csv'), $queueAlerts)

Write-Host ("done: {0} lines, {1} bad, {2} events / {3} http / {4} sql / {5} alerts" -f `
    $totalLines, $badLines, ($logEvents.Count - 1), ($httpCalls.Count - 1), ($sqlCmds.Count - 1), ($queueAlerts.Count - 1))
Write-Host ("out: {0}" -f $OutDir)


