# Бенчмарк Transitive Closure (TC): измерение производительности горячего пути
# Использование: powershell tools/bench-tc.ps1 [-ChainLengths 200,400,600] [-Timeout 300000] [-MaxFacts 20000000]

param(
    [int[]]$ChainLengths = @(200, 400, 600),
    [int]$Timeout = 300000,
    [int]$MaxFacts = 20000000,
    [string]$ProjectDir = "."
)

$ErrorActionPreference = "Stop"

# Функция для генерации .dl файла с цепочкой edge
function Generate-ChainDL {
    param(
        [int]$K,
        [string]$OutputFile
    )

    $sb = [System.Text.StringBuilder]::new()

    # Правила
    [void]$sb.AppendLine(("% Transitive Closure: edge chain of length {0}" -f $K))
    [void]$sb.AppendLine("% reach(X,Y) :- edge(X,Y).")
    [void]$sb.AppendLine("% reach(X,Y) :- edge(X,Z), reach(Z,Y).")
    [void]$sb.AppendLine()
    [void]$sb.AppendLine("reach(X,Y) :- edge(X,Y).")
    [void]$sb.AppendLine("reach(X,Y) :- edge(X,Z), reach(Z,Y).")
    [void]$sb.AppendLine()
    [void]$sb.AppendLine(("% Facts: edge(0,1), edge(1,2), ..., edge({0},{1})" -f ($K-1), $K))

    # Факты: цепочка edge
    for ($i = 0; $i -lt $K; $i++) {
        $j = $i + 1
        [void]$sb.AppendLine(("edge({0}, {1})." -f $i, $j))
    }

    $content = $sb.ToString()
    [IO.File]::WriteAllText($OutputFile, $content)
}

# Функция для парсинга вывода и извлечения статистики
function Parse-Stats {
    param(
        [string]$Output
    )

    # Ищем строку вида: "Статистика: страт: ..., итераций: ..., фактов всего: X (выведено Y), время: Z мс, хеш: ..."
    $pattern = "Статистика:.*?фактов всего: (\d+) \(выведено (\d+)\), время: (\d+) мс"

    if ($Output -match $pattern) {
        return @{
            TotalFacts = [int]$matches[1]
            DerivedFacts = [int]$matches[2]
            ElapsedMs = [int]$matches[3]
        }
    }

    return $null
}

# Основной цикл бенчмарков
$results = @()

Write-Host "=" * 70
Write-Host "TC Benchmark: Transitive Closure Performance"
Write-Host "=" * 70
Write-Host "Timeout: $Timeout ms, MaxFacts: $MaxFacts"
Write-Host ""

foreach ($k in $ChainLengths) {
    Write-Host ("Testing chain length k={0}..." -f $k)

    # Генерируем .dl файл
    $tempFile = [IO.Path]::Combine([IO.Path]::GetTempPath(), ("bench_tc_{0}.dl" -f $k))
    Generate-ChainDL -K $k -OutputFile $tempFile

    Write-Host ("  Generated: {0}" -f $tempFile)

    # Запускаем бенчмарк
    try {
        Write-Host ("  Running: dotnet run -c Release --project src -- run {0} --stats --max-facts {1} --timeout-ms {2}" -f $tempFile, $MaxFacts, $Timeout)

        # Запускаем и ловим вывод
        $output = & dotnet run -c Release --project src -- run $tempFile --stats --max-facts $MaxFacts --timeout-ms $Timeout 2>&1 | Out-String

        # Парсим результаты
        $stats = Parse-Stats -Output $output

        if ($stats) {
            $totalFacts = $stats.TotalFacts
            $elapsedMs = $stats.ElapsedMs
            $factsPerSec = if ($elapsedMs -gt 0) { [math]::Round(($totalFacts * 1000.0) / $elapsedMs, 1) } else { 0 }

            Write-Host ("  [OK] k={0}: {1} facts in {2} ms = {3} facts/sec" -f $k, $totalFacts, $elapsedMs, $factsPerSec)

            $results += @{
                K = $k
                TotalFacts = $totalFacts
                ElapsedMs = $elapsedMs
                FactsPerSec = $factsPerSec
                Success = $true
            }
        } else {
            Write-Host "  [FAIL] Failed to parse stats from output"
            Write-Host ("  Output: {0}" -f $output)

            $results += @{
                K = $k
                Success = $false
                Error = "Failed to parse stats"
            }
        }
    }
    catch {
        Write-Host ("  [ERROR] {0}" -f $_)
        $results += @{
            K = $k
            Success = $false
            Error = $_.Exception.Message
        }
    }
    finally {
        # Очищаем временный файл
        if (Test-Path $tempFile) {
            Remove-Item $tempFile
        }
    }

    Write-Host ""
}

# Выводим сводку
Write-Host "=" * 70
Write-Host "SUMMARY"
Write-Host "=" * 70
Write-Host ""
Write-Host "k`tFacts`tTime(ms)`tFacts/sec"
Write-Host "-" * 50

foreach ($r in $results) {
    if ($r.Success) {
        Write-Host ("{0}`t{1}`t{2}`t{3}" -f $r.K, $r.TotalFacts, $r.ElapsedMs, $r.FactsPerSec)
    } else {
        Write-Host ("{0}`tFAILED`t`t{1}" -f $r.K, $r.Error)
    }
}

Write-Host ""
Write-Host "=" * 70
