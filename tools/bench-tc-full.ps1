# Полный бенчмарк с GC-данными через встроенный bench-режим
# Использование: powershell tools/bench-tc-full.ps1

param(
    [int[]]$ChainLengths = @(200, 400, 600)
)

$ErrorActionPreference = "Stop"

# Функция для парсинга вывода bench-режима
function Parse-BenchOutput {
    param(
        [string]$Output
    )

    $result = @{}

    # Facts: 20300 (base 20300 + derived 20100)
    if ($Output -match "Facts:\s*(\d+).*?derived\s*(\d+)") {
        $result.TotalFacts = [int]$matches[1]
        $result.DerivedFacts = [int]$matches[2]
    }

    # Time: 1054 ms
    if ($Output -match "Time:\s*(\d+)\s*ms") {
        $result.ElapsedMs = [int]$matches[1]
    }

    # Facts/sec: 19259.962049
    if ($Output -match "Facts/sec:\s*([\d.]+)") {
        $result.FactsPerSec = [double]$matches[1]
    }

    # Allocated: 1406047072 bytes
    if ($Output -match "Allocated:\s*(\d+)\s*bytes") {
        $result.AllocatedBytes = [long]$matches[1]
    }

    # GC0: 84 collections
    if ($Output -match "GC0:\s*(\d+)") {
        $result.GC0 = [int]$matches[1]
    }

    # GC1: 11 collections
    if ($Output -match "GC1:\s*(\d+)") {
        $result.GC1 = [int]$matches[1]
    }

    # GC2: 3 collections
    if ($Output -match "GC2:\s*(\d+)") {
        $result.GC2 = [int]$matches[1]
    }

    return $result
}

# Основной цикл
$results = @()

Write-Host "========================================================================"
Write-Host "TC Benchmark: Transitive Closure Performance (with GC data)"
Write-Host "========================================================================"
Write-Host ""

foreach ($k in $ChainLengths) {
    Write-Host ("Testing chain length k={0}..." -f $k)

    try {
        # Запускаем bench-режим
        $output = & dotnet run -c Release --project src -- bench $k 2>&1 | Out-String

        # Парсим результаты
        $stats = Parse-BenchOutput -Output $output

        if ($stats.TotalFacts) {
            Write-Host (("  [OK] k={0}: {1} facts in {2} ms = {3} facts/sec" -f $k, $stats.TotalFacts, $stats.ElapsedMs, [math]::Round($stats.FactsPerSec, 1)))
            Write-Host (("       Allocated: {0} MB, GC: {1}/{2}/{3}" -f [math]::Round($stats.AllocatedBytes / 1MB, 1), $stats.GC0, $stats.GC1, $stats.GC2))

            $results += $stats
        } else {
            Write-Host "  [FAIL] Failed to parse stats"
            Write-Host ("  Output: {0}" -f $output)
        }
    }
    catch {
        Write-Host ("  [ERROR] {0}" -f $_)
    }

    Write-Host ""
}

# Выводим сводку в таблице
Write-Host "========================================================================"
Write-Host "SUMMARY"
Write-Host "========================================================================"
Write-Host ""
Write-Host "k`tFacts`tTime(ms)`tFacts/sec`tAlloc(MB)`tGC0`tGC1`tGC2"
Write-Host "-" * 80

foreach ($r in $results) {
    $allocMB = [math]::Round($r.AllocatedBytes / 1MB, 1)
    $k = [math]::Round($r.TotalFacts / 1000.0, 1)
    $fps = [math]::Round($r.FactsPerSec, 0)
    Write-Host ("{0}k`t{1}`t{2}`t{3}`t{4}`t{5}`t{6}`t{7}" -f $k, $r.TotalFacts, $r.ElapsedMs, $fps, $allocMB, $r.GC0, $r.GC1, $r.GC2)
}

Write-Host ""
Write-Host "========================================================================"
Write-Host "Analysis"
Write-Host "========================================================================"
Write-Host ""

# Анализ тренда
if ($results.Count -ge 2) {
    $ratio1 = $results[1].FactsPerSec / $results[0].FactsPerSec
    $ratio2 = $results[2].FactsPerSec / $results[1].FactsPerSec
    Write-Host ("Facts/sec ratio: {0:F2}x (k200->k400), {1:F2}x (k400->k600)" -f $ratio1, $ratio2)
    Write-Host ""

    if ($ratio1 -lt 0.95 -and $ratio2 -lt 0.95) {
        Write-Host "Trend: SUPERLINEAR degradation (likely GC-driven)"
    } elseif ($ratio1 -lt 1.05 -and $ratio2 -lt 1.05) {
        Write-Host "Trend: LINEAR scaling"
    } else {
        Write-Host "Trend: SUBLINEAR (improving efficiency)"
    }
}

Write-Host ""
