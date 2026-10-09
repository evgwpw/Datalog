<#
.SYNOPSIS
  Надёжный прогон тестов проекта Datalog.

.DESCRIPTION
  В этом окружении наблюдались «зависания» dotnet test. Диагностика (02.10.2026):
  это НЕ дефект кода и НЕ REPL/stdin (все тесты в одном модуле Datalog.Tests =
  одна xUnit-коллекция → выполняются ПОСЛЕДОВАТЕЛЬНО, гонки Console нет). Причина —
  НАЛОЖЕНИЕ прогонов: если предыдущий dotnet test был прерван/ушёл в фон, его
  testhost.exe продолжает держать Datalog.Tests.dll, и следующий dotnet test виснет
  на блокировке файла (а повисший testhost потом «access denied» на kill из-за AV).

  Скрипт устраняет это: (1) добивает застрявшие testhost от прошлых прогонов ПЕРЕД
  стартом; (2) ставит session-timeout, чтобы в худшем случае прогон падал, а не висел
  вечно. Не запускай два прогона параллельно.

.EXAMPLE
  powershell -File tools/run-tests.ps1
  powershell -File tools/run-tests.ps1 --filter "FullyQualifiedName~MagicSets"
#>
param([Parameter(ValueFromRemainingArguments = $true)] [string[]] $Extra)

$ErrorActionPreference = 'SilentlyContinue'

# 1. Добить застрявшие testhost от прерванных/наложенных прогонов (не трогаем
#    dotnet build-серверы — только тест-хост, который держит Datalog.Tests.dll).
Get-Process -Name testhost | Stop-Process -Force
Start-Sleep -Milliseconds 500

# 2. Прогон с запасом по времени (session-timeout = safety net против реального
#    зависания; обычный прогон укладывается в ~30 с).
$sln = Join-Path $PSScriptRoot '..\Datalog.slnx'
dotnet test $sln -- RunConfiguration.TestSessionTimeout=300000 @Extra
exit $LASTEXITCODE
