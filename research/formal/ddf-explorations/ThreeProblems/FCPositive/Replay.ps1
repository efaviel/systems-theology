# Compile and replay the exact FC certificates on native Windows.
# The only dependencies are clang++, a Windows C++ runtime and Python 3.10+.
# Use -Suite Tests for the exhaustive small-cube and bad-certificate checks.
# Use -Regenerate to run a fresh search and compare every tree token.
param([ValidateSet('All','Tests','Priority','DegreeSeven','TwentyA','TwentyB')]
      [string]$Suite='All', [switch]$Regenerate)
$ErrorActionPreference = 'Stop'
$researchDir = (Resolve-Path -LiteralPath (Join-Path $PSScriptRoot '..\..\..\..')).Path

$root = $researchDir
$base = Join-Path $root 'formal\ddf-explorations\ThreeProblems\FCPositive'
if ($PSScriptRoot -ine $base) {throw 'Run this script from its directory in the research library.'}
$oldTemp, $oldTmp, $oldExe = $env:TEMP, $env:TMP, $env:FC_PROOF
Push-Location -LiteralPath $base
try {
    $work = [IO.Directory]::CreateDirectory((Join-Path $base '.build')).FullName
    $env:TEMP = $work
    $env:TMP = $work
    $env:FC_PROOF = "proof-$PID.exe"
    $exe = Join-Path $work $env:FC_PROOF
    & clang++ -std=c++20 -O3 -march=native proof.cpp -o $exe
    if ($LASTEXITCODE -ne 0) { throw 'Compilation failed' }
    if ($Suite -in @('All','Tests')) {
        & python -B selftest.py
        if ($LASTEXITCODE -ne 0) { throw 'Small-cube comparison failed' }
    }
    $files = [ordered]@{
        Priority = 'priority.json.gz'
        DegreeSeven = 'degreeSeven.json.gz'
        TwentyA = 'twentyA.json.gz'
        TwentyB = 'twentyB.json.gz'
    }
    foreach ($key in $files.Keys) {
        if ($Suite -notin @('All', $key)) { continue }
        $file = $files[$key]
        $action = if ($Regenerate) { 'regenerate' } else { 'replay' }
        Write-Output "$action $file"
        & python -B records.py $action $file
        if ($LASTEXITCODE -ne 0) { throw "Replay failed for $file" }
    }
} finally {
    $env:TEMP = $oldTemp
    $env:TMP = $oldTmp
    $env:FC_PROOF = $oldExe
    Pop-Location
}
