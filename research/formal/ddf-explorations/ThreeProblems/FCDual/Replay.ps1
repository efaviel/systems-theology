# Reconstruct the nine-point certificates and their ten-point embeddings.
# With no arguments the targets are the 77 ten-point subjects in FCPositive.
param([string[]]$Cases = @(), [switch]$ShowMaps)
$ErrorActionPreference = 'Stop'
$researchDir = (Resolve-Path -LiteralPath (Join-Path $PSScriptRoot '..\..\..\..')).Path

$root = $researchDir
$base = Join-Path $root 'formal\ddf-explorations\ThreeProblems\FCDual'
if ($PSScriptRoot -ine $base) {throw 'Run this script from its directory in the research library.'}
$inputs = @()
if ($Cases.Count) {
    $inputs += '--cases'
    foreach ($file in $Cases) {
        $inputs += (Resolve-Path -LiteralPath $file).Path
    }
}
if ($ShowMaps) { $inputs += '--show-maps' }
$oldTemp, $oldTmp = $env:TEMP, $env:TMP
Push-Location -LiteralPath $base
try {
    $work = [IO.Directory]::CreateDirectory((Join-Path $base '.build')).FullName
    $env:TEMP = $work
    $env:TMP = $work
    $exe = Join-Path $work "root-$PID.exe"
    & clang++ -std=c++20 -O3 -march=native -Wall -Wextra -Werror RootVerifier.cpp -o $exe
    if ($LASTEXITCODE -ne 0) { throw 'Compilation failed' }
    & python -B NineCover.py --verifier $exe @inputs
    if ($LASTEXITCODE -ne 0) { throw 'Nine-point replay failed' }
} finally {
    $env:TEMP = $oldTemp
    $env:TMP = $oldTmp
    Pop-Location
}

