$ErrorActionPreference='Stop'
$researchDir = (Resolve-Path -LiteralPath (Join-Path $PSScriptRoot '..\..\..\..')).Path

$root=$researchDir
$here=Join-Path $root 'formal\ddf-explorations\ThreeProblems\DeckFour'
if ($PSScriptRoot -ine $here) {throw 'Run this script from its directory in the research library.'}
$build=Join-Path $here '.build'
$savedTemp=$env:TEMP
$savedTmp=$env:TMP
Push-Location -LiteralPath $here
try {
    [void][IO.Directory]::CreateDirectory($build)
    $env:TEMP=$build
    $env:TMP=$build
    & python -B HigherChecks.py
    if($LASTEXITCODE -ne 0){throw 'Quotient generation failed'}
    $exe=Join-Path $build 'higher.exe'
    & clang++ -std=c++20 -O2 HigherCheck.cpp -o $exe
    if($LASTEXITCODE -ne 0){throw 'Clang compilation failed'}
    Get-Content -Raw -LiteralPath (Join-Path $build 'eight-quotients.txt') | & $exe
    if($LASTEXITCODE -ne 0){throw 'Weight comparisons failed'}
} finally {
    $env:TEMP=$savedTemp
    $env:TMP=$savedTmp
    Pop-Location
}
