# Native Windows replay for the three seeded experiments.
param([ValidateSet('all','marker','blocks','trade','controls')][string]$Mode='all')
$ErrorActionPreference='Stop'
$researchDir = (Resolve-Path -LiteralPath (Join-Path $PSScriptRoot '..\..\..\..')).Path

$root=$researchDir
$here=Join-Path $root 'formal\ddf-explorations\ThreeProblems\DeckGraphs'
if($PSScriptRoot -ine $here) { throw 'Unexpected experiment directory' }
$oldTemp=$env:TEMP
$oldTmp=$env:TMP
Push-Location -LiteralPath $here
try {
    $scratch=Join-Path $here '.build'
    [void][IO.Directory]::CreateDirectory($scratch)
    $env:TEMP=$env:TMP=$scratch
    $exe=Join-Path $scratch 'side-experiments.exe'
    & clang++ -std=c++20 -O3 -march=native -Wall -Wextra experiments.cpp -o $exe
    if($LASTEXITCODE -ne 0){throw 'Compilation failed'}
    $modes=@('controls')
    if($Mode -eq 'all'){$modes+=@('blocks','marker','trade')}
    elseif($Mode -ne 'controls'){$modes+=$Mode}
    foreach($name in $modes){
        & $exe $name | Tee-Object -FilePath (Join-Path $scratch "side-$name.log")
        if($LASTEXITCODE -ne 0){throw "Experiment $name failed"}
    }
} finally {
    Pop-Location
    $env:TEMP=$oldTemp
    $env:TMP=$oldTmp
}
