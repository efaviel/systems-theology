# Native replay. All scratch files stay in this research directory.
param([switch]$SkipNine, [switch]$ExtendNine)
if ($SkipNine -and $ExtendNine) { throw 'Choose either SkipNine or ExtendNine' }
$ErrorActionPreference = 'Stop'
$researchDir = (Resolve-Path -LiteralPath (Join-Path $PSScriptRoot '..\..\..\..')).Path

$root = $researchDir
$here = Join-Path $root 'formal\ddf-explorations\ThreeProblems\DeckGraphs'
if ($PSScriptRoot -ine $here) { throw 'Unexpected research directory' }
$oldTemp = $env:TEMP
$oldTmp = $env:TMP
Push-Location -LiteralPath $here
try {
    $scratch = Join-Path $here '.build'
    [void][IO.Directory]::CreateDirectory($scratch)
    $env:TEMP = $env:TMP = $scratch
    $exe = Join-Path $scratch 'height2.exe'
    & clang++ -std=c++20 -O3 -march=native -Wall -Wextra census.cpp -o $exe
    if ($LASTEXITCODE -ne 0) { throw 'Census compilation failed' }
    $jobs = @(@(4,5,7), @(5,6,9), @(6,7,11), @(7,12,13), @(8,13,14))
    if (!$SkipNine) { $jobs += ,@(9,15,15) }
    $files = @()
    foreach ($job in $jobs) {
        $file = Join-Path $scratch "run$($job[0]).txt"
        & $exe @job | Tee-Object -FilePath $file
        if ($LASTEXITCODE -ne 0) { throw "Census failed for k=$($job[0])" }
        $files += $file
    }
    if ($ExtendNine) {
        $file = Join-Path $scratch 'run9extended.txt'
        & $exe 9 16 16 -6 | Tee-Object -FilePath $file
        if ($LASTEXITCODE -ne 0) { throw 'Extended size-nine search failed' }
        $files += $file
    }
    & python -B audit.py @files
    if ($LASTEXITCODE -ne 0) { throw 'Independent count audit failed' }
    & python -B generate.py --check
    if ($LASTEXITCODE -ne 0) { throw 'Generated certificate check failed' }
    & python -B verify.py
    if ($LASTEXITCODE -ne 0) { throw 'Independent bounded witness checks failed' }
} finally {
    Pop-Location
    $env:TEMP = $oldTemp
    $env:TMP = $oldTmp
}
