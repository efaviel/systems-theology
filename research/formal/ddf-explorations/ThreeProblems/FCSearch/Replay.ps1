# Run after FCExact/verify.py. The flow trees are replayed by FCPositive/Replay.ps1.
param([switch]$CompareOnly)
$ErrorActionPreference = 'Stop'
$researchDir = (Resolve-Path -LiteralPath (Join-Path $PSScriptRoot '..\..\..\..')).Path

$root = $researchDir
$base = Join-Path $root 'formal\ddf-explorations\ThreeProblems\FCSearch'
if ($PSScriptRoot -ine $base) {throw 'Run this script from its directory in the research library.'}
$oldTemp, $oldTmp = $env:TEMP, $env:TMP
Push-Location -LiteralPath $base
try {
    $out = [IO.Directory]::CreateDirectory((Join-Path $base '.build')).FullName
    $env:TEMP = $out
    $env:TMP = $out
    if (!$CompareOnly) {
        $inputDir = Join-Path (Split-Path $base) 'FCExact\.build'
        $files = 'n7', 'n8', 'c8', 'o8_7', 'o8_8', 'o9_15', 'o9_14', 'o9newA'
        foreach ($file in $files) {
            if (!(Test-Path -LiteralPath "$inputDir\$file.txt")) {
                throw "Missing $file.txt. First run the FCExact catalogue checks."
            }
        }
        $exe = Join-Path $out "Twenty-$PID.exe"
        & clang++ -std=c++20 -O3 -march=native Twenty.cpp -o $exe
        if ($LASTEXITCODE -ne 0) {throw 'Compilation failed'}
        Push-Location -LiteralPath $inputDir
        try {
            foreach ($branch in 'low', 'regular') {
                & $exe $branch "$out\$branch.final.txt"
                if ($LASTEXITCODE -ne 0) {throw "Enumeration failed for $branch"}
            }
        } finally {
            Pop-Location
        }
    } else {
        Write-Output 'Comparing saved results only. The enumeration was skipped.'
    }
    & python -B CheckSurvivors.py
    if ($LASTEXITCODE -ne 0) {throw 'The survivors and certificates differ'}
} finally {
    $env:TEMP = $oldTemp
    $env:TMP = $oldTmp
    Pop-Location
}
