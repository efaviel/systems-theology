# Full external replay of the FC(4,10) upper bound. No solver or network required.
# The Lean reductions and the 19-block lower bound are checked separately.
$ErrorActionPreference = 'Stop'
$researchDir = (Resolve-Path -LiteralPath (Join-Path $PSScriptRoot '..\..\..')).Path

$root = $researchDir
$base = Join-Path $root 'formal\ddf-explorations\ThreeProblems'
if ($PSScriptRoot -ine $base) {throw 'Run this script from its directory in the research library.'}
Push-Location -LiteralPath $base
$oldTemp, $oldTmp = $env:TEMP, $env:TMP
try {
    $env:TEMP = $env:TMP = [IO.Directory]::CreateDirectory("$base\Core\.build").FullName
    & python -B .\FCExact\verify.py
    if ($LASTEXITCODE) {throw 'Failed local coverage checks'}
    & .\FCSearch\Replay.ps1
    & .\FCPositive\Replay.ps1
    & python -I -B .\Core\SmallWeights.py
    if ($LASTEXITCODE) {throw 'Failed independent local weight checks'}
    $subjects = @('.\FCSearch\.build\low.final.txt', '.\FCSearch\.build\regular.final.txt',
                  '.\FCExact\.build\o10_21.txt')
    $archives = @('.\FCPositive\priority.json.gz', '.\FCPositive\degreeSeven.json.gz',
                  '.\FCPositive\twentyA.json.gz', '.\FCPositive\twentyB.json.gz')
    & python -I -B .\Core\CheckFC.py @archives --threads 4 --cases @subjects
    if ($LASTEXITCODE) {throw 'Failed independent certificate replay'}
    & .\FCDual\Replay.ps1 -Cases $subjects
    Write-Output 'PASS. External upper bound FC(4,10) <= 20. See FCSearch/TwentyProof.tex.'
} finally {
    $env:TEMP, $env:TMP = $oldTemp, $oldTmp
    Pop-Location
}
