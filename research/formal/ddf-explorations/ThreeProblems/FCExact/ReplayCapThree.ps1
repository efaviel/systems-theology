# Rebuild the eight-point seed cover used by the cap-three regular case.
param([switch]$PrepareInputs, [switch]$Batched)
$ErrorActionPreference = 'Stop'
$expected = (Join-Path (Resolve-Path -LiteralPath (Join-Path $PSScriptRoot '..\..\..\..')).Path 'formal\ddf-explorations\ThreeProblems\FCExact')
if ($PSScriptRoot -ine $expected) { throw 'Use the canonical FCExact directory' }
$check = Join-Path (Split-Path $expected) 'Check.ps1'
Push-Location -LiteralPath $expected
try {
    if ($PrepareInputs) {
        python -B SmallCases.py --prepare
        if ($LASTEXITCODE -ne 0) { throw 'Small-table generation failed' }
    }
    python -B -c "import verify; verify.build('SmallWitness'); verify.build('SmallReduce'); verify.run('SmallWitness',7,'cap3'); verify.run('SmallReduce','cap3-bounded.txt','cap3-selected.txt',7)"
    if ($LASTEXITCODE -ne 0) { throw 'Capped certificate generation failed' }
    if ($Batched) { python -B CapCases.py --batched } else { python -B CapCases.py }
    if ($LASTEXITCODE -ne 0) { throw 'Lean input generation failed' }
    foreach ($name in 'SmallDegree','SmallCoverage','Five','CapData','CapThree','CapLocal','CapReduction') {
        & $check "FCExact\$name.lean" -Strict -Emit
    }
    if ($Batched) {
        foreach ($name in 'BulkBits','BulkProgram','BulkTargets','Bulk128','BulkSmall','CapPacked') {
            & $check "FCExact\$name.lean" -Strict -Emit
        }
    }
    foreach ($name in (Get-Content -LiteralPath '.build\cap3-modules.txt')) {
        & $check "FCExact\$name.lean" -Strict -Emit
    }
    & $check 'FCExact\CapBoundary.lean' -Strict -Emit
} finally {
    Pop-Location
}
