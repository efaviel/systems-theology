# Generate and replay the marked-vertex completeness proof for one block count.
param(
    [Parameter(Mandatory)][ValidateSet(7,8)][int]$Blocks,
    [switch]$PrepareInputs,
    [switch]$Batched
)
$ErrorActionPreference='Stop'
$expected = (Join-Path (Resolve-Path -LiteralPath (Join-Path $PSScriptRoot '..\..\..\..')).Path 'formal\ddf-explorations\ThreeProblems\FCExact')
if ($PSScriptRoot -ine $expected) { throw 'Use the canonical FCExact directory' }
$check = Join-Path (Split-Path $expected) 'Check.ps1'
Push-Location -LiteralPath $expected
try {
    if ($PrepareInputs) {
        python -B SmallCases.py --prepare
        if ($LASTEXITCODE -ne 0) { throw 'Numerical witness generation failed' }
    }
    $mode = if ($Batched) { '--bulk-all' } else { '--all' }
    python -B SmallCases.py $mode $Blocks
    if ($LASTEXITCODE -ne 0) { throw 'Lean source generation failed' }
    # FCSeedEight.Fast and FCSeedEight.Reduction supply the generic marked
    # triple scan and point permutation action used by the small search.
    foreach ($name in @('PackedSmall','EightData7','EightData8','EightSmallData','SmallDegree','SmallCoverage','SmallReduction')) {
        & $check "FCExact\$name.lean" -Strict -Emit
    }
    if ($Batched) {
        foreach ($name in @('BulkBits','BulkProgram','BulkTargets','Bulk128','BulkSmall')) {
            & $check "FCExact\$name.lean" -Strict -Emit
        }
    }
    foreach ($name in (Get-Content -LiteralPath ".build\small$Blocks-modules.txt")) {
        & $check "FCExact\$name.lean" -Strict -Emit
    }
} finally {
    Pop-Location
}
