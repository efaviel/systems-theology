# Replay the widened nine-block seed and its optional finite boundary layers.
param([switch]$RebuildInputs, [switch]$WithMarkedSeed, [switch]$WithWideLayers)
$ErrorActionPreference = 'Stop'
$expected = (Join-Path (Resolve-Path -LiteralPath (Join-Path $PSScriptRoot '..\..\..\..')).Path 'formal\ddf-explorations\ThreeProblems\FCExact')
if ($PSScriptRoot -ine $expected) { throw 'Use the canonical FCExact directory' }
$check = Join-Path (Split-Path $expected) 'Check.ps1'
function Replay([string]$name) { & $check "FCExact\$name.lean" -Strict -Emit }
Push-Location -LiteralPath $expected
try {
    if ($RebuildInputs) {
        python -B verify.py --only widened
        if ($LASTEXITCODE -ne 0) { throw 'The widened numerical proof failed' }
    }
    python -B WeakData.py
    if ($LASTEXITCODE -ne 0) { throw 'Unable to serialize the seed' }
    python -B WeakData.py --hits
    if ($LASTEXITCODE -ne 0) { throw 'Unable to serialize residual witnesses' }
    foreach ($name in 'WeakData','WeakSeed','WeakReduction','WeakPositive','WeakHits','WeakConclusion','WeakAnchors') {
        Replay $name
    }
    if ($WithMarkedSeed) {
        # These modules use the public evidence exports of FCSeedEight.Marked5,
        # Marked6, Layer7, Layer8 and Layer9.
        foreach ($name in 'WeakLayer5','WeakLayer6','WeakLayer7','WeakLayer8','WeakLayer9','WeakCover') {
            Replay $name
        }
    }
    if ($WithWideLayers) {
        python -B WideLayers.py
        if ($LASTEXITCODE -ne 0) { throw 'Unable to generate the block deletion witnesses' }
        Replay 'WideFast'
        Replay 'WeakBoundData'
        foreach ($name in (Get-Content -LiteralPath '.build\wide-modules.txt')) { Replay $name }
        Replay 'WideEight'
    }
} finally {
    Pop-Location
}
