# Replay the kernel certificates in this directory after FCDual.Masks and
# FCDual.Embedding have been emitted in the ThreeProblems overlay.
param([switch]$WithFive, [switch]$WithHereditary, [switch]$WithExtremal)
$ErrorActionPreference = 'Stop'
$expected = (Join-Path (Resolve-Path -LiteralPath (Join-Path $PSScriptRoot '..\..\..\..')).Path 'formal\ddf-explorations\ThreeProblems\FCExact')
if ($PSScriptRoot -ine $expected) { throw 'Use the canonical FCExact directory' }
$replay = Join-Path (Split-Path $expected) 'Check.ps1'
function Replay-Unit([string] $name) {
    & $replay "FCExact\$name.lean" -Strict -Emit
}
Push-Location -LiteralPath $expected
try {
    foreach ($name in @('Catalogue','Consequences','LayerParts','SevenData','EightData','EightPatterns','EightPatternTables','NineLower','Lower')) {
        Replay-Unit $name
    }
    foreach ($n in 1..10) {
        foreach ($part in (Get-ChildItem -LiteralPath $expected -Filter "SevenPart${n}_*.lean" | Sort-Object Name)) {
            Replay-Unit $part.BaseName
        }
        Replay-Unit "SevenStep$n"
    }
    Replay-Unit 'Seven'
    if ($WithExtremal) {
        foreach ($unit in 'SevenExact','EightExtremal','NineExtremal') { Replay-Unit $unit }
    }
    if ($WithFive) { Replay-Unit 'Five' }
    foreach ($n in 10..12) {
        foreach ($part in (Get-ChildItem -LiteralPath $expected -Filter "EightPart${n}_*.lean" | Sort-Object Name)) {
            Replay-Unit $part.BaseName
        }
        Replay-Unit "EightStep$n"
    }
    Replay-Unit 'Eight'
    if ($WithHereditary) {
        python -B Hereditary.py
        if ($LASTEXITCODE -ne 0) { throw 'Block deletion certificate generation failed' }
        Replay-Unit 'EightHereditary'
        foreach ($name in (Get-Content -LiteralPath '.build\hereditary-modules.txt')) {
            Replay-Unit $name
        }
        Replay-Unit 'EightFromSeed'
    }
} finally {
    Pop-Location
}
