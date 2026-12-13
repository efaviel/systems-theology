# Check matrix proof shards in degree-five-first order.
param([ValidateRange(0,31)][int]$FirstPart=0,[switch]$Regenerate,[switch]$SmallAlreadyChecked,
    [switch]$MatrixSources)
$ErrorActionPreference='Stop'
$researchDir = (Resolve-Path -LiteralPath (Join-Path $PSScriptRoot '..\..\..\..')).Path

$root=$researchDir
$base=Join-Path $root 'formal\ddf-explorations\ThreeProblems'
if ($PSScriptRoot -ine (Join-Path $base 'FCBulk')) { throw 'Use the canonical FCBulk folder.' }
$checker=Join-Path $base 'Check.ps1'
Push-Location -LiteralPath $PSScriptRoot
try {
    if (!$MatrixSources) {
        if ($Regenerate) { python -B Priority.py --all --compact }
        & (Join-Path $PSScriptRoot 'ReplayCones.ps1') -Stage priority
        & $checker 'FCBulk\DegreeFiveEight.lean' -Strict -Emit -Quick
        & $checker 'FCBulk\SmallEight.lean' -Strict -Emit -Quick
        return
    }
    if ($MatrixSources) {
        python -B Priority.py --all
        if ($LASTEXITCODE) { throw 'Priority export failed.' }
    }
    for ($j=$FirstPart; $j -lt 31; $j++) {
        if ($j -eq 17 -and !$SmallAlreadyChecked) {
            # Six later references reuse members of the five-generator class.
            for ($s=0; $s -lt 5; $s++) {
                $small='EightSmall{0:D2}' -f $s
                & $checker "FCBulk\$small.lean" -Strict -Emit
            }
            & $checker 'FCBulk\EightFive.lean' -Strict -Emit -Quick
        }
        $module='PriorityPart{0:D2}' -f $j
        & $checker "FCBulk\$module.lean" -Strict -Emit
        if ($j -eq 16) { & $checker 'FCBulk\DegreeFiveEight.lean' -Strict -Emit -Quick }
    }
    & $checker 'FCBulk\SmallEight.lean' -Strict -Emit -Quick
} finally {
    Pop-Location
}
