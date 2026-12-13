#Requires -Version 7.0
# Rebuild all temporary objects in separate processes, then import them together.
[CmdletBinding()]
param([ValidateRange(1,4)][int]$Jobs = 3, [switch]$Current)

$ErrorActionPreference = 'Stop'
$runner = Join-Path $PSScriptRoot 'Check.ps1'
$shell = Join-Path $PSHOME 'pwsh.exe'
if ($PSScriptRoot -ine (Join-Path (Resolve-Path -LiteralPath (Join-Path $PSScriptRoot '..\..')).Path 'formal\ddf-explorations')) {
    throw "Run from the canonical research directory"
}
$sources = @(1..20 | ForEach-Object {
    Join-Path $PSScriptRoot ('DDF\Explorations\Q{0:00}\Study.lean' -f $_)
})
$sources += Join-Path $PSScriptRoot 'Audit.lean'
$sources += Join-Path $PSScriptRoot 'Bridges.lean'
$sources += $runner
$sources += Join-Path $PSScriptRoot 'DDF\Explorations\SharedEvidence.lean'
$extra = @()
if ($Current) {
    $extra = @('-Current')
    $stamp = Join-Path $PSScriptRoot '.build\validated.json'
    $sources += @($stamp, (Join-Path $PSScriptRoot '.build\imports.json'))
    $valid = @(Get-Content -LiteralPath $stamp -Raw | ConvertFrom-Json)
    if (!$valid.Count) {throw 'Run Refresh.ps1 first.'}
    $sources += $valid.Path
    $fresh = Get-FileHash -LiteralPath $valid.Path
    if (Compare-Object $valid $fresh -Property Path,Hash) {throw 'Rerun Refresh.ps1 for changed sources.'}
}
$initial = Get-FileHash -LiteralPath $sources -Algorithm SHA256
$results = @(1..20 | ForEach-Object -ThrottleLimit $Jobs -Parallel {
    $n = $_
    $arg = $using:extra
    $lines = & $using:shell -NoProfile -NonInteractive -File $using:runner -Question $n -ForAudit @arg 2>&1
    $rc = $LASTEXITCODE
    if ($rc -ne 0) {
        $lines | ForEach-Object {Write-Host $_}
    } else {
        Write-Host ('Verified Q{0:00}' -f $n)
    }
    [PSCustomObject]@{Question=$n; ExitCode=$rc}
})
$bad = @($results | Where-Object { $_.ExitCode -ne 0 })
if ($bad.Count -gt 0 -or $results.Count -ne 20) {
    throw "Incomplete verification. Failed questions $($bad.Question -join ', ')"
}
& $runner -Audit -Current:$Current
& $runner -Synthesis -Current:$Current
& $runner -Bridges -Current:$Current
$final = Get-FileHash -LiteralPath $sources -Algorithm SHA256
if (Compare-Object $initial $final -Property Path,Hash) {
    throw 'A source changed during verification. Rerun on stable files.'
}
Write-Host 'All 20 studies passed independently with warnings treated as errors and imported together. Cross-study proofs passed separately.'
