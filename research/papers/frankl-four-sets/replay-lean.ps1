# Replay the supporting certificates after building the DDF dependency.
$ErrorActionPreference = 'Stop'
$ddf = (Resolve-Path -LiteralPath "$PSScriptRoot\..\..\formal\ddf-lean").Path
$src = Join-Path $PSScriptRoot 'lean'
$dest = [IO.Path]::GetFullPath("$PSScriptRoot\..\..\..\build\frankl-four-sets\lean")
$originalPath = $env:LEAN_PATH
$toolchain = (Get-Content -LiteralPath "$ddf\lean-toolchain" -Raw).Trim()
$dep = 'DDF\UnifiedReality\CombinatoricsAndGraphs\OpenCombinatoricsCausalDecksAndKemeny.olean'
if (!(Test-Path -LiteralPath "$ddf\.lake\build\lib\lean\$dep")) {throw 'Build the DDF module first as described in README.md.'}
New-Item -ItemType Directory -Path $dest -Force | Out-Null
try {
    $libraries = @($dest, "$ddf\.lake\build\lib\lean")
    $libraries += @(Get-ChildItem -Directory -Path "$ddf\.lake\packages\*\.lake\build\lib\lean" | ForEach-Object { $_.FullName })
    $env:LEAN_PATH = $libraries -join [IO.Path]::PathSeparator
    $modules = @('TripleRules', 'DeletionSlots', 'PaperConditions', 'TripleData', 'SharpSeven', 'CommonPrice', 'PooledPrice', 'TailSeeds', 'Cylinder', 'PrivateLeaves', 'CommonExclusivity', 'Transfer', 'ResidueTransfer', 'FourValues', 'BySize', 'Paper7Threshold', 'Paper7Window', 'Paper7Deletion', 'Stabilization', 'DensityTransfer', 'FourSetBridge', 'UniversalThreshold', 'CriticalThreshold', 'OrderedCount', 'OrderedIso', 'OrderedClasses', 'OrderedSize', 'OrderedBounds', 'OrderedEleven', 'OrderedSeed', 'PairRecovery', 'PairSeed', 'PairLift', 'PairCounts')
    foreach ($m in $modules) {
        Write-Output "Checking $m"
        & elan run $toolchain lean -j1 -DwarningAsError=true -R $src -o "$dest\$m.olean" "$src\$m.lean"
        if ($LASTEXITCODE) { throw "Lean rejected $m." }
    }
} finally {
    $env:LEAN_PATH = $originalPath
}
