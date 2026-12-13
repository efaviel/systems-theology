#Requires -Version 7.0
# Recheck newer direct study imports plus their dependents among those imports.
# The production build owns all deeper DDF libraries. No Lake calls or writes there.
# Call from the study directory before Verify.ps1 -Current.
[CmdletBinding()]
param([ValidateRange(1,4)][int]$Jobs = 3)
$ErrorActionPreference='Stop'
$researchDir = (Resolve-Path -LiteralPath (Join-Path $PSScriptRoot '..\..')).Path

$root=$researchDir

$base = Join-Path $root 'formal\ddf-explorations'
if ($PSScriptRoot -ine $base) {throw "Use $base"}
$main = Join-Path $root 'formal\ddf-lean'
$build = Join-Path $base '.build'
[void][IO.Directory]::CreateDirectory($build)
$manifest = Join-Path $build 'imports.json'
$runner = Join-Path $base 'Check.ps1'
$shell = Join-Path $PSHOME 'pwsh.exe'
$graph = @{}
$sourcePaths = @{}
$affected = @{}
function Read-Imports([string]$path) {
    foreach ($line in [IO.File]::ReadLines($path)) {
        if ($line -match '^(?:public |meta )*import (?:all )?(DDF[.][A-Za-z0-9_.]+)') {
            $Matches[1]
        }
    }
}
function Visit([string]$mod) {
    if ($graph.ContainsKey($mod)) {return}
    $rel = $mod.Replace('.','\')
    $src = Get-Item -LiteralPath "$main\$rel.lean"
    $obj = Get-Item -LiteralPath "$main\.lake\build\lib\lean\$rel.olean" -ErrorAction SilentlyContinue
    $sourcePaths[$mod] = $src.FullName
    $graph[$mod] = @(Read-Imports $src.FullName)
    if (!$obj -or $obj.LastWriteTimeUtc -lt $src.LastWriteTimeUtc) {$affected[$mod] = $true}
    foreach ($dep in $graph[$mod]) {
        if (!$direct.ContainsKey($dep)) {continue}
        Visit $dep
        if ($affected[$dep]) {$affected[$mod] = $true}
    }
}
$direct = @{}
foreach ($n in 1..20) {
    $study = Join-Path $base ('DDF\Explorations\Q{0:00}\Study.lean' -f $n)
    foreach ($m in (Read-Imports $study)) {$direct[$m] = $true}
}
foreach ($m in (Read-Imports (Join-Path $base 'DDF\Explorations\SharedEvidence.lean'))) {$direct[$m] = $true}
foreach ($m in (Read-Imports (Join-Path $base 'Bridges.lean'))) {$direct[$m] = $true}
foreach ($m in $direct.Keys) {Visit $m}
$before = Get-FileHash -LiteralPath @($sourcePaths.Values)
Write-Host "Found $($graph.Count) direct DDF imports including $($affected.Count) missing, newer or downstream."
$localMap = @{}
$pending = @($affected.Keys)
'[]' | Set-Content -LiteralPath (Join-Path $build 'validated.json') -Encoding utf8NoBOM
'{}' | Set-Content -LiteralPath $manifest -Encoding utf8NoBOM
while ($pending.Count) {
    $ready = @($pending | Where-Object {
        $waiting = @($graph[$_] | Where-Object {$affected[$_] -and !$localMap.ContainsKey($_)})
        !$waiting.Count
    })
    if (!$ready.Count) {throw "Dependency cycle among $($pending -join ', ')"}
    $success = @($ready | ForEach-Object -ThrottleLimit $Jobs -Parallel {
        $module = $_
        $lines = & $using:shell -NoProfile -NonInteractive -File $using:runner -Dependency $module -Current 2>&1
        if ($LASTEXITCODE -ne 0) {
            $lines | Select-Object -First 50 | ForEach-Object {Write-Host $_}
        } else {
            Write-Host "Rechecked $module"
            $module
        }
    })
    if ($success.Count -ne $ready.Count) {throw 'A required DDF source failed in isolation.'}
    foreach ($m in $success) {
        $path = Join-Path $build "deps\$m.olean"
        if (!(Test-Path -LiteralPath $path -PathType Leaf)) {throw "No output for $m"}
        $localMap[$m] = ,@($path)
    }
    $localMap | ConvertTo-Json -Depth 8 -Compress | Set-Content -LiteralPath $manifest -Encoding utf8NoBOM
    $pending = @($pending | Where-Object {!$localMap.ContainsKey($_)})
}
$after = Get-FileHash -LiteralPath @($sourcePaths.Values)
if (Compare-Object $before $after -Property Path,Hash) {
    throw 'DDF sources changed during the check. Rerun Refresh.ps1.'
}
$after | Select-Object Path,Hash | ConvertTo-Json -Compress |
    Set-Content -LiteralPath (Join-Path $build 'validated.json') -Encoding utf8NoBOM
Write-Host "Rechecked $($localMap.Count) dependencies without writing to DDF."
