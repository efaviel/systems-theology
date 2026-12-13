# Recheck an exploration module and all of its local imports in dependency order.
# Pass e.g. -Modules KSearch.AllOrders,DeckFour.Exact. No production files are built.
param([string[]]$Modules = @('KSearch.Kemeny','FCSearch.Twenty','FCAsym.Sharper','FCAsym.Quadratic',
    'DeckFour.Exact','DeckGraphs.Collisions','DeckParity.ExactDeck','DeckAll.Gap'),
    [switch]$PlanOnly)
$ErrorActionPreference = 'Stop'
$researchDir = (Resolve-Path -LiteralPath (Join-Path $PSScriptRoot '..\..\..')).Path

$root = $researchDir
$base = Join-Path $root 'formal\ddf-explorations\ThreeProblems'
if ($PSScriptRoot -ine $base) {throw 'Run this script from its directory in the research library.'}
$visited = @{}
$order = [Collections.Generic.List[string]]::new()
function Visit-Module([string]$name) {
    if ($name -cnotmatch '^[A-Za-z0-9_]+\.[A-Za-z0-9_]+$') {throw "Invalid local module $name"}
    if ($visited[$name] -eq 2) {return}
    if ($visited[$name] -eq 1) {throw "Cyclic import at $name"}
    $visited[$name] = 1
    $file = $name.Replace('.','\') + '.lean'
    foreach ($line in (Get-Content -LiteralPath (Join-Path $base $file))) {
        if ($line -cmatch '^\s*(?:public\s+)?import\s+([A-Za-z0-9_.]+)') {
            $dep = $Matches[1]
            if ($dep -cmatch '^(?:DDF|Mathlib|Lean|Init|Std|Batteries|Aesop)(?:\.|$)') {continue}
            Visit-Module $dep
        }
    }
    $visited[$name] = 2
    $order.Add($file)
}
foreach ($name in $Modules) {Visit-Module $name}
if ($PlanOnly) {$order; return}
foreach ($file in $order) {
    Write-Output "Checking $file"
    & "$base\Check.ps1" $file -Strict -Emit
}
Write-Output "PASS. Checked $($order.Count) local Lean files. See the theorem signatures for assumptions."
