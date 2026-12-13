# Recheck a local exploration closure against the current external imports.
# The setup file must be from a successful strict Check.ps1 run of the endpoint.
param([ValidatePattern('^[A-Za-z0-9_]+\.[A-Za-z0-9_]+$')][string]$Module='FCProjection.Quarter')
$ErrorActionPreference='Stop'
$researchDir = (Resolve-Path -LiteralPath (Join-Path $PSScriptRoot '..\..\..')).Path

$root=$researchDir
$base=Join-Path $root 'formal\ddf-explorations\ThreeProblems'
if ($PSScriptRoot -ine $base) {throw 'Run this script from its directory in the research library.'}
$project=Join-Path $root 'formal\ddf-lean'
$plan=& "$base\ReplayLean.ps1" -Modules $Module -PlanOnly
$imports=@('import Lean.Replay')
$paths=foreach($file in $plan) {
    $src=Get-Item -LiteralPath (Join-Path $base $file)
    $obj=Get-Item -LiteralPath (Join-Path "$base\.build" ([IO.Path]::ChangeExtension($file,'olean')))
    if($src.LastWriteTimeUtc -gt $obj.LastWriteTimeUtc){throw "Recompile $file before replay"}
    foreach($line in [IO.File]::ReadLines($src.FullName)){
        if($line -cmatch '^\s*(?:public\s+)?import\s+((?:DDF|Mathlib|Lean|Init|Std|Batteries|Aesop)(?:\.[\w]+)*)\s*$'){
            $imports+="import $($Matches[1])"
        }
    }
    $obj.FullName.Replace('\','/')
}
$setup=Get-Item -LiteralPath "$base\.build\$Module.setup.json"
$body=@'
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mut env := (← getEnv).toKernelEnv
  let mut n : Nat := 0
  let mut thms : Nat := 0
  let mut skipped : Nat := 0
  for path in paths do
    let data ← readModuleDataParts #[path]
    let mut constants : Std.HashMap Name ConstantInfo := {}
    let some (part, _) := data[0]? | throwError "Empty module {path}"
    IO.println s!"Checking {path}"
    for ci in part.constants do
      if ci.isUnsafe || ci.isPartial then
        skipped := skipped + 1
      else
        if let .axiomInfo _ := ci then throwError "unexpected local axiom {ci.name}"
        if let .thmInfo _ := ci then thms := thms + 1
        constants := constants.insert ci.name ci
    env ← env.replay constants
    n := n + constants.size
  logInfo m!"Replayed {paths.size} local objects, {n} entries including {thms} theorems. Skipped {skipped} unsafe or partial constants."
'@
$inputText=(($imports | Sort-Object -Unique) -join [Environment]::NewLine) + [Environment]::NewLine +
    'def paths : Array System.FilePath := #[' + (($paths | ForEach-Object {'"'+$_+'"'}) -join ',') +
    ']' + [Environment]::NewLine + $body
$prev=$env:LEAN_PATH
$oldTemp=$env:TEMP
$oldTmp=$env:TMP
Push-Location -LiteralPath $project
try {
    $env:TEMP=Join-Path $base '.build'
    $env:TMP=$env:TEMP
    $libs=@("$project\.lake\build\lib\lean")
    foreach($pkg in (Get-ChildItem "$project\.lake\packages" -Directory)) {
        $lib=Join-Path $pkg.FullName '.lake\build\lib\lean'
        if(Test-Path -LiteralPath $lib){$libs+=$lib}
    }
    $env:LEAN_PATH=$libs -join ';'
    $OutputEncoding=[Text.UTF8Encoding]::new($false)
    $inputText | lean -j4 "--setup=$($setup.FullName)" --stdin
    if($LASTEXITCODE -ne 0){throw "Kernel replay failed for $Module"}
} finally {
    $env:LEAN_PATH=$prev
    $env:TEMP=$oldTemp
    $env:TMP=$oldTmp
    Pop-Location
}
