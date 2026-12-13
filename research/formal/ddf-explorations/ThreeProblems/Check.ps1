# Direct Lean replay using installed DDF artifacts. Never invokes a production build.
param([Parameter(Mandatory,Position=0)][ValidatePattern('^[a-zA-Z0-9_]+[\\/][a-zA-Z0-9_]+\.lean$')][string]$File,[switch]$Strict,[switch]$Emit,[switch]$Quick)
$ErrorActionPreference='Stop'
$researchDir = (Resolve-Path -LiteralPath (Join-Path $PSScriptRoot '..\..\..')).Path

$base=(Join-Path $researchDir 'formal\ddf-explorations\ThreeProblems')
$root=$researchDir
$main=Join-Path $root 'formal\ddf-lean'
if($PSScriptRoot -ine $base){throw 'Run the canonical research script'}
$old=$env:LEAN_PATH
$prev=$env:LEAN_NUM_THREADS
$gate=$null
$entered=$false
Push-Location -LiteralPath $root
try {
    $spec=(Get-Content "$main\lean-toolchain" -Raw).Trim().Replace('/','--').Replace(':','---')
    $elan=if($env:ELAN_HOME){$env:ELAN_HOME}else{"$env:USERPROFILE\.elan"}
    $exe="$elan\toolchains\$spec\bin\lean.exe"
    $libs=@("$base\.build","$main\.lake\build\lib\lean")
    foreach($pkg in (Get-ChildItem "$main\.lake\packages" -Directory)){
        $lib=Join-Path $pkg.FullName '.lake\build\lib\lean'
        if(Test-Path $lib){$libs+=$lib}
    }
    $env:LEAN_PATH=$libs -join ';'
    $env:LEAN_NUM_THREADS='2'
    Set-Location -LiteralPath $base
    $flags=@('-j2')
    if($Strict){$flags+='-DwarningAsError=true'}
    if($Emit){
        $out=Join-Path "$base\.build" ([IO.Path]::ChangeExtension($File,'olean'))
        [void][IO.Directory]::CreateDirectory((Split-Path $out))
        $flags+=@('-o',$out)
    }
    # Short interface checks can finish while long arithmetic batches hold their slots.
    if ($Quick) {
        $gate=[Threading.Semaphore]::new(2,2,'Local\DDF_ThreeProblems_Quick_v1')
    } else {
        $gate=[Threading.Semaphore]::new(7,7,'Local\DDF_ThreeProblems_Research_v1')
    }
    $entered=$gate.WaitOne([TimeSpan]::FromMinutes(30))
    if(!$entered){throw 'Lean slot timed out'}
    & $exe @flags $File
    if($LASTEXITCODE -ne 0){throw "Lean failed on $File"}
    Write-Output "PASS $File"
} finally {
    if($entered){[void]$gate.Release()}
    if($gate){$gate.Dispose()}
    $env:LEAN_PATH=$old
    $env:LEAN_NUM_THREADS=$prev
    Pop-Location
}
