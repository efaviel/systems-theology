# Check one study against the compiled DDF and its packages, without invoking Lake.
[CmdletBinding(DefaultParameterSetName="Study")]
param(
    [Parameter(Mandatory, Position=0, ParameterSetName="Study")][ValidateRange(1,20)][int]$Question,
    [Parameter(ParameterSetName="Study")][ValidatePattern('^[A-Za-z][A-Za-z0-9_]*\.lean$')][string]$File = 'Study.lean',
    [Parameter(ParameterSetName="Study")][switch]$Strict,
    [Parameter(ParameterSetName="Study")][switch]$ForAudit,
    [Parameter(ParameterSetName="Audit", Mandatory)][switch]$Audit,
    [Parameter(ParameterSetName="Bridges", Mandatory)][switch]$Bridges,
    [Parameter(ParameterSetName="Synthesis", Mandatory)][switch]$Synthesis,
    [Parameter(ParameterSetName="Calibration", Mandatory)][switch]$Calibration,
    [Parameter(ParameterSetName="Dependency", Mandatory)]
    [ValidatePattern('^DDF(?:\.[A-Za-z0-9_]+)+$')][string]$Dependency,
    [switch]$Current
)
$ErrorActionPreference = 'Stop'
$researchDir = (Resolve-Path -LiteralPath (Join-Path $PSScriptRoot '..\..')).Path

$root = $researchDir
$main = Join-Path $root 'formal\ddf-lean'
$base = Join-Path $root 'formal\ddf-explorations'
if ($PSScriptRoot -ine $base) {throw "Runner must be in $base"}
$build = Join-Path $base '.build'
if ($Dependency) {
    $rel = Join-Path $main ($Dependency.Replace('.','\') + '.lean')
    $moduleName = $Dependency
} elseif ($Calibration) {
    $rel = 'CalibrationCheck.lean'
    $moduleName = 'CalibrationCheck'
} elseif ($Bridges) {
    $rel = 'Bridges.lean'
    $moduleName = 'Bridges'
} elseif ($Synthesis) {
    $rel = 'DDF\Explorations\SharedEvidence.lean'
    $moduleName = 'DDF.Explorations.SharedEvidence'
} elseif ($Audit) {
    $rel = 'Audit.lean'
    $moduleName = 'Audit'
} else {
    $study = 'Q{0:00}' -f $Question
    $rel = "DDF\Explorations\$study\$File"
    $moduleName = if ($ForAudit) {"Explorations.$study.Study"} else {"DDF.Explorations.$study." + [IO.Path]::GetFileNameWithoutExtension($File)}
    if ($ForAudit -and $File -cne 'Study.lean') {throw 'Only completed studies can be audited'}
}
$src = if ($Dependency) {$rel} else {Join-Path $base $rel}
if (!(Test-Path -LiteralPath $src -PathType Leaf)) { throw "No study at $src" }
$prevPath = $env:LEAN_PATH
$prevThreads = $env:LEAN_NUM_THREADS
$gate = $null
$entered = $false
$code = 1
Push-Location -LiteralPath $root
try {
    $spec = (Get-Content -LiteralPath "$main\lean-toolchain" -Raw).Trim()
    if ($spec -notmatch '^leanprover/lean4:v[0-9]+\.[0-9]+\.[0-9]+$') {throw "Unexpected toolchain $spec"}
    $elan = if ($env:ELAN_HOME) {$env:ELAN_HOME} else {Join-Path $env:USERPROFILE '.elan'}
    $tc = $spec.Replace('/','--').Replace(':','---')
    $exe = Join-Path $elan "toolchains\$tc\bin\lean.exe"
    if (!(Test-Path -LiteralPath $exe -PathType Leaf)) {throw "Missing preinstalled Lean at $exe"}
    $libs = @("$main\.lake\build\lib\lean")
    foreach ($p in (Get-ChildItem -LiteralPath "$main\.lake\packages" -Directory)) {
        $lib = Join-Path $p.FullName '.lake\build\lib\lean'
        if (Test-Path -LiteralPath $lib -PathType Container) {$libs += $lib}
    }
    if ($Audit -or $Bridges) {$libs += $build}
    $env:LEAN_PATH = $libs -join [IO.Path]::PathSeparator
    $env:LEAN_NUM_THREADS = '2'
    Set-Location -LiteralPath $base
    $flags = @('-j2')
    if ($Strict -or $ForAudit -or $Audit -or $Bridges -or $Synthesis -or $Calibration) {$flags += '-DwarningAsError=true'}
    # The temporary package root is Explorations. This leaves the DDF package
    # on Lean's search path wholly owned by the existing production build.
    if ($ForAudit) {
        $outDir = Join-Path $build "Explorations\$study"
        [void][IO.Directory]::CreateDirectory($outDir)
        $flags += @('--root=DDF', '-o', (Join-Path $outDir 'Study.olean'))
    }
    if ($Dependency) {
        [void][IO.Directory]::CreateDirectory((Join-Path $build 'deps'))
        $flags += @("--root=$main", '-o', (Join-Path $build "deps\$Dependency.olean"))
    }
    if ($Current -or $Calibration) {
        if ($Calibration) {
            $dep = 'DDF.Kernel.Hinge3EmpiricalAndMDLCalibration'
            & $PSCommandPath -Dependency $dep
            $local = @{}
            $local[$dep] = ,@((Join-Path $build "deps\$dep.olean"))
        } else {
            $manifest = Join-Path $build 'imports.json'
            $local = Get-Content -LiteralPath $manifest -Raw | ConvertFrom-Json -AsHashtable
        }
        $config = Join-Path $build "$moduleName.setup.json"
        $settings = @{name=$moduleName; importArts=$local; isModule=$false; plugins=@(); dynlibs=@(); options=@{}}
        $settings | ConvertTo-Json -Depth 8 -Compress | Set-Content -LiteralPath $config -Encoding utf8NoBOM
        $flags += "--setup=$config"
    }
    $gate = [Threading.Semaphore]::new(4,4,'Local\DDF_Explorations_ReadOnly_v1')
    Write-Host "Waiting for a Lean slot for $rel"
    $entered = $gate.WaitOne([TimeSpan]::FromMinutes(30))
    if (!$entered) {throw "Queue timed out for $rel"}
    Write-Host "Checking $rel"
    & $exe @flags $rel
    $code = $LASTEXITCODE
} finally {
    if ($entered) {[void]$gate.Release()}
    if ($gate) {$gate.Dispose()}
    $env:LEAN_PATH = $prevPath
    $env:LEAN_NUM_THREADS = $prevThreads
    Pop-Location
}
if ($code -ne 0) { throw "Lean exited with $code checking $rel" }
Write-Host "PASS $rel"
