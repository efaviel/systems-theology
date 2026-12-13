param(
    [ValidateSet('five','priority','seven','eight','supplement','eightVolumes','supplementVolumes','all')][string]$Stage='all',
    [switch]$WaitForInputs,
    [switch]$PrecheckedData
)

$ErrorActionPreference='Stop'
$researchDir = (Resolve-Path -LiteralPath (Join-Path $PSScriptRoot '..\..\..\..')).Path

$canonical=$researchDir
$base=Join-Path $canonical 'formal\ddf-explorations\ThreeProblems'
if ($PSScriptRoot -ine (Join-Path $base 'FCBulk')) {throw 'Run this script from its directory in the research library.'}
$checker=Join-Path $base 'Check.ps1'
$objects=Join-Path $base '.build'
$done=[Collections.Generic.HashSet[string]]::new()

function Confirm-Module([string]$module) {
    $mutex=[Threading.Mutex]::new($false,("Local\DDF_FCBulk_Cone_"+$module))
    $locked=$false
    try {
        try { $locked=$mutex.WaitOne(0) } catch [Threading.AbandonedMutexException] { $locked=$true }
        if (!$locked) { return $false }
        return (Confirm-OwnedModule $module)
    } finally {
        if ($locked) { $mutex.ReleaseMutex() }
        $mutex.Dispose()
    }
}

function Confirm-OwnedModule([string]$module) {
    $file=Join-Path $PSScriptRoot ($module+'.lean')
    $obj=Join-Path (Join-Path $objects 'FCBulk') ($module+'.olean')
    if (!(Test-Path -LiteralPath $file)) { return $false }
    if ((Test-Path -LiteralPath $obj) -and
        ((Get-Item -LiteralPath $obj).LastWriteTimeUtc -ge (Get-Item -LiteralPath $file).LastWriteTimeUtc)) {
        return $true
    }
    $numbersSeparate=Test-Path -LiteralPath (Join-Path $PSScriptRoot ($module+'Data.lean'))
    if ($PrecheckedData -and $module -notin $targets -and !$numbersSeparate) { return $false }
    $reader=[IO.File]::OpenText($file)
    try {
        while (($line=$reader.ReadLine()) -match '^import ([A-Za-z0-9_.]+)$') {
            $needed=Join-Path $objects ($Matches[1].Replace('.','\')+'.olean')
            if (!(Test-Path -LiteralPath $needed)) { return $false }
        }
    } finally { $reader.Dispose() }
    $quick=$module -in @('ConeComplete','ConePriorProofs','ConeDegreeFive','ConePriority',
        'ConeSevenFoundation','ConeEightFoundation','ConeSupplementFoundation') -or $numbersSeparate
    $replayLog=Join-Path $PSScriptRoot ('.build\strict-'+$module+'.log')
    while ($true) {
        try {
            & $checker "FCBulk\$module.lean" -Strict -Emit -Quick:$quick | Tee-Object -FilePath $replayLog | Out-Host
            return $true
        } catch {
            if ($_.Exception.Message -notmatch 'slot timed out') {
                Write-Warning "Strict check failed for $module. See $replayLog."
                throw
            }
        }
    }
}

Push-Location -LiteralPath $PSScriptRoot
try {
    if ($Stage -eq 'supplementVolumes') {
        $order=@(python -B ConeCatalogue.py --plan all | Where-Object { $_ -like 'ConeSupplementVolume*' })
    } elseif ($Stage -eq 'eightVolumes') {
        $order=@(python -B ConeCatalogue.py --plan all | Where-Object { $_ -like 'ConeEightPack*' -or
            $_ -like 'ConeEightVolume*' -or $_ -eq 'Seed0751' })
    } else {
        $order=@(python -B ConeCatalogue.py --plan $Stage)
    }
    if ($LASTEXITCODE) { throw 'Could not read catalogue partition.' }
    $targets=@()
    if ($Stage -in @('five','priority','eight','supplement','all')) { $targets+='ConeDegreeFive' }
    if ($Stage -in @('priority','eight','supplement','all')) { $targets+='ConePriority' }
    if ($Stage -in @('seven','all')) { $targets+='ConeSevenFoundation' }
    if ($Stage -in @('eight','all')) { $targets+='ConeEightFoundation' }
    if ($Stage -in @('supplement','all')) { $targets+='ConeSupplementFoundation' }
    if ($Stage -eq 'all') { $targets+=@('ConeAll','ConeComplete') }
    $sequence=@()
    for ($k=0; $k -lt $order.Count; $k++) {
        $module=$order[$k]
        $sequence+=$module
        $next=if ($k+1 -lt $order.Count) { $order[$k+1] } else { '' }
        foreach ($pair in @(
            @('ConeFive','ConeDegreeFive'),@('ConeOther','ConePriority'),
            @('ConeSeven','ConeSevenFoundation'),@('ConeEight','ConeEightFoundation'),
            @('ConeSupplement','ConeSupplementFoundation')
        )) {
            if ($module.StartsWith($pair[0]) -and !$next.StartsWith($pair[0]) -and $pair[1] -in $targets) {
                $sequence+=$pair[1]
            }
        }
    }
    if ($Stage -eq 'all') { $sequence+=@('ConeAll','ConeComplete') }
    while ($done.Count -lt ($order.Count+$targets.Count)) {
        $madeProgress=$false
        foreach ($module in $sequence) {
            if ($done.Contains($module)) { continue }
            if (!(Test-Path -LiteralPath (Join-Path $PSScriptRoot ($module+'.lean'))) -and $module -in $order) {
                python -B ConeCatalogue.py --name $module | Out-Host
                if ($LASTEXITCODE) { throw "Failed to generate $module." }
            }
            if (Confirm-Module $module) {
                [void]$done.Add($module)
                $madeProgress=$true
                Write-Output "Verified $module ($($done.Count)/$($order.Count+$targets.Count))"
                break
            }
        }
        if (!$madeProgress) {
            if (!$WaitForInputs) {
                $pending=@(($order+$targets) | Where-Object { !$done.Contains($_) })
                throw "Waiting for numeric certificates or imported proof objects for $($pending -join ', ')."
            }
            Start-Sleep -Seconds 15
        }
    }
} finally {
    Pop-Location
}
