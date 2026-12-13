# Replay the packed branch-free certificates with one Lean worker.
param(
    [int[]]$Groups,
    [switch]$AllGroups,
    [switch]$Fresh,
    [int]$AfterProcess = 0
)
$ErrorActionPreference = 'Stop'
$researchDir = (Resolve-Path -LiteralPath (Join-Path $PSScriptRoot '..\..\..\..')).Path

$checkoutPath = $researchDir
$researchPath = Join-Path $checkoutPath 'formal\ddf-explorations\ThreeProblems'
$anchorPath = Join-Path $researchPath 'FCAnchors'
if ((Resolve-Path -LiteralPath $PSScriptRoot).Path -cne $anchorPath) {throw 'Run this script from its directory in the research library.'}
if (!$AllGroups -and !$Groups -and $Groups -ne 0) { throw 'Supply -AllGroups or -Groups' }
Push-Location -LiteralPath $anchorPath
try {
    $env:PYTHONDONTWRITEBYTECODE='1'
    $statePath=Join-Path $anchorPath '.build\cone-replay'
    [void][IO.Directory]::CreateDirectory($statePath)
    if ($AfterProcess -gt 0) {
        $earlier=Get-Process -Id $AfterProcess -ErrorAction SilentlyContinue
        if ($earlier) {
            Write-Output "Waiting for prior Lean worker $AfterProcess"
            $earlier.WaitForExit()
        }
    }
    $nGroups=[int](python -B ConeCases.py --groups)
    if ($LASTEXITCODE -ne 0 -or $nGroups -le 0) { throw 'Unable to read the frozen grouped certificates' }
    if ($AllGroups) { $Groups=0..($nGroups-1) }
    $failed=[System.Collections.Generic.List[int]]::new()
    foreach($groupId in $Groups) {
        if ($AllGroups -and $groupId -ge [int](python -B ConeCases.py --groups)) { break }
        if ($groupId -lt 0 -or $groupId -ge $nGroups) { throw "Unknown group $groupId" }
        $name='ConeBatch'+$groupId.ToString('D2')
        $source=Join-Path $anchorPath ($name+'.lean')
        $object=Join-Path $researchPath ('.build\FCAnchors\'+$name+'.olean')
        $receipt=Join-Path $statePath ($name+'.json')
        $log=Join-Path $statePath ($name+'.log')
        & python -B ConeCases.py --batch $groupId
        if ($LASTEXITCODE -ne 0) { throw "Invalid certificate for $name" }
        $sourceHash=(Get-FileHash -LiteralPath $source).Hash
        if (!$Fresh -and (Test-Path -LiteralPath $object) -and (Test-Path -LiteralPath $receipt)) {
            $r=(Get-Content -LiteralPath $receipt -Raw | ConvertFrom-Json)
            if ($r.source -ceq $sourceHash -and $r.object -ceq (Get-FileHash -LiteralPath $object).Hash) {
                Write-Output "Verified earlier $name"
                continue
            }
        }
        $time=[Diagnostics.Stopwatch]::StartNew()
        try {
            $done=$false
            for ($attempt=0;$attempt -lt 3;$attempt++) {
                try {
                    & ..\Check.ps1 ('FCAnchors\'+$name+'.lean') -Strict -Emit 2>&1 | Tee-Object -FilePath $log
                    $done=$true
                    break
                } catch {
                    if ($_.Exception.Message -notmatch 'slot timed out' -or $attempt -eq 2) { throw }
                }
            }
            $text=Get-Content -LiteralPath $log -Raw
            $printed=[regex]::Matches($text,"source\d+' depends on axioms: \[([^\]]*)\]")
            $expected=([regex]::Matches((Get-Content -LiteralPath $source -Raw),'(?m)^#print axioms source\d+')).Count
            if (!$done -or $text -notmatch ('PASS FCAnchors\\'+$name+'\.lean') -or
                $printed.Count -ne $expected -or $expected -lt 1) { throw 'Missing strict source evidence' }
            foreach ($foot in $printed) {
                $names=$foot.Groups[1].Value.Trim()
                if ($names -and @($names.Split(',') | ForEach-Object {$_.Trim()} |
                    Where-Object {$_ -notin @('propext','Classical.choice','Quot.sound')}).Count) {
                    throw 'Unexpected source axiom'
                }
            }
            $meta=[ordered]@{source=$sourceHash;object=(Get-FileHash -LiteralPath $object).Hash;
                count=$expected;seconds=[int]$time.Elapsed.TotalSeconds;utc=[datetime]::UtcNow.ToString('o')}
            $new=$receipt+'.new'
            $meta | ConvertTo-Json -Compress | Set-Content -LiteralPath $new -Encoding utf8
            Move-Item -LiteralPath $new -Destination $receipt -Force
            Write-Output "Verified $name, $expected sources in $($meta.seconds) seconds"
        } catch {
            $failed.Add($groupId)
            Add-Content -LiteralPath $log -Value $_.Exception.Message
            Write-Output "Unfinished $name, $($_.Exception.Message)"
        }
    }
    if ($failed.Count) { throw ('Unfinished source groups '+($failed -join ', ')) }
} finally {
    Pop-Location
}

