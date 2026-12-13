# Verify the direct nine-point source table through one strict Lean worker.
param(
    [ValidateRange(0,112)][int[]]$Indices,
    [switch]$All,
    [switch]$Fresh,
    [int]$AfterProcess = 0,
    [ValidateRange(50,5000)][int]$PieceBudget = 850
)
$ErrorActionPreference = 'Stop'
$researchDir = (Resolve-Path -LiteralPath (Join-Path $PSScriptRoot '..\..\..\..')).Path

$checkoutPath = $researchDir
$researchPath = Join-Path $checkoutPath 'formal\ddf-explorations\ThreeProblems'
$anchorPath = Join-Path $researchPath 'FCAnchors'
if ((Resolve-Path -LiteralPath $PSScriptRoot).Path -cne $anchorPath) { throw 'Expected the canonical anchor directory' }
if (!$All -and !$Indices) { throw 'Supply -All or the desired -Indices' }
Push-Location -LiteralPath $anchorPath
try {
    $env:PYTHONDONTWRITEBYTECODE = '1'
    $env:OPENBLAS_NUM_THREADS = '1'
    $env:PYTHONPATH = (Resolve-Path ..\.build\py).Path
    $statePath = Join-Path $anchorPath '.build\direct-replay'
    [void][IO.Directory]::CreateDirectory($statePath)
    $inputHash = (Get-FileHash -LiteralPath .\DirectSources.json.gz).Hash
    if ($AfterProcess -gt 0) {
        $olderWorker = Get-Process -Id $AfterProcess -ErrorAction SilentlyContinue
        if ($olderWorker) {
            Write-Output "Waiting for the existing direct source worker $AfterProcess"
            $olderWorker.WaitForExit()
        }
    }
    if ($All) {
        $ordered = ((python -B DirectMatrix.py --order).Trim() -split ' ') | ForEach-Object { [int]$_ }
        if ($LASTEXITCODE -ne 0 -or $ordered.Count -ne 113) { throw 'Invalid direct source order' }
    } else {
        $ordered = $Indices | Select-Object -Unique
    }
    $failed = [System.Collections.Generic.List[int]]::new()
    foreach ($index in $ordered) {
        $name = 'DirectSource' + $index.ToString('D3')
        $src = Join-Path $anchorPath ($name + '.lean')
        $obj = Join-Path $researchPath ('.build\FCAnchors\' + $name + '.olean')
        $receipt = Join-Path $statePath ($name + '.json')
        $completed = $false
        if (!$Fresh -and (Test-Path -LiteralPath $receipt) -and
            (Test-Path -LiteralPath $src) -and (Test-Path -LiteralPath $obj)) {
            $r = Get-Content -LiteralPath $receipt -Raw | ConvertFrom-Json
            $completed = $r.bundle -ceq $inputHash -and
                $r.source -ceq (Get-FileHash -LiteralPath $src).Hash -and
                $r.object -ceq (Get-FileHash -LiteralPath $obj).Hash
        }
        if ($completed) { Write-Output "Verified earlier $name"; continue }
        foreach ($budget in @($PieceBudget, [Math]::Max(80,[int]($PieceBudget/3))) | Select-Object -Unique) {
            $watch = [Diagnostics.Stopwatch]::StartNew()
            $snapshot = (Test-Path -LiteralPath (Join-Path $statePath 'use-snapshots')) -and
                (Test-Path -LiteralPath (Join-Path $researchPath '.build\FCBulk\CheckedNodes.olean'))
            $flags = @('-B','-u','DirectMatrix.py',"$index",'--piece-budget',"$budget")
            if ($snapshot) { $flags += '--checkpoints' }
            $log = Join-Path $statePath ($name + '-' + $budget + '.log')
            try {
                Write-Output "Starting $name with piece budget $budget and checked snapshots $snapshot"
                & python @flags 2>&1 | Tee-Object -FilePath $log
                if ($LASTEXITCODE -ne 0) { throw 'Source preparation failed' }
                $checked = $false
                for ($queueTry = 0; $queueTry -lt 3; $queueTry++) {
                    try {
                        & ..\Check.ps1 ('FCAnchors\' + $name + '.lean') -Strict -Emit 2>&1 | Tee-Object -FilePath $log -Append
                        $checked = $true
                        break
                    } catch {
                        if ($_.Exception.Message -notmatch 'slot timed out' -or $queueTry -eq 2) { throw }
                    }
                }
                $trace = Get-Content -LiteralPath $log -Raw
                $footprint = [regex]::Match($trace, "positive' depends on axioms: \[([^\]]*)\]")
                $used = @()
                if ($footprint.Success -and $footprint.Groups[1].Value.Trim()) {
                    $used = $footprint.Groups[1].Value.Split(',') | ForEach-Object { $_.Trim() }
                }
                $foreign = @($used | Where-Object { $_ -notin @('propext','Classical.choice','Quot.sound') })
                if (!$checked -or $trace -notmatch ('PASS FCAnchors\\' + $name + '\.lean') -or
                    !$footprint.Success -or $foreign.Count) { throw 'Strict footprint check failed' }
                $metadata = [ordered]@{index=$index; bundle=$inputHash; source=(Get-FileHash -LiteralPath $src).Hash;
                    object=(Get-FileHash -LiteralPath $obj).Hash; budget=$budget; snapshots=$snapshot;
                    seconds=[int]$watch.Elapsed.TotalSeconds; utc=[datetime]::UtcNow.ToString('o')}
                $tempReceipt = $receipt + '.new'
                $metadata | ConvertTo-Json -Compress | Set-Content -LiteralPath $tempReceipt -Encoding utf8
                Move-Item -LiteralPath $tempReceipt -Destination $receipt -Force
                $completed = $true
                Write-Output "Completed $name in $($metadata.seconds) seconds"
                break
            } catch {
                $reason = $_.Exception.Message
                Write-Output "Retryable failure in $name at budget $budget, $reason"
                Add-Content -LiteralPath $log -Value $reason
            }
        }
        if (!$completed) { $failed.Add($index) }
    }
    if ($failed.Count) { throw ("Unfinished source indices " + ($failed -join ', ')) }
    if ($All) {
        & python -B DirectMatrix.py --join
        if ($LASTEXITCODE -ne 0) { throw 'Could not assemble the complete source conjunction' }
        & ..\Check.ps1 'FCAnchors\DirectAll.lean' -Strict -Emit
        if ($LASTEXITCODE -ne 0) { throw 'The complete source conjunction failed' }
    }
} finally {
    Pop-Location
}

