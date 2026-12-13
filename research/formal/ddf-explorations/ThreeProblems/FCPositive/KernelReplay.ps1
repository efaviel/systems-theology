# Rebuild a selected FCPositive theorem and its local Lean dependencies.
param([switch]$Regenerate,[switch]$Fresh,[int]$LimitMiB=8192,
    [ValidatePattern('^FCPositive\.[A-Za-z0-9_]+$')][string]$Module='FCPositive.Survivors')
$ErrorActionPreference='Stop'
$taskProc=Get-Process -Id $PID
$availableCpu=$taskProc.ProcessorAffinity.ToInt64()
$taskCpu=$availableCpu -band 12
if($taskCpu -ne 12){
  $firstCpu=($availableCpu -band (-$availableCpu))
  $otherCpu=$availableCpu -bxor $firstCpu
  $taskCpu=$firstCpu -bor ($otherCpu -band (-$otherCpu))
}
$taskProc.ProcessorAffinity=[IntPtr]$taskCpu
$researchDir = (Resolve-Path -LiteralPath (Join-Path $PSScriptRoot '..\..\..\..')).Path

$repo=$researchDir
$base=Join-Path $repo 'formal\ddf-explorations\ThreeProblems'
$owned=Join-Path $base 'FCPositive'
if ($PSScriptRoot -ine $owned) {throw 'Run this script from its directory in the research library.'}
$work=[IO.Directory]::CreateDirectory((Join-Path $owned '.build')).FullName
$done=[Collections.Generic.HashSet[string]]::new([StringComparer]::Ordinal)
$newestSource=[Collections.Generic.Dictionary[string,DateTime]]::new([StringComparer]::Ordinal)
function Invoke-Strict([string]$module){
    $log=Join-Path $work "strict-$PID-out.log"
    $err=Join-Path $work "strict-$PID-err.log"
    $arguments=@('-NoProfile','-NonInteractive','-File',(Join-Path $base 'Check.ps1'),$module,'-Strict','-Emit')
    $p=Start-Process pwsh -PassThru -WindowStyle Hidden -ArgumentList $arguments -RedirectStandardOutput $log -RedirectStandardError $err
    $maximum=0
    while(-not $p.HasExited){
        foreach($item in Get-CimInstance Win32_Process -Filter "ParentProcessId=$($p.Id) AND Name='lean.exe'"){
            $lean=Get-Process -Id $item.ProcessId -ErrorAction SilentlyContinue
            if($null -ne $lean){
                $mb=[math]::Round($lean.WorkingSet64/1MB)
                $maximum=[math]::Max($maximum,$mb)
                if($mb -gt $LimitMiB){Stop-Process -Id $lean.Id}
            }
        }
        [Threading.Thread]::Sleep(750)
        $p.Refresh()
    }
    Get-Content -LiteralPath $log
    Get-Content -LiteralPath $err
    if($p.ExitCode -ne 0){throw "$module failed, sampled peak $maximum MiB"}
    Write-Output "Sampled peak $maximum MiB"
}
function Visit-Module([string]$name){
    if(!$done.Add($name)){return}
    $file=$name.Replace('.','\')+'.lean'
    $src=Join-Path $base $file
    $obj=Join-Path "$base\.build" ($name.Replace('.','\')+'.olean')
    $latest=(Get-Item -LiteralPath $src).LastWriteTimeUtc
    foreach($line in Get-Content -LiteralPath $src -TotalCount 40){
        if($line -match '^import ([A-Za-z0-9_]+\.[A-Za-z0-9_]+)\s*$'){
            $dep=$Matches[1]
            $relative=$dep.Replace('.','\')
            if(Test-Path -LiteralPath (Join-Path $base ($relative+'.lean'))){
                Visit-Module $dep
                $stamp=$newestSource[$dep]
                if($stamp -gt $latest){$latest=$stamp}
            }
        }
    }
    $newestSource[$name]=$latest
    if($Fresh -or !(Test-Path -LiteralPath $obj) -or (Get-Item -LiteralPath $obj).LastWriteTimeUtc -lt $latest){
        Invoke-Strict $file
    }
}
Push-Location -LiteralPath $owned
try {
    if($Regenerate){
        $recipe=[Collections.Generic.List[string[]]]::new()
        switch -Regex ($Module){
            '^FCPositive\.Survivors$' {
                $recipe.Add(@('Monotone.py','--regenerate'))
                $recipe.Add(@('GeneratePieces.py'))
                $recipe.Add(@('GeneratePacked.py','--replay'))
                $recipe.Add(@('GenerateTables.py'))
                break
            }
            '^FCPositive\.PairCover$' {
                $recipe.Add(@('PairData.py'))
                $recipe.Add(@('PairReplay.py'))
                break
            }
            '^FCPositive\.AmbientCaps$' {
                $recipe.Add(@('ClawGenerate.py'))
                $recipe.Add(@('AmbientScores.py'))
                break
            }
            '^FCPositive\.ConeFallback(\d+)$' { $recipe.Add(@('ConeFallback.py',$Matches[1]));break }
            '^FCPositive\.Claw(Terminal|Tight|Cylinder)$' { $recipe.Add(@('ClawGenerate.py'));break }
            '^FCPositive\.ClawGap$' { $recipe.Add(@('ClawGap.py','--fresh'));break }
            default {throw "No regeneration recipe for $Module"}
        }
        foreach($arguments in $recipe){
            & python -B @arguments
            if($LASTEXITCODE){throw "Generator failed for $Module"}
        }
    }
    Visit-Module $Module
    Write-Output "$Module is current across $($done.Count) local research modules."
} finally {
    Pop-Location
}

