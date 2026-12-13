param(
    [ValidateRange(1,2)][int]$Jobs=2,
    [switch]$Resume,
    [switch]$Regenerate,
    [switch]$Bounded,
    [switch]$Unrestricted,
    [switch]$SkipSupport
)
$ErrorActionPreference='Stop'
if($Bounded -and $Unrestricted){throw 'Select one seed replay mode'}
$Bounded=!$Unrestricted
$researchDir = (Resolve-Path -LiteralPath (Join-Path $PSScriptRoot '..\..\..\..')).Path

$root=$researchDir
$base=Join-Path $root 'formal\ddf-explorations\ThreeProblems'
$own=Join-Path $base 'FCSeedEight'
if ($PSScriptRoot -ine $own) {throw 'Run this script from its directory in the research library.'}
$work=[IO.Directory]::CreateDirectory((Join-Path $own '.build')).FullName
$logs=[IO.Directory]::CreateDirectory((Join-Path $work 'checks')).FullName
$art=Join-Path $base '.build\FCSeedEight'
$oldTemp,$oldTmp=$env:TEMP,$env:TMP
Push-Location -LiteralPath $own
try {
    $env:TEMP,$env:TMP=$work,$work
    $support=@('Pattern','Sieve','Swaps','Fast','Reduction')
    $finish=@('Layer5','Layer6','Layer7','Layer8','Layer9','AllChoices')
    if($Bounded){
        $support+='DegreeSeed'
        $finish=@('Marked5','Marked6','Layer7','Layer8','Layer9','MinSeed','Seed')
    }else{$support+='Packed'}
    if($Regenerate){
        & python -B Catalogues.py
        if($LASTEXITCODE){throw 'Reading the Lean catalogue inputs failed'}
        $native=@('Generate','Reduce')
        if($Bounded){$native+='DegreeReduction'}
        foreach($tool in $native) {
            & clang++ -std=c++20 -O3 -march=native "$tool.cpp" -o "$work\$tool.exe"
            if($LASTEXITCODE){throw "Compilation failed for $tool"}
        }
        & "$work\Generate.exe" "$work\inputs" $work
        if($LASTEXITCODE){throw 'Witness generation failed'}
        & "$work\Reduce.exe" "$work\cover.txt" "$work\reduced.txt"
        if($LASTEXITCODE){throw 'Witness reduction failed'}
        & python -B Emit.py
        if($LASTEXITCODE){throw 'Writing the Lean modules failed'}
        if($Bounded){
            & "$work\DegreeReduction.exe" "$work\inputs\n7.txt" "$work\cover.txt" "$work\degree-cover.txt"
            if($LASTEXITCODE){throw 'Degree witness generation failed'}
            & "$work\Reduce.exe" "$work\degree-cover.txt" "$work\degree-reduced.txt"
            if($LASTEXITCODE){throw 'Degree witness reduction failed'}
            & python -B Bounded.py
            if($LASTEXITCODE){throw 'Writing the minimum-degree modules failed'}
            & python -B Audit.py
            if($LASTEXITCODE){throw 'The serialized certificate audit failed'}
        }
    }
    if(!$SkipSupport){
        $targets=if($Bounded){@('FCSeedEight.DegreeSeed','FCExact.BulkSmall')}else{@('FCSeedEight.Packed','FCSeedEight.Reduction')}
        $plan=@(& ..\ReplayLean.ps1 -Modules $targets -PlanOnly)
        $staleExternal=@($plan | Where-Object {
            if((Split-Path $_ -Parent) -eq 'FCSeedEight'){return $false}
            $src=Get-Item -LiteralPath (Join-Path $base $_)
            $obj=Get-Item -LiteralPath (Join-Path "$base\.build" ([IO.Path]::ChangeExtension($_,'olean'))) -ErrorAction SilentlyContinue
            !$obj -or $obj.LastWriteTimeUtc -lt $src.LastWriteTimeUtc
        }).Count -gt 0
        foreach($file in $plan){
            $area=Split-Path $file -Parent
            if($staleExternal -or $area -eq 'FCSeedEight'){
                & .\CheckSeed.ps1 -Area $area -Module ([IO.Path]::GetFileNameWithoutExtension($file))
            }
        }
    }
    $deps=$support | ForEach-Object {
        Get-Item -LiteralPath "$art\$_.olean"
    }
    $last=($deps | Sort-Object LastWriteTimeUtc -Descending | Select-Object -First 1).LastWriteTimeUtc
    $sourcePattern=if($Bounded){'^(Marked[56]|Batch[789])_[0-9]+\.lean$'}else{'^Batch[5-9]_[0-9]+\.lean$'}
    $queue=@(Get-ChildItem -LiteralPath $own -File -Filter '*.lean' | Where-Object {
        $_.Name -match $sourcePattern
    } | Sort-Object Name -Descending)
    $useResume=[bool]$Resume
    $results=@($queue | ForEach-Object -ThrottleLimit $Jobs -Parallel {
        $ErrorActionPreference='Stop'
        $src=Get-Item -LiteralPath $_.FullName
        if($using:useResume){
            $existing=Get-Item -LiteralPath (Join-Path $using:art ($src.BaseName+'.olean')) -ErrorAction SilentlyContinue
            if($existing -and $existing.LastWriteTimeUtc -ge $src.LastWriteTimeUtc -and
               $existing.LastWriteTimeUtc -ge [datetime]$using:last){
                return [pscustomobject]@{File=$src.Name;Passed=$true}
            }
        }
        $log=Join-Path $using:logs ($src.BaseName+'.log')
        Push-Location -LiteralPath $using:own
        try {
            & .\CheckSeed.ps1 -Module $src.BaseName *> $log
            [pscustomobject]@{File=$src.Name;Passed=$true}
        } catch {
            $_ | Out-String | Add-Content -LiteralPath $log
            [pscustomobject]@{File=$src.Name;Passed=$false}
        } finally {Pop-Location}
    })
    $failed=@($results | Where-Object { !$_.Passed })
    if($failed.Count){throw ('Failed batches: '+(($failed | ForEach-Object File) -join ', '))}
    foreach($file in $finish){
        & .\CheckSeed.ps1 -Module $file
    }
} finally {
    $env:TEMP,$env:TMP=$oldTemp,$oldTmp
    Pop-Location
}

