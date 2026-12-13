# Reproduce the two-port identity checks and the parity and degree-class searches.
param([ValidateSet('all','ports','parity','nested','rank')][string]$Mode='all')
$ErrorActionPreference='Stop'
$researchDir = (Resolve-Path -LiteralPath (Join-Path $PSScriptRoot '..\..\..\..')).Path

$root=$researchDir
$here=Join-Path $root 'formal\ddf-explorations\ThreeProblems\DeckGraphs'
if($PSScriptRoot -ine $here){throw 'Unexpected experiment directory'}
$oldTmp=$env:TMP
$oldTemp=$env:TEMP
function Compile-Research([string]$name){
    $exe=Join-Path $here ".build\$name.exe"
    & clang++ -std=c++20 -O3 -march=native -Wall -Wextra -Wno-unused-function "$name.cpp" -o $exe
    if($LASTEXITCODE -ne 0){throw "Compilation failed for $name"}
    return $exe
}
Push-Location -LiteralPath $here
try {
    [void][IO.Directory]::CreateDirectory((Join-Path $here '.build'))
    $env:TMP=$env:TEMP=(Resolve-Path -LiteralPath .build).Path
    if($Mode -in 'all','ports'){
        $exe=Compile-Research 'port_catalog'
        & $exe 5 10 > .build/allPorts.txt
        if($LASTEXITCODE -ne 0){throw 'Marked port catalog failed'}
        Get-Content .build/allPorts.txt | Select-String '^all_posets'
        & python -B port_contract.py
        if($LASTEXITCODE -ne 0){throw 'Signed port-profile contraction failed'}
        & ..\Check.ps1 'DeckGraphs\SwitchConvolution.lean' -Strict
    }
    if($Mode -in 'all','parity','nested'){
        $exe=Compile-Research 'experiments'
        & $exe controls
        if($LASTEXITCODE -ne 0){throw 'Experimental controls failed'}
        if($Mode -in 'all','parity'){
            & $exe edgeCore | Tee-Object -FilePath .build/edgeCore.log
            if($LASTEXITCODE -ne 0){throw 'Fixed edge counts failed'}
            & $exe parity10 | Tee-Object -FilePath .build/completeParity10.log
            if($LASTEXITCODE -ne 0){throw 'Full parity orbit count failed'}
        }
        if($Mode -in 'all','nested'){
            & $exe nested | Tee-Object -FilePath .build/nested.log
            if($LASTEXITCODE -ne 0){throw 'Nested parity search failed'}
        }
    }
    if($Mode -in 'all','rank'){
        $exe=Compile-Research 'uniform_degree'
        $files=@()
        $jobs=@(@(5,12,17),@(5,11,16),@(6,6,17,'exception'),@(5,5,17,'all'))
        foreach($job in $jobs){
            $file=Join-Path '.build' ("rank-"+($job -join '-')+'.log')
            & $exe @job | Tee-Object -FilePath $file
            if($LASTEXITCODE -ne 0){throw "Rank search failed for $job"}
            $files+=$file
        }
        & python -B uniform_count.py --complete @files
        if($LASTEXITCODE -ne 0){throw 'Independent rank count audit failed'}
    }
} finally {
    $env:TMP=$oldTmp
    $env:TEMP=$oldTemp
    Pop-Location
}
