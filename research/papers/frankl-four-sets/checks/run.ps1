# From the paper directory run pwsh -NoProfile -File checks/run.ps1
$ErrorActionPreference = 'Stop'
$build = [IO.Path]::GetFullPath("$PSScriptRoot\..\..\..\..\build\frankl-four-sets\replay")
New-Item -ItemType Directory -Path $build -Force | Out-Null
$oldTemp = $env:TEMP
$oldTmp = $env:TMP
$oldCxx = $env:CXX
function Invoke-PaperCheck {
    param([string]$Folder, [string]$Program, [string[]]$Parameters)
    Push-Location -LiteralPath (Join-Path $PSScriptRoot $Folder)
    try {
        Write-Output "Checking $Folder / $Program $Parameters"
        & $Program @Parameters
        if ($LASTEXITCODE) { throw "Check failed in $Folder with exit code $LASTEXITCODE." }
    } finally {
        Pop-Location
    }
}
function Confirm-SharedTables {
    param([string]$Folder, [string[]]$Files)
    foreach ($name in $Files) {
        $a = [IO.File]::ReadAllText("$PSScriptRoot\bases\data\$name")
        $b = [IO.File]::ReadAllText("$PSScriptRoot\$Folder\$name")
        if ($a.Replace([string][char]13, '') -cne $b.Replace([string][char]13, '')) {
            throw "Mismatched shared table $name in $Folder."
        }
    }
    Write-Output "Checked $($Files.Count) shared tables in $Folder."
}
try {
    if (!$env:CXX) { $env:CXX = 'clang++' }
    $env:TEMP = $build
    $env:TMP = $build
    Invoke-PaperCheck '.' python @('-B','-c','import sys; assert sys.version_info >= (3,10); sys.exit(0 if __debug__ else 1)')
    $roots = @('roots13.txt', 'roots14.txt', 'roots15.txt', 'ten_input8.txt')
    $shared = $roots + @('ten_input7.txt', 'pre7_need.txt', 'pre8_need.txt', 'c18.strict.txt', 'c19.rem')
    Confirm-SharedTables 'replay\data' $shared
    Confirm-SharedTables 'twelve\pair\data' $shared
    Confirm-SharedTables 'twelve\stars\data' $roots
    Confirm-SharedTables 'thirteen\stars' @('c18.strict.txt', 'c19.rem')
    foreach ($name in @('check', 'pair_average', 'pair_cover', 'strong_check', 'check_pair_degrees')) {
        Invoke-PaperCheck 'local' python @('-B', "$name.py")
    }
    Invoke-PaperCheck 'support' python @('-B','check.py')
    Invoke-PaperCheck 'asymptotic' python @('-B','check_components.py')
    Invoke-PaperCheck 'asymptotic' python @('-B','ordinary.py')
    Invoke-PaperCheck 'asymptotic' python @('-B','m15.py')
    Invoke-PaperCheck 'asymptotic' python @('-B','check_bounds.py')
    Invoke-PaperCheck 'asymptotic' python @('-B','clean_step.py')
    Invoke-PaperCheck 'bases' python @('-B', 'check.py')
    Invoke-PaperCheck 'ten' python @('-B', 'lower.py')
    foreach ($dir in @('replay', 'twelve\pair')) {
        $exe = Join-Path $build (($dir -replace '\\','-') + '.exe')
        Invoke-PaperCheck $dir $env:CXX @('-std=c++20','-O3','verify.cpp','-o',$exe)
        Invoke-PaperCheck $dir $exe @()
    }
    Invoke-PaperCheck 'twelve' python @('-B','stars/check.py')
    Invoke-PaperCheck 'twelve' python @('-B','local/verify12.py')
    Invoke-PaperCheck 'thirteen' python @('-B','check.py')
    foreach ($test in @('zero/check', 'one/check', 'HubCases', 'MonotoneStars', 'main/check', 'FourthFloor')) {
        Invoke-PaperCheck 'density' python @('-B', "$test.py")
    }
    foreach ($test in @('paired','check_prefix','check_short','small_maxima','ordered19','EqTwelve','sixteen','seventeen','pair_count')) {
        Invoke-PaperCheck 'structure' python @('-B', "$test.py")
    }
    Invoke-PaperCheck 'structure' python @('-B','Double12.py','../bases/data')
    $exe = Join-Path $build 'eq28.exe'
    Invoke-PaperCheck 'twelve\pair' $env:CXX @('-std=c++20','-O3','eq28.cpp','-o',$exe)
    Invoke-PaperCheck 'twelve\pair' $exe @()
    $exe = Join-Path $build 'mixed_flow.exe'
    Invoke-PaperCheck 'mixed' $env:CXX @('-std=c++20','-O2','mixed_flow.cpp','-o',$exe)
    Invoke-PaperCheck 'mixed' python @('-B','mixed.py',$exe)
    Invoke-PaperCheck 'mixed' python @('-B','MixedProfile.py')
    Write-Output 'PASS  All computational checks for the paper.'
} finally {
    $env:TEMP = $oldTemp
    $env:TMP = $oldTmp
    $env:CXX = $oldCxx
}
