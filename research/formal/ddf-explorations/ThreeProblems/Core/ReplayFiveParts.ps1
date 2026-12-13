# Replay the independent finite prefix certificates in a bounded worker pool.
# The aggregate theorem can also be checked in order by ReplayLean.ps1.
param(
    [ValidateRange(1,7)][int]$Workers = 2,
    [switch]$Resume,
    [switch]$PlanOnly
)
$ErrorActionPreference='Stop'
$researchDir = (Resolve-Path -LiteralPath (Join-Path $PSScriptRoot '..\..\..\..')).Path

$root=$researchDir
$base=Join-Path $root 'formal\ddf-explorations\ThreeProblems'
if ($PSScriptRoot -ine (Join-Path $base 'Core')) {throw 'Run this script from its directory in the research library.'}
$cache = Join-Path $PSScriptRoot '.build'
[void][IO.Directory]::CreateDirectory($cache)
function Get-FiveInputs {
    # A change in a rank table need not change FiveTests.olean itself.
    # Tie the receipts to every local input, the checker and its toolchain.
    $inputs = @("$base\Check.ps1","$root\formal\ddf-lean\lean-toolchain")
    foreach ($file in (& "$base\ReplayLean.ps1" -Modules Core.FiveTests -PlanOnly)) {
        $src = Get-Item -LiteralPath "$base\$file"
        $obj = Get-Item -LiteralPath "$base\.build\$([IO.Path]::ChangeExtension($file,'olean'))"
        if ($src.LastWriteTimeUtc -gt $obj.LastWriteTimeUtc) {throw "Rebuild $file before checking batches"}
        $inputs += $src.FullName,$obj.FullName
    }
    $text = (Get-FileHash -LiteralPath $inputs | ForEach-Object { "$($_.Path) $($_.Hash)" }) -join '|'
    [Convert]::ToHexString([Security.Cryptography.SHA256]::HashData([Text.Encoding]::UTF8.GetBytes($text)))
}
function Test-FiveReceipt([IO.FileInfo]$Part, [string]$Fingerprint) {
    $id = $Part.BaseName
    $checkpoint = Join-Path $cache "$id.checked"
    $output = Join-Path $base ".build\Core\$id.olean"
    if (!(Test-Path -LiteralPath $output) -or !(Test-Path -LiteralPath $checkpoint)) {return $false}
    $signature = "$Fingerprint $((Get-FileHash -LiteralPath $Part.FullName).Hash) $((Get-FileHash -LiteralPath $output).Hash)"
    (Get-Content -LiteralPath $checkpoint -Raw).Trim() -ceq $signature
}
$stamp = Get-FiveInputs
$items = @(Get-ChildItem -LiteralPath $PSScriptRoot -Filter 'FivePart*.lean' -File | Sort-Object Name)
if ($items.Count -ne 99) {throw 'The expected 99 finite partitions are required'}
$pending = @($items | Where-Object { !$Resume -or !(Test-FiveReceipt $_ $stamp) })
if ($PlanOnly) { $pending.Name; return }
Write-Output "Checking $($pending.Count) of $($items.Count) finite batches."
$pending | ForEach-Object -Parallel {
    $ErrorActionPreference='Stop'
    $base=$using:base
    $cache=$using:cache
    $stamp=$using:stamp
    $id=$_.BaseName
    $source=$_.FullName
    $log=Join-Path $cache "$id.log"
    $file="Core\$id.lean"
    $digest=(Get-FileHash -LiteralPath $source).Hash
    # Check.ps1 sets LEAN_PATH for its child. Give each concurrent check its own environment.
    & (Join-Path $PSHOME 'pwsh.exe') -NoLogo -File "$base\Check.ps1" $file -Strict -Emit *> $log
    if ($LASTEXITCODE -ne 0 -or !(Test-Path -LiteralPath "$base\.build\Core\$id.olean") -or
        (Get-Content -LiteralPath $log -Tail 1) -cne "PASS $file") {throw "Failed $file"}
    if ((Get-FileHash -LiteralPath $source).Hash -cne $digest) {throw "Source changed during $id"}
    $artifact = (Get-FileHash -LiteralPath "$base\.build\Core\$id.olean").Hash
    [IO.File]::WriteAllText((Join-Path $cache "$id.checked"),"$stamp $digest $artifact")
    Write-Output "PASS $id $(Get-Date -Format 'HH:mm:ss')"
} -ThrottleLimit $Workers
if ((Get-FiveInputs) -cne $stamp) {throw 'Dependencies changed during replay'}
foreach ($part in $items) {
    if (!(Test-FiveReceipt $part $stamp)) {throw "Incomplete $($part.Name)"}
}
foreach ($id in 'FiveChecked8','FiveChecked9') {
    & "$base\Check.ps1" "Core\$id.lean" -Strict -Emit
}
