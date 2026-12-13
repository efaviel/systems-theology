param([Parameter(Mandatory)][ValidatePattern('^[A-Za-z0-9_]+$')][string]$Module,
    [ValidatePattern('^[A-Za-z0-9_]+$')][string]$Area='FCSeedEight')
$ErrorActionPreference='Stop'
$gate=[Threading.Semaphore]::new(2,2,'Local\DDF_FCSeedEight_Two_Kernels_v1')
$entered=$false
Push-Location -LiteralPath $PSScriptRoot
try {
    $entered=$gate.WaitOne([TimeSpan]::FromHours(12))
    if(!$entered){throw 'The seed checker queue timed out'}
    $quick = $Area -eq 'FCSeedEight' -and $Module -match '^(Sieve|Fast|Packed|Reduction|DegreeSeed|Layer[5-9]|Marked[56]|Seed|TriangleMoment)$'
    # Every invocation of the shared checker restores its own LEAN_PATH.
    # Parallel PowerShell runspaces otherwise share a process environment.
    $processArgs=@('-NoLogo','-NoProfile','-NonInteractive','-File',(Join-Path $PSScriptRoot '..\Check.ps1'),
        ($Area+'\'+$Module+'.lean'),'-Strict','-Emit')
    if($quick){$processArgs+='-Quick'}
    while($true){
        $lines=@(& pwsh @processArgs 2>&1)
        $code=$LASTEXITCODE
        foreach($line in $lines){Write-Output ([string]$line)}
        if($code -eq 0){break}
        if(@($lines | Where-Object {([string]$_).Contains('Lean slot timed out')}).Count -eq 0){
            throw "Strict Lean check failed for $Area\$Module"
        }
    }
} finally {
    if($entered){[void]$gate.Release()}
    $gate.Dispose()
    Pop-Location
}

