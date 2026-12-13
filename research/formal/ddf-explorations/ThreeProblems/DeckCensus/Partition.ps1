param(
    [ValidateRange(6,13)][int]$Size = 11,
    [ValidateRange(4,8)][int]$Deck = 6,
    [ValidateRange(1,16)][int]$Workers = 14,
    [ValidateRange(3,9)][int]$Depth = 9,
    [ValidateRange(1,18)][int]$RamGiB = 12,
    [ValidateRange(1000,30000000)][int]$Rows = 3000000,
    [ValidateRange(1,10000)][int]$Sample = 1,
    [ValidateRange(0,10000)][int]$Salt = 0,
    [ValidatePattern('^[a-zA-Z0-9_-]+$')][string]$Run = 'partition',
    [string]$ParentCounts = ''
)
$ErrorActionPreference = 'Stop'
$researchDir = (Resolve-Path -LiteralPath (Join-Path $PSScriptRoot '..\..\..\..')).Path

$root = $researchDir
$here = Join-Path $root 'formal\ddf-explorations\ThreeProblems\DeckCensus'
if ($PSScriptRoot -ine $here) {throw 'Run this script from its directory in the research library.'}
$dir = Join-Path $here '.build'
$out = Join-Path $dir $Run
$vars = @{
    GOENV = 'off'
    GOPROXY = 'off'
    GOTOOLCHAIN = 'local'
    GOWORK = 'off'
    GOMAXPROCS = '2'
    GOCACHE = Join-Path $dir 'go-cache'
    GOPATH = Join-Path $dir 'go-path'
    GOTMPDIR = $dir
    TEMP = $dir
    TMP = $dir
}
$was = @{}
Push-Location -LiteralPath $here
try {
    [void][IO.Directory]::CreateDirectory($out)
    foreach ($key in $vars.Keys) {
        $was[$key] = [Environment]::GetEnvironmentVariable($key, 'Process')
        [Environment]::SetEnvironmentVariable($key, $vars[$key], 'Process')
    }
    $exe = Join-Path $out 'partition.exe'
    & go test -c -p 2 -o $exe census.go audit.go Partition_test.go
    if ($LASTEXITCODE) { throw 'Build failed' }
    $prefixSize = [Math]::Min($Depth, $Size - 1)
    & $exe '-test.run=^TestPartitionCensus$' '-test.v' '-test.timeout=0' "-partN=$Size" "-partK=$Deck" "-depth=$prefixSize" "-threads=$Workers" "-rows=$Rows" "-ramGiB=$RamGiB" "-checkpoint=$out" "-sample=$Sample" "-salt=$Salt" "-parentCounts=$ParentCounts"
    if ($LASTEXITCODE) { throw 'Partitioned census failed' }
} finally {
    foreach ($key in $was.Keys) {
        [Environment]::SetEnvironmentVariable($key, $was[$key], 'Process')
    }
    Pop-Location
}
