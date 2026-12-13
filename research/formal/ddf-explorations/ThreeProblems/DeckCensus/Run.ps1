param(
    [ValidateSet('Census', 'Audit', 'Both', 'Trials', 'NinePilot')][string]$Mode = 'Census',
    [ValidateRange(6,12)][int]$MinSize = 6,
    [ValidateRange(6,12)][int]$MaxSize = 12,
    [ValidateRange(1,8)][int]$Workers = 4,
    [switch]$ShowDual
)

$ErrorActionPreference = 'Stop'
$researchDir = (Resolve-Path -LiteralPath (Join-Path $PSScriptRoot '..\..\..\..')).Path

$root = $researchDir
$here = Join-Path $root 'formal\ddf-explorations\ThreeProblems\DeckCensus'
if ($PSScriptRoot -ine $here) {throw 'Run this script from its directory in the research library.'}
if ($MinSize -gt $MaxSize) { throw 'MinSize exceeds MaxSize' }
$dir = Join-Path $here '.build'
$settings = @{
    GOMAXPROCS = "$Workers"
    GOMEMLIMIT = '50GiB'
    GOENV = 'off'
    GOPROXY = 'off'
    GOTOOLCHAIN = 'local'
    GOWORK = 'off'
    GOCACHE = Join-Path $dir 'go-cache'
    GOPATH = Join-Path $dir 'go-path'
    GOTMPDIR = $dir
    TEMP = $dir
    TMP = $dir
}
$old = @{}
Push-Location -LiteralPath $here
try {
    [void][IO.Directory]::CreateDirectory($dir)
    foreach ($key in $settings.Keys) {
        $old[$key] = [Environment]::GetEnvironmentVariable($key, 'Process')
        [Environment]::SetEnvironmentVariable($key, $settings[$key], 'Process')
    }
    $exe = Join-Path $dir 'check-decks.exe'
    & go version
    if ($Mode -eq 'NinePilot') {
        $env:GOMAXPROCS = '2'
        $env:GOMEMLIMIT = '3GiB'
        $pilot = Join-Path $dir 'ninepilot.exe'
        & go test -c -p 2 -o $pilot census.go audit.go Partition_test.go NinePilot_test.go
        if ($LASTEXITCODE) {throw 'Nine-deck pilot build failed'}
        & $pilot '-test.run=^TestNineControls$' '-test.v' '-nineThreads=2' |
            Tee-Object -FilePath (Join-Path $dir 'nine-controls.log')
        if ($LASTEXITCODE) {throw 'Nine-deck controls failed'}
        & $pilot '-test.run=^TestNineExtensions$' '-test.v' '-nineThreads=2' |
            Tee-Object -FilePath (Join-Path $dir 'nine-extensions.log')
        if ($LASTEXITCODE) {throw 'Witness extension comparison failed'}
        foreach ($m in @(13,14)) {
            & $pilot '-test.run=^TestNinePilot$' '-test.v' '-test.timeout=5m' '-nineThreads=2' '-nineRows=5000000' "-nineSize=$m" '-nineJobs=NinePilotJobs.txt' |
                Tee-Object -FilePath (Join-Path $dir "nine-$m.log")
            if ($LASTEXITCODE) {throw "Nine-deck pilot failed at $m"}
        }
        & $pilot '-test.run=^TestNinePilot$' '-test.v' '-test.timeout=5m' '-nineThreads=4' '-nineWorkers=4' '-nineRows=5000000' '-nineSize=14' '-nineJobs=NinePilotJobs.txt' |
            Tee-Object -FilePath (Join-Path $dir 'nine-parallel.log')
        if ($LASTEXITCODE) {throw 'Four-worker pilot comparison failed'}
        & $pilot '-test.run=^TestNinePilot$' '-test.v' '-test.timeout=5m' '-nineThreads=2' '-nineWorkers=2' '-nineRows=5000000' '-nineSize=14' '-nineJobs=NinePilotJobs.txt' '-nineStructural=true' |
            Tee-Object -FilePath (Join-Path $dir 'nine-structural.log')
        if ($LASTEXITCODE) {throw 'Fixed structural allocation failed'}
        & python -B NinePilotCheck.py
        if ($LASTEXITCODE) {throw 'Pilot audit failed'}
        return
    }
    if ($Mode -eq 'Trials') {
        $env:GOMEMLIMIT = '512MiB'
        $env:GOMAXPROCS = '2'
        foreach ($file in @('AstraBChecks.py', 'AstraBThree.py')) {
            & python -B $file
            if ($LASTEXITCODE -ne 0) { throw "Failed check in $file" }
        }
        & go test -p 2 -count=1 -timeout=5m -v census.go audit.go AstraBColors_test.go
        if ($LASTEXITCODE -ne 0) { throw 'Degree profile census failed' }
        return
    }
    & go build -p $Workers -o $exe census.go audit.go
    if ($LASTEXITCODE -ne 0) { throw 'Go build failed' }
    $common = @('-workers', $Workers, '-min', $MinSize, '-max', $MaxSize)
    if ($ShowDual) { $common += '-show-dual' }
    if ($Mode -ne 'Audit') {
        & $exe @common
        if ($LASTEXITCODE -ne 0) { throw 'Census failed' }
    }
    if ($Mode -ne 'Census') {
        & $exe @common -audit
        if ($LASTEXITCODE -ne 0) { throw 'Direct audit failed' }
    }
} finally {
    foreach ($key in $old.Keys) {
        [Environment]::SetEnvironmentVariable($key, $old[$key], 'Process')
    }
    Pop-Location
}
