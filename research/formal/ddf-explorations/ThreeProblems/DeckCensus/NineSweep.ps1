param(
    [ValidateRange(1,16)][int]$Workers = 2,
    [ValidateRange(2,12)][int]$RamGiB = 6,
    [ValidateRange(1000,16000000)][int]$Rows = 2000000,
    [Parameter(Mandatory)][ValidateRange(10,86400)][int]$Seconds,
    [ValidateRange(0,200000)][int]$MaxJobs = 0,
    [ValidateSet('middle','small')][string]$Order = 'middle',
    [ValidatePattern('^[a-zA-Z0-9_-]+$')][string]$Run = 'nine-m14',
    [UInt64]$OnlyJob = 0,
    [UInt64]$ProcessorMask = 0,
    [string]$InitialArchive = '',
    [ValidateSet(1,2)][int]$Rules = 2
)
$ErrorActionPreference = 'Stop'
$researchDir = (Resolve-Path -LiteralPath (Join-Path $PSScriptRoot '..\..\..\..')).Path

$root = $researchDir
$here = Join-Path $root 'formal\ddf-explorations\ThreeProblems\DeckCensus'
if ($PSScriptRoot -ine $here) {throw 'Run this script from its directory in the research library.'}
$build = Join-Path $here '.build'
$dest = Join-Path $build $Run
$settings = @{
    GOENV='off'; GOPROXY='off'; GOTOOLCHAIN='local'; GOWORK='off'; GOMAXPROCS='2'
    GOCACHE=(Join-Path $build 'go-cache'); GOPATH=(Join-Path $build 'go-path')
    GOTMPDIR=$build; TEMP=$build; TMP=$build
}
$old=@{}
Push-Location -LiteralPath $here
try {
    [void][IO.Directory]::CreateDirectory($dest)
    foreach ($key in $settings.Keys) {
        $old[$key]=[Environment]::GetEnvironmentVariable($key,'Process')
        [Environment]::SetEnvironmentVariable($key,$settings[$key],'Process')
    }
    $exe = Join-Path $dest 'sweep.exe'
    & go test -c -p 2 -o $exe census.go audit.go Partition_test.go NinePilot_test.go NineSweep_test.go
    if ($LASTEXITCODE) {throw 'Sweep build failed'}
    $checkpoint = Join-Path $dest 'fourteen-nine-1.jsonl'
    if ($InitialArchive -and !(Test-Path -LiteralPath $checkpoint)) {
        $initial = (Resolve-Path -LiteralPath $InitialArchive).ProviderPath
        $temporary = Join-Path $dest ([Guid]::NewGuid().ToString('N') + '.tmp')
        try {
            $inputStream = [IO.File]::OpenRead($initial)
            try {
                $reader = [IO.Compression.GZipStream]::new($inputStream, [IO.Compression.CompressionMode]::Decompress)
                try {
                    $writer = [IO.File]::Open($temporary,[IO.FileMode]::CreateNew)
                    try {$reader.CopyTo($writer)} finally {$writer.Dispose()}
                } finally {$reader.Dispose()}
            } finally {$inputStream.Dispose()}
            [IO.File]::Move($temporary, $checkpoint)
        } finally {
            if (Test-Path -LiteralPath $temporary) {Remove-Item -LiteralPath $temporary}
        }
    }
    $log = Join-Path $dest 'runs.log'
    & $exe '-test.run=^TestNineSweep$' '-test.v' '-test.timeout=0' "-sweepFile=$checkpoint" "-nineWorkers=$Workers" "-nineRows=$Rows" "-sweepGiB=$RamGiB" "-sweepSeconds=$Seconds" "-sweepJobs=$MaxJobs" "-sweepOrder=$Order" "-sweepOnly=$OnlyJob" "-sweepAffinity=$ProcessorMask" "-sweepRules=$Rules" | Tee-Object -FilePath $log -Append
    if ($LASTEXITCODE -eq 75) {Write-Output 'Hard time cap reached. Completed jobs are durable.'}
    elseif ($LASTEXITCODE) {throw "Sweep failed with status $LASTEXITCODE"}
} finally {
    foreach ($key in $old.Keys) {[Environment]::SetEnvironmentVariable($key,$old[$key],'Process')}
    Pop-Location
}
