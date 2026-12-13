param(
    [ValidateSet('Prepare','Census','Population')][string]$Mode='Census',
    [ValidateRange(1,4)][int]$Workers=4,
    [UInt64]$ProcessorMask=0,
    [ValidateRange(10,86400)][int]$Seconds=3600,
    [ValidateRange(0,27735)][int]$MaxJobs=0,
    [ValidateRange(-1,27734)][int]$OnlyShard=-1,
    [ValidateRange(-1,27734)][int]$VerifyShard=-1,
    [ValidatePattern('^[a-zA-Z0-9._-]+\.jsonl$')][string]$Checkpoint='census-v1.jsonl',
    [switch]$Baseline
)
$ErrorActionPreference='Stop'
$researchDir = (Resolve-Path -LiteralPath (Join-Path $PSScriptRoot '..\..\..\..')).Path

$root=$researchDir
$here=Join-Path $root 'formal\ddf-explorations\ThreeProblems\DeckCensus'
if ($PSScriptRoot -ine $here) {throw 'Run this script from its directory in the research library.'}
$build=Join-Path $here '.build'
$settings=@{
    GOENV='off'; GOPROXY='off'; GOTOOLCHAIN='local'; GOWORK='off'; GOMAXPROCS='1'
    GOCACHE=(Join-Path $build 'go-cache'); GOPATH=(Join-Path $build 'go-path')
    GOTMPDIR=$build; TEMP=$build; TMP=$build
}
$old=@{}
Push-Location -LiteralPath $here
try {
    [void][IO.Directory]::CreateDirectory($build)
    foreach ($key in $settings.Keys) {
        $old[$key]=[Environment]::GetEnvironmentVariable($key,'Process')
        [Environment]::SetEnvironmentVariable($key,$settings[$key],'Process')
    }
    $files=@('census.go','audit.go','Partition_test.go','NinePilot_test.go',
        'TwinQuotients_test.go','MonoNine_test.go','MonoWeights_test.go','FewSupport_test.go',
        'TenTargets_test.go','SelectorCases_test.go','ElevenPilot_test.go','ElevenManifest_test.go',
        'ElevenCensus_test.go','ElevenIndex_test.go','ElevenCritical_test.go','ElevenPopulation_test.go')
    $hash=[Security.Cryptography.SHA256]::Create()
    try {
        $joined=($files|ForEach-Object {(Get-FileHash -LiteralPath $_ -Algorithm SHA256).Hash}) -join ''
        $sum=[BitConverter]::ToString($hash.ComputeHash([Text.Encoding]::ASCII.GetBytes($joined))).Replace('-','').Substring(0,16)
    } finally {$hash.Dispose()}
    $exe=Join-Path $build "eleven-kernel-$sum.exe"
    if (!(Test-Path -LiteralPath $exe)) {
        $tmp=Join-Path $build ("eleven-"+[Guid]::NewGuid().ToString('N')+'.exe')
        try {
            & go test -c -p 1 -o $tmp @files
            if ($LASTEXITCODE) {throw 'Eleven-core kernel build failed'}
            if (!(Test-Path -LiteralPath $exe)) {[IO.File]::Move($tmp,$exe)}
        } finally {if (Test-Path -LiteralPath $tmp) {Remove-Item -LiteralPath $tmp}}
    }
    $cpu=0
    if ($ProcessorMask) {while (($ProcessorMask -band ([uint64]1 -shl $cpu)) -eq 0) {$cpu++}}
    if ($Mode -eq 'Prepare') {
        & $exe '-test.v' '-test.run=^TestElevenManifest$' '-test.timeout=15m' "-quotientCPU=$cpu"
        if ($LASTEXITCODE) {throw 'Canonical manifest preparation failed'}
        & $exe '-test.v' '-test.run=^TestElevenIndex$' '-test.timeout=20m' "-elevenWorkers=$Workers" "-elevenAffinity=$ProcessorMask"
        if ($LASTEXITCODE) {throw 'Deletion index preparation failed'}
        & $exe '-test.v' '-test.run=^TestSoleElevenParents$' '-test.timeout=30m' "-quotientCPU=$cpu"
        if ($LASTEXITCODE) {throw 'Sole eligible parent census failed'}
    } elseif ($Mode -eq 'Population') {
        & $exe '-test.v' '-test.run=^TestElevenPopulation$' '-test.timeout=30m' "-elevenWorkers=$Workers" "-elevenAffinity=$ProcessorMask"
        if ($LASTEXITCODE) {throw 'Independent population check failed'}
    } else {
        $method=@()
        if (!$Baseline) {$method=@('-indexedEleven','-soleEleven')}
        $timeout=[string]($Seconds+600)+'s'
        & $exe '-test.v' '-test.run=^TestElevenCensus$' "-test.timeout=$timeout" "-elevenWorkers=$Workers" "-elevenAffinity=$ProcessorMask" "-elevenJobs=$MaxJobs" "-elevenOnly=$OnlyShard" "-elevenVerify=$VerifyShard" "-elevenSeconds=$Seconds" "-elevenCheckpoint=$Checkpoint" @method |
            Tee-Object -FilePath (Join-Path $build 'eleven-census-runs.log') -Append
        if ($LASTEXITCODE) {throw 'Eleven-core census failed'}
    }
} finally {
    foreach ($key in $old.Keys) {[Environment]::SetEnvironmentVariable($key,$old[$key],'Process')}
    Pop-Location
}
