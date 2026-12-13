param(
    [ValidateSet('Selectors','Support','Ten','All')][string]$Mode='Selectors',
    [ValidateRange(0,62)][int]$Processor=0,
    [ValidateRange(0,91872)][int]$WeightStart=0,
    [ValidateRange(1,91873)][int]$WeightCount=91873,
    [switch]$LatticeAudit,
    [ValidateRange(2,10)][int]$SupportCap=6,
    [ValidateRange(0,2000000)][int]$TenFirst=0,
    [ValidateRange(0,2000000)][int]$TenCount=0
)
$ErrorActionPreference='Stop'
$researchDir = (Resolve-Path -LiteralPath (Join-Path $PSScriptRoot '..\..\..\..')).Path

$root=$researchDir
$here=Join-Path $root 'formal\ddf-explorations\ThreeProblems\DeckCensus'
if ($PSScriptRoot -ine $here) {throw 'Run this script from its directory in the research library.'}
if ($Processor -ge [Environment]::ProcessorCount) {throw 'Requested logical processor is unavailable'}
$build=Join-Path $here '.build'
$settings=@{
    GOENV='off'; GOPROXY='off'; GOTOOLCHAIN='local'; GOWORK='off'; GOMAXPROCS='1'
    GOCACHE=(Join-Path $build 'go-cache'); GOPATH=(Join-Path $build 'go-path')
    GOTMPDIR=$build; TEMP=$build; TMP=$build
}
if ($LatticeAudit) {$settings.PYTHONPATH=Join-Path (Split-Path $here) '.build\py'}
$old=@{}
Push-Location -LiteralPath $here
try {
    [void][IO.Directory]::CreateDirectory($build)
    foreach ($key in $settings.Keys) {
        $old[$key]=[Environment]::GetEnvironmentVariable($key,'Process')
        [Environment]::SetEnvironmentVariable($key,$settings[$key],'Process')
    }
    $options=@('--count','70','--case-file',(Join-Path $build 'selector-cases.jsonl'))
    if ($LatticeAudit) {$options+='--audit-lattice'}
    if ($Mode -in @('Selectors','All')) {
        & python -B ShortSelectors.py @options
        if ($LASTEXITCODE) {throw 'Short selector check failed'}
    }
    $exe=Join-Path $build 'quotient-checks.exe'
    & go test -c -p 1 -o $exe census.go audit.go Partition_test.go NinePilot_test.go TwinQuotients_test.go MonoNine_test.go MonoWeights_test.go FewSupport_test.go TenTargets_test.go SelectorCases_test.go
    if ($LASTEXITCODE) {throw 'Quotient executable build failed'}
    if ($Mode -in @('Selectors','All')) {
        & $exe '-test.run=^TestTwinQuotients$' '-test.v' '-test.timeout=15m' "-quotientCPU=$Processor" |
            Tee-Object -FilePath (Join-Path $build 'eight-class-weights.log')
        if ($LASTEXITCODE) {throw 'Quotient weights through eight failed'}
        & $exe '-test.run=^TestMonoNine$' '-test.v' '-test.timeout=15m' "-quotientCPU=$Processor" '-monoMax=15' '-monoCheckWeights' "-weightStart=$WeightStart" "-weightCount=$WeightCount" |
            Tee-Object -FilePath (Join-Path $build "nine-class-weights-$WeightStart-$WeightCount.log")
        if ($LASTEXITCODE) {throw 'Singleton nine-card support check failed'}
        & $exe '-test.run=^TestFixedSelectorCases$' '-test.v' '-test.timeout=10m' "-quotientCPU=$Processor" |
            Tee-Object -FilePath (Join-Path $build 'fixed-targets.log')
        if ($LASTEXITCODE) {throw 'Fixed support completion failed'}
    }
    if ($Mode -in @('Support','All')) {
        $caps=if ($Mode -eq 'All') {2..$SupportCap} else {@($SupportCap)}
        foreach ($cap in $caps) {
            $symbolic=if ($cap -ge 6) {'true'} else {'false'}
            & $exe '-test.run=^TestFewNine$' '-test.v' '-test.timeout=30m' "-quotientCPU=$Processor" "-fewCap=$cap" '-fewMax=15' '-fewWeights' "-supportSymbolic=$symbolic" |
                Tee-Object -FilePath (Join-Path $build "support-exact-$cap.log")
            if ($LASTEXITCODE) {throw "Support size $cap check failed"}
        }
    }
    if ($Mode -in @('Ten','All')) {
        & $exe '-test.run=^TestTenCountControl$' '-test.v' '-test.timeout=10m' "-quotientCPU=$Processor"
        if ($LASTEXITCODE) {throw 'Quotient enumeration calibration failed'}
        & $exe '-test.run=^TestTenTargets$' '-test.v' '-test.timeout=30m' "-quotientCPU=$Processor" '-tenExtend' '-tenWeights' "-tenFirst=$TenFirst" "-tenCount=$TenCount" |
            Tee-Object -FilePath (Join-Path $build "ten-weights-$TenFirst-$TenCount.log")
        if ($LASTEXITCODE) {throw 'Ten-core target check failed'}
    }
} finally {
    foreach ($key in $old.Keys) {[Environment]::SetEnvironmentVariable($key,$old[$key],'Process')}
    Pop-Location
}
