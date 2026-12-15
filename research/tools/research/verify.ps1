# Verify research data from native PowerShell. The optional full pass rebuilds
# the pinned Lean targets and the local expression index before comparing them.
param([switch]$Full)
$ErrorActionPreference = 'Stop'
$root = (Resolve-Path -LiteralPath (Join-Path $PSScriptRoot '..\..')).Path
$oldTemp = $env:TEMP
$oldTmp = $env:TMP
$oldThreads = $env:LEAN_NUM_THREADS

function Invoke-ResearchGate([string]$Program, [string[]]$Arguments) {
    Write-Output "Checking $Program $($Arguments -join ' ')"
    & $Program @Arguments
    if ($LASTEXITCODE -ne 0) {
        throw "Failed with exit $LASTEXITCODE on $Program $($Arguments -join ' ')"
    }
}

Push-Location -LiteralPath $root
try {

    $env:TEMP = [IO.Directory]::CreateDirectory((Join-Path $root 'build\research')).FullName
    $env:TMP = $env:TEMP
    Invoke-ResearchGate python @('-B','tools/research/check_lean_sources.py')
    Invoke-ResearchGate python @('-B','papers/quantum-panel-reconstruction/check_threshold.py')
    Invoke-ResearchGate python @('-B','papers/quantum-panel-reconstruction/check_inversion.py')
    Invoke-ResearchGate python @('-B','papers/quantum-panel-reconstruction/check_photonic.py')
    Invoke-ResearchGate python @('-B','papers/quantum-panel-reconstruction/check_minimum.py')
    Invoke-ResearchGate python @('-B','papers/quantum-panel-reconstruction/check_sensitivity.py')
    Invoke-ResearchGate python @('-B','papers/quantum-panel-reconstruction/ibm_analysis.py')
    Invoke-ResearchGate python @('-B','papers/quantum-panel-reconstruction/ibm_groups.py')
    Invoke-ResearchGate python @('-B','papers/lossless-repeated-reports/sensor.py')
    Invoke-ResearchGate python @('-B','papers/lossless-repeated-reports/complexity.py')
    Invoke-ResearchGate python @('-B','papers/computational-biblical-philology-sheaves/jeremiah.py')
    if ($Full) {
        $env:LEAN_NUM_THREADS = '4'
        Push-Location -LiteralPath 'formal\ddf-lean'
        try {
            Invoke-ResearchGate lake @('--no-cache','build','DDF.Audit','ddf_audit','ddf_stress','ddf_textlogic','ddf_compile')
            foreach ($target in 'audit','stress','textlogic') {
                Invoke-ResearchGate lake @('--no-cache','env',".lake/build/bin/ddf_$target.exe")
            }
            Invoke-ResearchGate lake @('--no-cache','env','.lake/build/bin/ddf_compile.exe','--check')
            foreach ($experiment in 'CoveringProfiles','ReadingCompletion','AseityIndependence','AseityTransport','FourReaderParity','RecordPersistence') {
                Invoke-ResearchGate lake @('--no-cache','env','lean','-DwarningAsError=true',"../../tools/research/$experiment.lean")
            }
            # The combined proof imports all three studies from the same build.
            $modules = [IO.Directory]::CreateDirectory((Join-Path $env:TEMP 'divine-knowledge')).FullName
            $oldLeanPath = $env:LEAN_PATH
            try {
                $env:LEAN_PATH = "$modules;$oldLeanPath"
                foreach ($name in 'AseityInformation','ParticularUnderstanding','MeaningAndFreedom','DivineKnowledge') {
                    Invoke-ResearchGate lake @('--no-cache','env','lean','-DwarningAsError=true',
                        '-R','../../tools/research','-o',"$modules/$name.olean","../../tools/research/$name.lean")
                }
            } finally {
                $env:LEAN_PATH = $oldLeanPath
            }
        } finally {
            Pop-Location
        }
        Invoke-ResearchGate python @('-B','tools/research/proofs.py','build')
        Invoke-ResearchGate python @('-B','tools/research/records.py','--lean-check','--triple',
            '1/8','1/8','1/8','1/10','1/10','1/10','7/20','7/20','7/20')
        Invoke-ResearchGate python @('-B','tools/research/records.py','--lean-check','--triple',
            '7/16','5/16','5/16','1/2','1/4','1/4','1/4','3/4','1/2')
    }
    $readingMode = if ($Full) {'--replay'} else {'--check'}
    Invoke-ResearchGate python @('-B','tools/research/compilation.py',$readingMode)
    Invoke-ResearchGate python @('-B','tools/research/library.py','check')
    if (Test-Path -LiteralPath 'build/research/proofs.sqlite') {
        Invoke-ResearchGate python @('-B','tools/research/reuse.py','--check')
    } else {
        Write-Output 'The optional declaration database is absent. Run with -Full for compiled reference checks.'
    }
    Invoke-ResearchGate python @('-B','-m','unittest','discover','-s','tools/research')
    Invoke-ResearchGate python @('-B','-m','unittest','tools.research_applied.test_transfer')
    Invoke-ResearchGate python @('-B','-m','unittest','discover','-s','docs/research/text-to-logic/tools','-p','test_*.py')
    $json = & python -B docs/research/text-to-logic/tools/trace.py audit
    if ($LASTEXITCODE -ne 0) {throw 'TextLogic audit failed'}
    $report = ($json -join [Environment]::NewLine) | ConvertFrom-Json
    Write-Output "TextLogic verified $($report.replay.claims) claims and $($report.replay.comparisons) comparisons."
    Invoke-ResearchGate python @('-B','formal/ddf-explorations/ThreeProblems/catalog.py','--check')
    Invoke-ResearchGate python @('-B','tools/research/mystery_audit.py')
    if (Test-Path -LiteralPath 'docs/research/text-to-logic/corpus/manifest.json') {
        Invoke-ResearchGate python @('-B','tools/research/history_text.py','--check')
    }
    Invoke-ResearchGate node @('--check','explorer/aseity.js')
    Invoke-ResearchGate node @('--check','explorer/metaphysics.js')
    Invoke-ResearchGate node @('--check','explorer/test-aseity.mjs')
    Invoke-ResearchGate node @('--check','explorer/history.js')
    Invoke-ResearchGate node @('--check','explorer/test-history.mjs')
    Invoke-ResearchGate node @('--check','explorer/library.js')
    Invoke-ResearchGate node @('--check','explorer/test-library.mjs')
    Invoke-ResearchGate node @('--check','explorer/panels.js')
    Invoke-ResearchGate node @('--check','explorer/test-panels.mjs')
    Write-Output 'Research checks passed.'
} finally {
    $env:TEMP = $oldTemp
    $env:TMP = $oldTmp
    $env:LEAN_NUM_THREADS = $oldThreads
    Pop-Location
}
