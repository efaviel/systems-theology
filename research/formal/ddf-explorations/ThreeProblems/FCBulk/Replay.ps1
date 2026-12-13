# Recheck a frozen family class in the research library.
param(
    [Parameter(Mandatory)][ValidateSet('Seven','EightFive','EightTwelve')]
    [string]$Class,
    [switch]$Regenerate
)
$ErrorActionPreference='Stop'
$researchDir = (Resolve-Path -LiteralPath (Join-Path $PSScriptRoot '..\..\..\..')).Path

$root=$researchDir
$base=Join-Path $root 'formal\ddf-explorations\ThreeProblems'
$owner=Join-Path $base 'FCBulk'
if ($PSScriptRoot -ine $owner) { throw 'Run the canonical FCBulk proof script.' }
Push-Location -LiteralPath $owner
try {
    if ($Regenerate) {
        if ($Class -eq 'Seven') {
            python -B Collect.py --first 2 --last 344
            if ($LASTEXITCODE) { throw 'Seven-point tree search failed.' }
            python -B FiveBlocks.py
            if ($LASTEXITCODE) { throw 'Five-block export failed.' }
            python -B SevenCatalogue.py
        } elseif ($Class -eq 'EightFive') {
            $ids=833,1024,1165,1182,1184,1185,1189,1196,1197,1247
            foreach ($id in $ids) {
                python -B Collect.py --first $id --last $id
                if ($LASTEXITCODE) { throw "Tree search failed for row $id." }
            }
            python -B EightFive.py
        } else {
            python -B Collect.py --first 1283 --last 1283
            if ($LASTEXITCODE) { throw 'Eight-point tree search failed.' }
            python -B Bundle.py --name EightLargest --row 1283
        }
        if ($LASTEXITCODE) { throw 'Certificate export failed.' }
    }
    switch ($Class) {
        'Seven' {
            $modules=@('Subject0002','Subject0060','Subject0207','Subject0273','SevenFiveRest','SevenFive')
            $modules+=@(Get-ChildItem -File -Filter 'SevenRows*.lean' | Sort-Object Name | ForEach-Object BaseName)
            $modules+=@('SevenCard10','SevenCard7','SevenCard6','SevenAll')
        }
        'EightFive' {
            $modules=@(Get-ChildItem -File -Filter 'EightSmall*.lean' | Sort-Object Name | ForEach-Object BaseName)
            $modules+=@('EightFive')
        }
        'EightTwelve' { $modules=@('EightLargest','EightTwelve') }
    }
    foreach ($module in $modules) {
        & (Join-Path $base 'Check.ps1') "FCBulk\$module.lean" -Strict -Emit
    }
} finally {
    Pop-Location
}
