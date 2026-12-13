# Limit the number of build workers without assuming a particular processor layout.
$ErrorActionPreference = "Stop"
if ($args.Count -lt 3 -or $args[0] -notin "build","exe","env" -or
    $args[1] -ne "-j" -or $args[2] -notin "1","2","4") {
    throw "Use lake-capped.ps1 (build|exe|env) -j (1|2|4) [targets or arguments]"
}
$jobs = [int]$args[2]
$env:LAKE_JOBS = "$jobs"
$env:LEAN_NUM_THREADS = "$jobs"
$env:RAYON_NUM_THREADS = "$jobs"
$env:OMP_NUM_THREADS = "1"
$env:OPENBLAS_NUM_THREADS = "1"
$command = $args[0]
$targets = @($args | Select-Object -Skip 3)
if ($command -eq "build" -and (lake --help | Out-String) -cmatch '(?m)\s-j[ ,]') {
    lake build -j $jobs @targets
} else {
    & lake $command @targets
}
exit $LASTEXITCODE
