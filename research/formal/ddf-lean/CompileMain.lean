import DDF.Kernel.Compiler

/-!
# Kernel Compiler CLI Entry Point (`lake exe ddf_compile`)

This small executable is the front door that turns verified Lean 4 source
registries, philology dossiers, profile definitions, and theorem proofs into
human-readable and machine-readable artifacts under `kernel/`:

- **Inputs read from the compiled Lean environment:**
  - `DDF.Sources`: Deep Tier-1 primary sources (Scripture, Empirical,
    Historical, Premises), separate archive references, and interpretive readings.
  - `DDF.Kernel.Philology*` / `allPhilologyDossiers`: all registered Stage 1
    original-language philology dossiers.
  - `DDF.Kernel.RegistryVerification`: 594 registered theorem conclusions.
  - `DDF.Kernel.LogicEngine`: 7 reading-compiled worldview profiles and 22
    single-parameter sensitivity perturbations.
  - Rahlfs LXX / Qumran morphology audit, Christian traditions matrix,
    ten-engine bidirectional bridge, and One-Reality cross-layer constraint
    outputs.
- **Outputs emitted into `kernel/` (when not using `--check`):**
  - `README.md`: Plain-English guide to every output file and how to read them.
  - `conclusions.md`: Full human-readable report of profiles, Hinges, and 594 theorems.
  - `sources.md`: Primary source atlas and separate bibliography archive.
  - `philology.md`: Original-language Hebrew/Aramaic/Greek dossier catalog.
  - `meaning-extraction.md`: Corpus morphology, SAT synthesis, and bridge audit.
  - `conclusions.json`: Complete Explorer dataset, including the checked textlogic_bridge provenance graph.
-/

/-- CLI entry point for `lake exe ddf_compile`.

Usage:
- `lake exe ddf_compile` : Audits all theorems and writes all output files into `../../kernel`.
- `lake exe ddf_compile --out <dir>` : Audits all theorems and writes outputs into `<dir>`.
- `lake exe ddf_compile --check` : Audits and renders everything in memory without modifying files on disk.
-/
def main (args : List String) : IO UInt32 := do
  match args with
  | ["--check"] =>
    DDF.Kernel.Compiler.compileKernel (System.FilePath.mk "../../kernel") (checkOnly := true)
  | ["--out", dir] =>
    DDF.Kernel.Compiler.compileKernel (System.FilePath.mk dir) (checkOnly := false)
  | [] =>
    DDF.Kernel.Compiler.compileKernel (System.FilePath.mk "../../kernel") (checkOnly := false)
  | _ =>
    IO.eprintln "Usage: lake exe ddf_compile [--check | --out <dir>]"
    return 2
