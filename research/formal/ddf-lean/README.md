# DDF Lean library

[Research library](../../docs/research/README.md) · [Architecture](ARCHITECTURE.md) · [TextLogic](TEXTLOGIC.md) · [Compiled results](../../kernel/README.md) · [Search declarations](../../tools/research/README.md#search-the-complete-compiled-declaration-graph)

This is the production proof project for the Divine Design Framework in systems theology. Start with a [subject guide](../../docs/research/library/README.md), open a result and inspect the whole theorem type. A `K.*` ID identifies a registered conclusion. Many reusable theorems are internal to the library and have no registered ID. The [working papers](../../papers/README.md) and [studies](../../docs/research/findings.md) explain their arguments.

## Verify the library

Install [Git](https://git-scm.com/downloads) and [Lean through Elan](https://lean-lang.org/install/). Keep the whole repository together. Lake reads the [pinned version](lean-toolchain), the [dependency list](lake-manifest.json) and the nearby [TextLogic package](../../docs/research/text-to-logic/lean/). Start in the repository root in PowerShell.

```powershell
Set-Location -LiteralPath research/formal/ddf-lean
lake exe cache get
```

The first run downloads the compiler and dependencies. The cache supplies precompiled Mathlib files. Allow time and disk space for the remaining compilation. For a smaller first check, jump to [Reuse a theorem](#reuse-a-theorem) in this directory.

The commands below check the library and its [reports](../../kernel/) without changing the reports. The full [TextLogic replay](TEXTLOGIC.md) also requires the [local research corpus](../../docs/research/text-to-logic/README.md#running-it). If you only have the reading ZIP, omit `'textlogic'` from the loop. The other checks can use the embedded examples.

```powershell
lake --no-cache build DDF.Audit ddf_audit ddf_stress ddf_textlogic ddf_compile
if ($LASTEXITCODE -ne 0) { throw 'Lean build failed' }
foreach ($target in 'audit','stress','textlogic') {
    lake --no-cache env ".lake/build/bin/ddf_$target.exe"
    if ($LASTEXITCODE -ne 0) { throw "$target failed" }
}
lake --no-cache env .lake/build/bin/ddf_compile.exe --check
if ($LASTEXITCODE -ne 0) { throw 'Export comparison failed' }
```

| Check | What a pass establishes |
| :-- | :-- |
| [DDF.Audit](DDF/Audit.lean) | The imported module inventory matches the declared layers. Project hygiene and the recursive axiom closure pass at elaboration. |
| [ddf_audit](Main.lean) | A separate process reads the compiled modules, includes the audit itself and repeats the inventory, axiom and registry checks. |
| [ddf_stress](StressMain.lean) | Fixed checks and seeded properties pass. Deliberately false mutations are expected to be detected. |
| [ddf_textlogic](TEXTLOGIC.md) | Corpus windows, grounded blocks, dossiers and the selected negative controls replay against the registered inputs. |
| [ddf_compile](CompileMain.lean) | With `--check`, rendered artifacts match the files in the kernel directory. Omit the flag only to regenerate those files deliberately. |

The audit permits the standard Lean foundations `propext`, `Quot.sound` and `Classical.choice`. Its inventory counts entries in each module, including generated declarations. For a count by distinct Lean name use the [declaration index](../../tools/research/README.md#search-the-complete-compiled-declaration-graph). A mathematical proof checks an implication from its stated hypotheses. Its use in an argument still calls for a defensible reading, measurement or model.

## Reuse a theorem

Build just the relevant module and inspect its signature and axiom closure. In the same directory run

```powershell
lake --no-cache build DDF.UnifiedReality.QuantumAndRelativity.SignedRecordCells
@'
import DDF.UnifiedReality.QuantumAndRelativity.SignedRecordCells
open DDF.UnifiedReality.QuantumAndRelativity.SignedRecordCells
#check extract_cells
#check signed_iff
#print axioms signed_iff
'@ | lake --no-cache env lean --stdin
```

The example imports the common-device theorem with its mathematical prerequisites. [The panel study](../../docs/research/physics/joint-records.md) supplies exact input data and a counterexample. For a textual application, import [JointScopeSensitivity](DDF/Kernel/JointScopeSensitivity.lean) and check `DDF.Kernel.JointScopeSensitivity.original_cube` and `expanded_cube`. Review [VerdictVisibility](DDF/Kernel/TextLogic/VerdictVisibility.lean) before summarizing the assumptions behind a claim.

## Extend the project

1. Put an experiment in the [exploration suite](../ddf-explorations/README.md). The independent nine-card reduction has the opt-in target `lake --no-cache build CompactN9`. Its results have a separate review status.
2. For production, choose a [library by dependency](ARCHITECTURE.md), add the narrowest imports and state a reusable theorem. Include a boundary case or counterexample. Import it through the appropriate umbrella. Update the exact module names and layer counts in [the audit](DDF/Audit.lean).
3. A new public conclusion also needs a registry entry, verified declaration, bindings, boundary note and a regenerated export. A study can be cited and reused without adding a conclusion. Run all gates, add its research route and [refresh the index](../../tools/research/README.md).
