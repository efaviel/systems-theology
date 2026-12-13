import DDF.Kernel.TextLogic.Corpus

/-! Fast source-only gate. The full proof and registry audit lives in ddf_audit. -/
open DDF.Kernel.TextLogicBridge

def main (args : List String) : IO UInt32 := do
  let corpus := args.headD "../../docs/research/text-to-logic/corpus"
  unless ← System.FilePath.isDir corpus do
    IO.eprintln ("No TLR corpus at " ++ corpus)
    return 1
  unless ← replay corpus do return 1
  let r ← IO.ofExcept Corpus.registry
  IO.ofExcept (Corpus.validate r (fun _ => true))
  unless ← Corpus.replayAll corpus do return 1
  IO.println s!"Verified {r.dossiers.length} Stage 1 dossier overlays"
  let s ← IO.ofExcept study
  let failures := (stressCases s).filter (!·.2)
  unless failures.isEmpty do
    IO.eprintln (reprStr failures)
    return 1
  IO.println "TextLogic raw source comparison and mutation checks passed"
  return 0
