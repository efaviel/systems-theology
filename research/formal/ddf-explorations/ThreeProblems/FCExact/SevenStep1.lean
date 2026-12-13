import FCExact.SevenData

/-! One-block extensions checked by the Lean kernel. -/

namespace ThreeProblems.FCExact.Seven
open ThreeProblems.FCExact.Catalogue ThreeProblems.FCDual
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
set_option maxRecDepth 131072
set_option maxHeartbeats 0


private def cases1 : List (List Nat) := [[70920050688,71675025408,71714347008,71716313088,71716405248,81741355008,81780676608,81782642688,81782734848,82283993088,82285959168,82286051328,82309552128,82309644288,82310627328,210590373888,210629695488,210631661568,210631753728,211133011968,211134978048,211135070208,211158571008,211158663168,211159646208,217172809728,217174775808,217174867968,217198368768,217198460928,217199443968,217450027008,217450119168,217451102208,217458966528]]

private theorem checked1 : checkLayer 7 keep1 #[] blocks keep0.toList cases1 = true := by
  decide +kernel

theorem covers1_any : Covers 7 1 keep1.toList :=
  next_layer (covers_zero 7) all_four (by simp) checked1

theorem covers1 (_red : ∀ row ∈ positive, ¬HasDeficientExtension (unpack 7 row)) :
    Covers 7 1 keep1.toList := covers1_any

end ThreeProblems.FCExact.Seven
