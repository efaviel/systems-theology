import TextLogic.Overlay

namespace TextLogic.Overlay.Tests

-- H, R, M, E, T. The last switch is deliberately irrelevant.
private def demo : Problem := ⟨5, [[0,1,3],[2,3]], []⟩
private def supports := findAllMinimalSupports demo.model () demo.universe
private def hits := findMinimalHittingSets demo.universe supports

section
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
example : demo.model.worlds.length = 32 := by decide
theorem all_supports : supports = [[2,3],[0,1,3]] := by decide
theorem all_removals : hits = [[3],[1,2],[0,2]] := by decide
theorem duality_32 : (demo.model.worlds.all fun g =>
  let holds := g.contains 3 && (g.contains 2 || (g.contains 0 && g.contains 1))
  let offBits := demo.universe.filter fun t => !g.contains t
  checkEntails demo.model g () == holds && checkHits supports offBits == !holds) = true := by decide
end
#guard checkNecessary demo.model () demo.universe 3
#guard !checkNecessary demo.model () demo.universe 0
#guard checkRequires demo.model [0,3] () 1

set_option maxHeartbeats 4000000 in
example : MinimalSupport demo.model.sem [2,3] () :=
  (checkMinimalSupport_iff ..).mp (by decide)

private def clash : Problem := ⟨2, [[0]], [(0,1)]⟩
example : classifyClaim clash.model [0,1] () = .conflict := by decide
example : ¬ Entails clash.model.sem [0,1] () := by
  rw [← checkEntails_iff]
  decide
example : classifyClaim clash.model [1] () = .refuted := by decide
example : classifyClaim clash.model [] () false = .unknown := by decide
example : Counterexample clash.model.sem [] () :=
  (findCounterexample_iff ..).mp (by decide)
example (r : RawGrammar String) (p : Profile) (f : Profile → String → String) :
    (applyProfile r p f).raw.output = r.output := by rw [raw_preserved]

-- A textual contrast supported by the supplied Romans observations has
-- no switches. Exercise all states of a witness and an allusion switch.
private def paul : Problem := ⟨2,[[]],[]⟩
theorem independent_contrast : paul.model.worlds.all (fun g =>
    decide (classifyClaim paul.model g () = .rawEntailed)) = true := by decide
example : solve ⟨8, [[]], []⟩ [[]] = none := by decide
example : classifyClaim paul.model [2] () = .conflict := by decide
example : classifyDependency demo.model () demo.universe 3 = some .globallyNecessary := by decide

example : profileInvariant paul [[],[1],[2]] = true := by decide
example : profileInvariant clash [[0,1]] = false := by decide
example : profileInvariant clash [[0],[1]] = false := by decide
example : prune [[0,1,2,3,4,5,6,7,8],[2]] = [[2]] := by decide

end TextLogic.Overlay.Tests
