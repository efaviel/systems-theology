import FastChiral.TwoEndsReadout
import FastChiral.TwoEndsIsomorphism

namespace FastChiral.TwoEnds

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

/-- Five-deck mirror symmetry forces an actual reversal for any transitive
order with two extremal vertices on each side of one middle antichain.
The nine middle populations and four direct extremal comparisons are
arbitrary, subject only to transitivity. -/
theorem selfDual {n : Nat} {r : Fin n → Fin n → Prop} [DecidableRel r]
    (T : Table) (B : Boundary) (e : r ≃r raw T B)
    (ht : ∀ {a b c},r a b → r b c → r a c)
    (deck : SameDeck r (Function.swap r) 5) (room : 5≤n) :
    Nonempty (r ≃r Function.swap r) := by
  let er : Function.swap r ≃r Function.swap (raw T B) :=
    ⟨e.toEquiv,fun {_ _} => e.map_rel_iff⟩
  let target := er.trans (transpose T B)
  have laws : Lawful T B := lawful_of_trans (fun a b =>
    e.symm.map_rel_iff.mp (ht (e.symm.map_rel_iff.mpr a) (e.symm.map_rel_iff.mpr b)))
  have obs : Observes 5 (raw T B) (raw (Function.swap T) (Function.swap B)) :=
    observesPresented (V:=Vertex T) (W:=Vertex (Function.swap T)) deck room e target
  obtain ⟨g⟩ := reversalOfData laws (readout obs)
  exact ⟨e.trans (g.trans er.symm)⟩

#print axioms selfDual

end FastChiral.TwoEnds
