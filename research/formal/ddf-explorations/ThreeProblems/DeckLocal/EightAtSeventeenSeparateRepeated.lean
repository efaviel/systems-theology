import DeckLocal.EightAtSeventeenSeparateMoments
import DeckLocal.EightAtSeventeenSeparateTransversal
import DeckLocal.EightAtSeventeenModel

namespace DeckLocal.EightAtSeventeen.Separate

open Finset DeckLocal.RigidCore DeckLocal.Components
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped Classical

variable {I : Type} {K : I → I → Prop}

theorem doubled_free (free : TwinFree K) (neighbor : ∀ i, ∃ j, K i j ∨ K j i) : TwinFree (doubled K) := by
  rintro ⟨b,i⟩ ⟨d,j⟩ obs
  have pair (u : Bool × I) := congrFun obs u
  have side : b=d := by
    by_contra ne
    obtain ⟨z,h|h⟩ := neighbor i
    · have p := congrArg Prod.fst (pair (b,z))
      have lhs : doubled K (b,i) (b,z) := ⟨rfl,h⟩
      have rhs : doubled K (d,j) (b,z) := (Iff.of_eq p).mp lhs
      exact ne rhs.1.symm
    · have p := congrArg Prod.snd (pair (b,z))
      have lhs : doubled K (b,z) (b,i) := ⟨rfl,h⟩
      have rhs : doubled K (b,z) (d,j) := (Iff.of_eq p).mp lhs
      exact ne rhs.1
  subst d
  refine Prod.ext (show b=b from rfl) ?_
  apply free
  funext z
  simpa only [profile,doubled,true_and] using pair (b,z)

theorem repeated_rigid_components {n k : ℕ} {r s : Fin n → Fin n → Prop}
    [DecidableRel r] [DecidableRel s] (deck : SameDeck r s k) (budget : k ≤ n)
    [Fintype I] (conn : Connected K) (large : 1 < Fintype.card I) (free : TwinFree K) (rigid : Rigid K)
    (c : Fin n → Bool × I) (onto : Function.Surjective c) (pr : ∀ x y, r x y ↔ doubled K (c x) (c y))
    (capacity : Fintype.card (Bool × I) < k) (marks : Fintype.card I + 4 ≤ k) : Nonempty (r ≃r s) := by
  classical
  let neighbor := has_neighbor conn large
  apply model_criterion deck budget (doubled_free free neighbor) c onto pr capacity
  intro d sur ps
  let w (f : Fin n → Bool × I) (b : Bool) (i : I) : ℤ := fiberSize f (b,i)
  let mass (f : Fin n → Bool × I) (b : Bool) : ℤ := ((∏ i, fiberSize f (b,i)) : ℕ)
  have pos (f : Fin n → Bool × I) (full : Function.Surjective f) (b : Bool) : 0 < mass f b := by
    apply Int.natCast_pos.mpr
    apply prod_pos
    intro i _
    obtain ⟨x,hx⟩ := full (b,i)
    exact Nat.card_pos_iff.mpr ⟨⟨x,hx⟩,inferInstance⟩
  have moments : PairMoments (w c true) (w c false) (w d true) (w d false)
      (mass c true) (mass c false) (mass d true) (mass d false) := by
    intro i j p q hp hq
    have obs := doubled_moment deck budget conn neighbor free rigid c d pr ps i j p q (by omega)
    simp only [Fintype.sum_bool] at obs
    dsimp only [mass,w]
    exact_mod_cast obs
  rcases two_weighted_populations (pos c onto _) (pos c onto _) (pos d sur _) (pos d sur _) moments with same|swapped
  · refine ⟨RelIso.refl _,?_⟩
    rintro ⟨b,i⟩
    cases b
    · exact Int.ofNat_inj.mp (congrFun same.2 i)
    · exact Int.ofNat_inj.mp (congrFun same.1 i)
  · let flip : Bool ≃ Bool := ⟨(!·),(!·),by decide,by decide⟩
    let swap : doubled K ≃r doubled K :=
      ⟨Equiv.prodCongr flip (Equiv.refl I),@fun a b => and_congr_left' (flip.injective.eq_iff)⟩
    refine ⟨swap,?_⟩
    rintro ⟨b,i⟩
    cases b
    · exact Int.ofNat_inj.mp (congrFun swapped.2 i)
    · exact Int.ofNat_inj.mp (congrFun swapped.1 i)

#print axioms repeated_rigid_components

end DeckLocal.EightAtSeventeen.Separate
