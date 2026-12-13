import DeckLocal.EightAtSeventeenSeparateComponents
import DeckLocal.EightAtSeventeenSeparateRepeated
import DeckLocal.EightAtSeventeenSeparateSource

namespace DeckLocal.EightAtSeventeen.Separate

open DeckLocal.RigidCore DeckLocal.Components
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped Classical

variable {I : Type} [Fintype I] {H : I → I → Prop} {L : Set I}

private def doubleToJoin {J : Type} (K : J → J → Prop) :
    doubled K ≃r join False False K K where
  toEquiv := Equiv.boolProdEquivSum _
  map_rel_iff' := by
    rintro ⟨(_|_),i⟩ ⟨(_|_),j⟩ <;> simp [Equiv.boolProdEquivSum,doubled,join]

theorem two_quotient_components {n : ℕ} {r s : Fin n → Fin n → Prop}
    [DecidableRel r] [DecidableRel s] (deck : SameDeck r s 9) (budget : 9 ≤ n)
    (irr : ∀ x, ¬r x x) (trans : ∀ {x y z}, r x y → r y z → r x z)
    (free : TwinFree H) (c : Fin n → I) (onto : Function.Surjective c)
    (pull : ∀ x y, r x y ↔ H (c x) (c y)) (eight : Fintype.card I = 8)
    (cut : matchesCut False False H L) (lc : Connected (restrict H L)) (rc : Connected (restrict H Lᶜ)) :
    Nonempty (r ≃r s) := by
  classical
  by_cases same : Nonempty (restrict H L ≃r restrict H Lᶜ)
  · obtain ⟨u⟩ := same
    have equal := Fintype.card_congr u.toEquiv
    rw [Fintype.card_compl_set,eight] at equal
    have size : Fintype.card L = 4 := by omega
    let e := (cutIso cut).symm.trans ((joinCongr False False (RelIso.refl _) u.symm).trans (doubleToJoin _).symm)
    have hi (i : I) : ¬H i i := by obtain ⟨x,rfl⟩ := onto i; exact fun h => irr x ((pull x x).mpr h)
    have ht {i j k : I} (a : H i j) (b : H j k) : H i k := by
      obtain ⟨x,rfl⟩ := onto i
      obtain ⟨y,rfl⟩ := onto j
      obtain ⟨z,rfl⟩ := onto k
      exact (pull x z).mp (trans ((pull _ _).mpr a) ((pull _ _).mpr b))
    have fr := cut_free free cut
    have rg := rigid_of_four (H:=restrict H L) (fun x => hi x.val) (fun a b => ht a b) lc fr size.le
    apply repeated_rigid_components deck budget lc (by omega) fr rg (e ∘ c) (e.surjective.comp onto)
      (fun x y => (pull x y).trans e.map_rel_iff.symm)
    · simp [size]
    · omega
  · by_cases small : Fintype.card L ≤ 4
    · exact distinct_quotient_components deck budget irr trans free c onto pull eight.le cut lc rc small same
    · have other : matchesCut False False H Lᶜ := fun x hx y hy =>
        ⟨(cut y (by simpa using hy) x hx).2,(cut y (by simpa using hy) x hx).1⟩
      have backEq : (Lᶜ : Set I)ᶜ = L := compl_compl L
      have back : Connected (restrict H (Lᶜ)ᶜ) :=
        (congrArg (fun T : Set I => Connected (restrict H T)) backEq).mpr lc
      apply distinct_quotient_components deck budget irr trans free c onto pull eight.le other rc back
      · rw [Fintype.card_compl_set,eight]
        omega
      · exact (congrArg (fun T : Set I => ¬ Nonempty (restrict H Lᶜ ≃r restrict H T)) backEq).mpr
          (fun ⟨e⟩ => same ⟨e.symm⟩)

theorem two_components_eight {n : ℕ} {r s : Fin n → Fin n → Prop}
    [DecidableRel r] [DecidableRel s] (deck : SameDeck r s 9) (budget : 9 ≤ n)
    (irr : ∀ x, ¬r x x) (trans : ∀ {x y z}, r x y → r y z → r x z)
    (eight : Fintype.card (Classes r) = 8) {S : Set (Fin n)} (cut : matchesCut False False r S)
    (left : Connected (restrict r S)) (right : Connected (restrict r Sᶜ)) : Nonempty (r ≃r s) := by
  obtain ⟨L,f,l,u⟩ := quotient_cut cut left right (by rw [Fintype.card_fin]; omega)
  exact two_quotient_components deck budget irr trans (quotient_twinFree r) (classOf r) (class_onto r)
    (fun x y => (quotient_pull r x y).symm) eight f l u

#print axioms two_components_eight

end DeckLocal.EightAtSeventeen.Separate
