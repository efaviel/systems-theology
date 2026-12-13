import DeckLocal.EightAtSeventeenAnchor

/-! Recognition of a twin blowup from a shorter tagged anchor. Fixed quotient
vertices are measured by a full transversal and one repeated vertex. -/

namespace DeckLocal.EightAtSeventeen

open Finset DeckLocal.RigidCore
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

variable {n k : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
variable {I B : Type*} [Fintype I] [Fintype B]

theorem traced_reconstruct (deck : SameDeck r s k) (hkn : k ≤ n) {H : I → I → Prop}
    (free : TwinFree H) (cr : Fin n → I) (onto : Function.Surjective cr)
    (pr : ∀ x y, r x y ↔ H (cr x) (cr y)) {inc : B → I} {keep : I → Prop}
    (anchor : TracedAnchor H inc keep) {b : ℕ} (small : Fintype.card I < k)
    (room : Fintype.card B + b ≤ k)
    (separator : ∀ w v : I → ℕ, HasMoments (fun (g : H ≃r H) i => g i) w v b →
      ∃ a : H ≃r H, ∀ i, w i = v (a i)) : Nonempty (r ≃r s) := by
  classical
  let e := quotient_model free cr onto pr
  obtain ⟨f⟩ := quotient_of_small deck hkn (by rw [Fintype.card_congr e.toEquiv]; exact small)
  let cs := e.toEquiv ∘ f.toEquiv.symm ∘ classOf s
  have ps (x y : Fin n) : s x y ↔ H (cs x) (cs y) :=
    ((quotient_pull s x y).symm.trans f.symm.map_rel_iff.symm).trans e.map_rel_iff.symm
  have fixedMass (i : I) (hi : ¬keep i) : fiberSize cr i = fiberSize cs i := by
    have eq := orbit_moment deck hkn free cr cs onto pr ps (fun _ : Fin 1 => i)
      (by rw [Fintype.card_fin]; omega)
    simp only [Fin.prod_univ_one, anchor.fixed i hi, sum_const, card_univ, nsmul_eq_mul] at eq
    exact Nat.eq_of_mul_eq_mul_left (Fintype.card_pos_iff.mpr ⟨RelIso.refl H⟩) eq
  obtain ⟨g,same⟩ := separator _ _ (short_trace_moments deck hkn anchor cr cs onto pr ps fixedMass room)
  let adjusted := g.toEquiv.symm ∘ cs
  have ps' (x y : Fin n) : s x y ↔ H (adjusted x) (adjusted y) := (ps x y).trans g.symm.map_rel_iff.symm
  apply isomorphic_of_fibers cr adjusted pr ps'
  intro i
  have eq : Nat.card {x // adjusted x = i} = fiberSize cs (g i) :=
    Nat.card_congr (Equiv.subtypeEquivRight fun x => g.toEquiv.symm_apply_eq)
  exact (same i).trans eq.symm

theorem aut_separator (H : I → I → Prop) {b : ℕ} (bound : Fintype.card (H ≃r H) ≤ b)
    (w v : I → ℕ) (mom : HasMoments (fun (g : H ≃r H) i => g i) w v b) :
    ∃ a : H ≃r H, ∀ i, w i = v (a i) := by
  let move := fun (g : H ≃r H) (i : I) => g i
  have permute (z : H ≃r H) : ∃ e : (H ≃r H) ≃ (H ≃r H), ∀ g i, move (e g) i = move z (move g i) := by
    exact ⟨{ toFun := fun g => g.trans z
             invFun := fun g => g.trans z.symm
             left_inv := fun g => by ext i; simp
             right_inv := fun g => by ext i; simp },fun _ _ => rfl⟩
  obtain ⟨a,h⟩ := orbit_identified move (RelIso.refl H) (fun _ => rfl) permute w v
    (fun d hd => mom d (hd.trans bound))
  exact ⟨a,fun i => (h i).symm⟩

theorem traced_aut_reconstruct (deck : SameDeck r s k) (hkn : k ≤ n) {H : I → I → Prop}
    (free : TwinFree H) (cr : Fin n → I) (onto : Function.Surjective cr)
    (pr : ∀ x y, r x y ↔ H (cr x) (cr y)) {inc : B → I} {keep : I → Prop}
    (anchor : TracedAnchor H inc keep) (small : Fintype.card I < k)
    (room : Fintype.card B + Fintype.card (H ≃r H) ≤ k) : Nonempty (r ≃r s) :=
  traced_reconstruct deck hkn free cr onto pr anchor small room (aut_separator H le_rfl)

#print axioms traced_reconstruct
#print axioms traced_aut_reconstruct

end DeckLocal.EightAtSeventeen
