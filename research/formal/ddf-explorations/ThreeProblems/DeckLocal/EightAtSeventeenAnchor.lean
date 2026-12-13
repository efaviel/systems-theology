import DeckLocal.RigidCoreActions

/-! Full quotient orbit moments from an induced subposet. Its traces must
distinguish all ambient vertices, and each of its copies must extend to a
quotient automorphism. Averaging over the possible tagged labels removes
the varying products of the base class sizes. -/

namespace DeckLocal.EightAtSeventeen

open Finset DeckLocal.RigidCore
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

variable {I B T A : Type*}

structure OrbitAnchor (H : I → I → Prop) (inc : B → I) : Prop where
  separates : ∀ i j, (∀ b, profile H i (inc b) = profile H j (inc b)) → i = j
  extension : ∀ f : B → I, (∀ b c, H (f b) (f c) ↔ H (inc b) (inc c)) →
    ∃ g : H ≃r H, ∀ b, f b = g (inc b)

structure TracedAnchor (H : I → I → Prop) (inc : B → I) (keep : I → Prop) : Prop where
  separates : ∀ u v, keep v → (∀ b, profile H u (inc b) = profile H v (inc b)) → u = v
  extension : ∀ f : B → I, (∀ b c, H (f b) (f c) ↔ H (inc b) (inc c)) →
    ∃ g : H ≃r H, ∀ b, f b = g (inc b)
  fixed : ∀ i, ¬ keep i → ∀ g : H ≃r H, g i = i

theorem OrbitAnchor.traced {H : I → I → Prop} {inc : B → I} (anchor : OrbitAnchor H inc) :
    TracedAnchor H inc (fun _ => True) :=
  ⟨fun i j _ => anchor.separates i j,anchor.extension,fun _ h => False.elim (h trivial)⟩

theorem TracedAnchor.stable {H : I → I → Prop} {inc : B → I} {keep : I → Prop}
    (a : TracedAnchor H inc keep) (g : H ≃r H) {i : I} (hi : keep i) : keep (g i) := by
  by_contra no
  have h := a.fixed _ no g.symm
  rw [g.symm_apply_apply] at h
  exact no (h ▸ hi)

theorem TracedAnchor.extend_label {H : I → I → Prop} {inc : B → I} {keep : I → Prop}
    (anchor : TracedAnchor H inc keep) (g : H ≃r H) {u v : I} (hv : keep v)
    (rows : ∀ b, profile H u (g (inc b)) = profile H v (inc b)) : u = g v := by
  have eq : g.symm u = v := by
    apply anchor.separates _ _ hv
    intro b
    have trace := profile_of_copy g (fun _ _ => g.map_rel_iff) (g.symm u) (inc b)
    rw [g.apply_symm_apply] at trace
    exact trace.symm.trans (rows b)
  exact (g.apply_symm_apply u).symm.trans (congrArg g eq)

theorem TracedAnchor.aut_injective {H : I → I → Prop} {inc : B → I} {keep : I → Prop}
    (anchor : TracedAnchor H inc keep) : Function.Injective (fun g : H ≃r H => fun b => g (inc b)) := by
  intro g h eq
  ext i
  by_cases hi : keep i
  · apply anchor.extend_label h hi
    intro b
    have he : g (inc b) = h (inc b) := congrFun eq b
    rw [← he]
    exact profile_of_copy g (fun _ _ => g.map_rel_iff) i (inc b)
  · exact (anchor.fixed i hi g).trans (anchor.fixed i hi h).symm

/-- The base is faithful on automorphisms. Only the indicated labels need
distinct traces when the target is a marginal distribution of class sizes. -/
structure PartialAnchor (H : I → I → Prop) (inc : B → I) (keep : I → Prop) : Prop where
  separates : ∀ u v, keep v → (∀ b, profile H u (inc b) = profile H v (inc b)) → u = v
  extension : ∀ f : B → I, (∀ b c, H (f b) (f c) ↔ H (inc b) (inc c)) →
    ∃ g : H ≃r H, ∀ b, f b = g (inc b)
  aut_injective : Function.Injective (fun g : H ≃r H => fun b => g (inc b))
  stable : ∀ (g : H ≃r H) {i}, keep i → keep (g i)

theorem TracedAnchor.toPartial {H : I → I → Prop} {inc : B → I} {keep : I → Prop}
    (a : TracedAnchor H inc keep) : PartialAnchor H inc keep :=
  ⟨a.separates,a.extension,a.aut_injective,a.stable⟩

theorem PartialAnchor.extend_label {H : I → I → Prop} {inc : B → I} {keep : I → Prop}
    (anchor : PartialAnchor H inc keep) (g : H ≃r H) {u v : I} (hv : keep v)
    (rows : ∀ b, profile H u (g (inc b)) = profile H v (inc b)) : u = g v := by
  have eq : g.symm u = v := by
    apply anchor.separates _ _ hv
    intro b
    have trace := profile_of_copy g (fun _ _ => g.map_rel_iff) (g.symm u) (inc b)
    rw [g.apply_symm_apply] at trace
    exact trace.symm.trans (rows b)
  exact (g.apply_symm_apply u).symm.trans (congrArg g eq)

private def tagAt (inc : B → I) (tag : T → I) : B ⊕ T → I := Sum.elim inc tag

private def tagShape (H : I → I → Prop) (inc : B → I) (tag : T → I) (x y : B ⊕ T) :=
  H (tagAt inc tag x) (tagAt inc tag y)

private noncomputable def tagEquiv {H : I → I → Prop} {inc : B → I} {keep : I → Prop} (anchor : PartialAnchor H inc keep)
    {r : A → A → Prop} (c : A → I) (pr : ∀ x y, r x y ↔ H (c x) (c y)) (tag : T → I) (usable : ∀ t, keep (tag t)) :
    (Σ g : H ≃r H, ∀ z : B ⊕ T, {x : A // c x = g (tagAt inc tag z)}) ≃ Strong (tagShape H inc tag) r := by
  let build (z : Σ g : H ≃r H, ∀ u : B ⊕ T, {x : A // c x = g (tagAt inc tag u)}) :
      Strong (tagShape H inc tag) r :=
    ⟨fun u => (z.2 u).val,fun u v => (pr _ _).trans (by rw [(z.2 u).property,(z.2 v).property]; exact z.1.map_rel_iff)⟩
  apply Equiv.ofBijective build
  constructor
  · rintro ⟨g,p⟩ ⟨h,q⟩ same
    have obs (z : B ⊕ T) : (p z).val = (q z).val := congrFun (congrArg Subtype.val same) z
    have eq : g = h := anchor.aut_injective (funext fun b =>
      (p (.inl b)).property.symm.trans ((congrArg c (obs (.inl b))).trans (q (.inl b)).property))
    subst h
    exact congrArg (Sigma.mk g) (funext fun z => Subtype.ext (obs z))
  · intro f
    have copy (z u : B ⊕ T) : H (c (f.val z)) (c (f.val u)) ↔ H (tagAt inc tag z) (tagAt inc tag u) :=
      (pr _ _).symm.trans (f.property z u)
    obtain ⟨g,base⟩ := anchor.extension (fun b => c (f.val (.inl b))) (fun b d => copy (.inl b) (.inl d))
    have matched (z : B ⊕ T) : c (f.val z) = g (tagAt inc tag z) := by
      cases z with
      | inl b => exact base b
      | inr t =>
        apply anchor.extend_label g (usable t)
        intro b
        rw [← base b]
        exact Prod.ext (propext (copy (.inr t) (.inl b))) (propext (copy (.inl b) (.inr t)))
    exact ⟨⟨g,fun z => ⟨f.val z,matched z⟩⟩,rfl⟩

private theorem tag_count [Fintype I] [Fintype B] [Fintype T] [Finite A]
    {H : I → I → Prop} {inc : B → I} {keep : I → Prop} (anchor : PartialAnchor H inc keep)
    {r : A → A → Prop} (c : A → I) (pr : ∀ x y, r x y ↔ H (c x) (c y)) (tag : T → I) (usable : ∀ t, keep (tag t)) :
    strongCount (tagShape H inc tag) r =
      ∑ g : H ≃r H, (∏ i, fiberSize c (g (inc i))) * ∏ j, fiberSize c (g (tag j)) := by
  rw [strongCount,Nat.card_congr (tagEquiv anchor c pr tag usable).symm,Nat.card_sigma]
  apply sum_congr rfl
  intro g _
  rw [Nat.card_pi,Fintype.prod_sum_type]
  rfl

private theorem average_tags [Fintype I] [Fintype B] [Fintype T] (H : I → I → Prop)
    (inc : B → I) (tag : T → I) (w : I → ℕ) :
    (∑ h : H ≃r H, ∑ g : H ≃r H, (∏ i, w (g (inc i))) * ∏ j, w (g (h (tag j)))) =
      (∑ g : H ≃r H, ∏ i, w (g (inc i))) * ∑ h : H ≃r H, ∏ j, w (h (tag j)) := by
  classical
  rw [sum_comm,sum_mul]
  apply sum_congr rfl
  intro g _
  rw [← mul_sum]
  apply congrArg (_ * ·)
  let move : (H ≃r H) ≃ (H ≃r H) :=
    { toFun := fun h => h.trans g
      invFun := fun h => h.trans g.symm
      left_inv := fun h => by ext; simp
      right_inv := fun h => by ext; simp }
  exact Fintype.sum_equiv move _ _ (fun _ => rfl)

private theorem tag_compare {n k : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s k) (hkn : k ≤ n) [Fintype I] [Fintype B] [Fintype T] {H : I → I → Prop} {inc : B → I}
    {keep : I → Prop} (anchor : PartialAnchor H inc keep) (cr cs : Fin n → I)
    (pr : ∀ x y, r x y ↔ H (cr x) (cr y)) (ps : ∀ x y, s x y ↔ H (cs x) (cs y))
    (tag : T → I) (usable : ∀ t, keep (tag t)) (bound : Fintype.card B + Fintype.card T ≤ k) :
    (∑ g : H ≃r H, (∏ i, fiberSize cr (g (inc i))) * ∏ j, fiberSize cr (g (tag j))) =
      ∑ g : H ≃r H, (∏ i, fiberSize cs (g (inc i))) * ∏ j, fiberSize cs (g (tag j)) := by
  rw [← tag_count anchor cr pr tag usable,← tag_count anchor cs ps tag usable]
  exact strongCount_eq deck hkn _ (by simpa only [Fintype.card_sum] using bound)

theorem partial_tag_moment {n k : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s k) (hkn : k ≤ n) [Fintype I] [Fintype B] [Fintype T] {H : I → I → Prop}
    {inc : B → I} {keep : I → Prop} (anchor : PartialAnchor H inc keep) (cr cs : Fin n → I)
    (onto : Function.Surjective cr) (pr : ∀ x y, r x y ↔ H (cr x) (cr y))
    (ps : ∀ x y, s x y ↔ H (cs x) (cs y)) (tag : T → I) (usable : ∀ t, keep (tag t))
    (room : Fintype.card B + Fintype.card T ≤ k) :
    (∑ g : H ≃r H, ∏ j, fiberSize cr (g (tag j))) = ∑ g : H ≃r H, ∏ j, fiberSize cs (g (tag j)) := by
  classical
  let emptyTag := (fun z : Fin 0 => Fin.elim0 z : Fin 0 → I)
  have base : (∑ g : H ≃r H, ∏ i, fiberSize cr (g (inc i))) = ∑ g : H ≃r H, ∏ i, fiberSize cs (g (inc i)) := by
    simpa only [Finset.univ_eq_empty,Finset.prod_empty,mul_one] using
      tag_compare deck hkn anchor cr cs pr ps emptyTag (fun t => t.elim0) (by rw [Fintype.card_fin]; omega)
  have pos : 0 < ∑ g : H ≃r H, ∏ i, fiberSize cr (g (inc i)) := by
    apply (show 0 < ∏ i, fiberSize cr ((RelIso.refl H) (inc i)) from ?_).trans_le
      (single_le_sum (s := univ) (f := fun g : H ≃r H => ∏ i, fiberSize cr (g (inc i))) (fun _ _ => Nat.zero_le _) (mem_univ _))
    apply prod_pos
    intro i _
    obtain ⟨x,hx⟩ := onto ((RelIso.refl H) (inc i))
    exact Nat.card_pos_iff.mpr ⟨⟨x,hx⟩,inferInstance⟩
  have z := sum_congr (s₁ := (univ : Finset (H ≃r H))) rfl (fun h _ =>
    tag_compare deck hkn anchor cr cs pr ps (fun j : T => h (tag j)) (fun j => anchor.stable h (usable j)) room)
  rw [average_tags H inc tag (fiberSize cr),average_tags H inc tag (fiberSize cs),← base] at z
  exact Nat.eq_of_mul_eq_mul_left pos z

theorem trace_tag_moment {n k : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s k) (hkn : k ≤ n) [Fintype I] [Fintype B] [Fintype T] {H : I → I → Prop}
    {inc : B → I} {keep : I → Prop} (anchor : TracedAnchor H inc keep) (cr cs : Fin n → I)
    (onto : Function.Surjective cr) (pr : ∀ x y, r x y ↔ H (cr x) (cr y))
    (ps : ∀ x y, s x y ↔ H (cs x) (cs y)) (tag : T → I) (usable : ∀ t, keep (tag t))
    (room : Fintype.card B + Fintype.card T ≤ k) :
    (∑ g : H ≃r H, ∏ j, fiberSize cr (g (tag j))) = ∑ g : H ≃r H, ∏ j, fiberSize cs (g (tag j)) :=
  partial_tag_moment deck hkn anchor.toPartial cr cs onto pr ps tag usable room

theorem restricted_moments {n k : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s k) (hkn : k ≤ n) [Fintype I] [Fintype B] [Fintype T] {H : I → I → Prop}
    {inc : B → I} {keep : I → Prop} (anchor : PartialAnchor H inc keep) (cr cs : Fin n → I)
    (onto : Function.Surjective cr) (pr : ∀ x y, r x y ↔ H (cr x) (cr y))
    (ps : ∀ x y, s x y ↔ H (cs x) (cs y)) (coord : T → I) (usable : ∀ j, keep (coord j))
    (move : (H ≃r H) → T → T) (law : ∀ (g : H ≃r H) j, g (coord j) = coord (move g j))
    {b : ℕ} (room : Fintype.card B + b ≤ k) :
    HasMoments move (fiberSize cr ∘ coord) (fiberSize cs ∘ coord) b := by
  classical
  intro d hd
  let U := (i : T) × Fin (d i)
  let tag := fun z : U => coord z.1
  have size : Fintype.card U = ∑ i, d i := by simp [U,Fintype.card_sigma]
  have eq := partial_tag_moment deck hkn anchor cr cs onto pr ps tag (fun z => usable z.1) (by omega)
  have factor (w : I → ℕ) (g : H ≃r H) :
      (∏ z : U, w (g (tag z))) = ∏ i, (w ∘ coord) (move g i)^d i := by
    change (∏ z : (i : T) × Fin (d i), w (g (coord z.1))) = _
    rw [Fintype.prod_sigma]
    simp [law]
  simpa only [factor] using eq

theorem short_trace_moments {n k : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s k) (hkn : k ≤ n) [Fintype I] [Fintype B] {H : I → I → Prop}
    {inc : B → I} {keep : I → Prop} (anchor : TracedAnchor H inc keep) (cr cs : Fin n → I)
    (onto : Function.Surjective cr) (pr : ∀ x y, r x y ↔ H (cr x) (cr y))
    (ps : ∀ x y, s x y ↔ H (cs x) (cs y)) (fixedMass : ∀ i, ¬ keep i → fiberSize cr i = fiberSize cs i)
    {b : ℕ} (room : Fintype.card B + b ≤ k) :
    HasMoments (fun (g : H ≃r H) i => g i) (fiberSize cr) (fiberSize cs) b := by
  classical
  intro d hd
  let T := (i : I) × Fin (d i)
  let K := fun z : T => keep z.1
  let X := {z : T // K z}
  let Y := {z : T // ¬ K z}
  let tag := fun z : X => z.val.1
  have cardT : Fintype.card T = ∑ i, d i := by simp [T,Fintype.card_sigma]
  have small : Fintype.card X ≤ Fintype.card T := Fintype.card_subtype_le _
  have core := partial_tag_moment deck hkn anchor.toPartial cr cs onto pr ps tag (fun z => z.property) (by omega)
  let mass := fun (w : I → ℕ) => ∏ y : Y, w y.val.1
  have massEq : mass (fiberSize cr) = mass (fiberSize cs) := prod_congr rfl fun i _ => fixedMass _ i.property
  have value (w : I → ℕ) (g : H ≃r H) :
      (∏ i : I, w (g i)^d i) = (∏ z : X, w (g (tag z))) * mass w := by
    calc
      _ = ∏ z : T, w (g z.1) := by rw [Fintype.prod_sigma]; simp
      _ = ∏ z : X ⊕ Y, w (g ((Equiv.sumCompl K z).1)) := (Equiv.prod_comp (Equiv.sumCompl K) _).symm
      _ = _ := by
        rw [Fintype.prod_sum_type]
        apply congrArg (_ * ·)
        exact prod_congr rfl fun y _ => congrArg w (anchor.fixed _ y.property g)
  change (∑ g : H ≃r H, ∏ i : I, fiberSize cr (g i)^d i) = ∑ g : H ≃r H, ∏ i : I, fiberSize cs (g i)^d i
  simp only [value,← sum_mul,core,massEq]

theorem short_orbit_moments {n k : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s k) (hkn : k ≤ n) [Fintype I] [Fintype B] {H : I → I → Prop} {inc : B → I}
    (anchor : OrbitAnchor H inc) (cr cs : Fin n → I) (onto : Function.Surjective cr)
    (pr : ∀ x y, r x y ↔ H (cr x) (cr y)) (ps : ∀ x y, s x y ↔ H (cs x) (cs y))
    {b : ℕ} (room : Fintype.card B + b ≤ k) :
    HasMoments (fun (g : H ≃r H) i => g i) (fiberSize cr) (fiberSize cs) b :=
  short_trace_moments deck hkn anchor.traced cr cs onto pr ps (fun _ h => False.elim (h trivial)) room

#print axioms restricted_moments
#print axioms short_trace_moments
#print axioms short_orbit_moments

end DeckLocal.EightAtSeventeen
