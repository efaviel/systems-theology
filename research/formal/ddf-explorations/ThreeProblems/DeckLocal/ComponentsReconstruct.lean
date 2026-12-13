import DeckLocal.ComponentsConnected
import DeckLocal.ComponentsGluing

/-! One-sided reconstruction by removing maximal connected induced suborders. -/

namespace DeckLocal.Components

open scoped Classical

variable {A B : Type}

/-- A component is a connected induced suborder with no incoming or outgoing
comparison to any point of its complement. -/
def IsComponent (r : A → A → Prop) (S : Set A) : Prop :=
  Connected (restrict r S) ∧ matchesCut False False r S

theorem small_of_components [Finite A] {r : A → A → Prop} {k : ℕ}
    (bound : ∀ S : Set A, IsComponent r S → S.ncard < k) : SmallComponents r k := by
  classical
  intro S conn
  let F := {U : Set A // S ⊆ U ∧ Connected (restrict r U)}
  let : Nonempty F := ⟨⟨S,Set.Subset.rfl,conn⟩⟩
  obtain ⟨U,maximal⟩ := Finite.exists_max (fun u : F => u.val.ncard)
  have cut : matchesCut False False r U.val := by
    intro x hx y hy
    have no : ¬(r x y ∨ r y x) := by
      intro adj
      let next : F := ⟨insert y U.val,U.property.1.trans (Set.subset_insert y U.val),
        insert_connected U.property.2 hx adj⟩
      have larger := maximal next
      change (insert y U.val).ncard ≤ U.val.ncard at larger
      rw [Set.ncard_insert_of_notMem hy] at larger
      omega
    exact ⟨iff_false_intro fun e => no (.inl e),iff_false_intro fun e => no (.inr e)⟩
  exact (Set.ncard_le_ncard U.property.1).trans_lt (bound _ ⟨U.property.2,cut⟩)

/-- An induced image of a largest component of size below k cannot touch
another target vertex. Such a vertex would furnish a connected card one
point larger than every connected subset of the source. -/
theorem largest_match [Finite A] [Finite B] {r : A → A → Prop} {s : B → B → Prop}
    {k : ℕ} {S : Set A} (counts : CountsThrough k r s)
    (conn : Connected (restrict r S))
    (largest : ∀ U : Set A, Connected (restrict r U) → U.ncard ≤ S.ncard)
    (cap : S.ncard < k) :
    ∃ T : Set B, IsComponent s T ∧ Nonempty (restrict r S ≃r restrict s T) := by
  classical
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  have occurs := compare_occurrences counts (restrict r S)
    (show Fintype.card S ≤ k by rw [Set.fintypeCard_eq_ncard]; exact cap.le)
  obtain ⟨f⟩ := occurs.mp ⟨inclusion r S⟩
  let T := Set.range f
  let e : restrict r S ≃r restrict s T := imageIso f
  have same : T.ncard=S.ncard := (Nat.card_congr e.toEquiv).symm
  have conT := connected_iso e conn
  refine ⟨T,⟨conT,?_⟩,⟨e⟩⟩
  intro x hx y hy
  have no : ¬(s x y ∨ s y x) := by
    intro adj
    let U := insert y T
    have hu : Connected (restrict s U) := insert_connected conT hx adj
    have bigger : U.ncard=S.ncard+1 := (Set.ncard_insert_of_notMem hy).trans (congrArg (·+1) same)
    have hcard : Fintype.card U ≤ k := by rw [Set.fintypeCard_eq_ncard,bigger]; omega
    obtain ⟨g⟩ := (compare_occurrences counts (restrict s U) hcard).mpr ⟨inclusion s U⟩
    have bound := largest _ (connected_iso (imageIso g) hu)
    have eq : (Set.range g).ncard=U.ncard := (Nat.card_congr (imageIso g).toEquiv).symm
    omega
  exact ⟨iff_false_intro fun e => no (.inl e),iff_false_intro fun e => no (.inr e)⟩

/-- Only the first host has a bound on component size. The competitor can
initially be connected, and has no prescribed partition. -/
theorem reconstruct_small_components [Finite A] [Finite B] {r : A → A → Prop}
    {s : B → B → Prop} {k : ℕ} (counts : CountsThrough k r s)
    (size : Nat.card A = Nat.card B) (small : SmallComponents r k) : Nonempty (r ≃r s) := by
  classical
  have recur (m : ℕ) : ∀ (A B : Type) [Finite A] [Finite B]
      (r : A → A → Prop) (s : B → B → Prop), Nat.card A = m → Nat.card B = m →
      CountsThrough k r s → SmallComponents r k → Nonempty (r ≃r s) := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro A B fa fb r s ha hb cs sm
      by_cases inhabited : Nonempty A
      · let : Nonempty A := inhabited
        obtain ⟨S,cn,large⟩ := exists_largest r
        obtain ⟨T,ct,⟨e⟩⟩ := largest_match cs cn large (sm S cn)
        have left := largest_cut cn large
        have smaller := strip_common left ct.2 e cs
        have pos : 0 < S.ncard := Nat.card_pos_iff.mpr ⟨cn.1,inferInstance⟩
        have sum := S.ncard_add_ncard_compl
        have dec : Sᶜ.ncard < m := by omega
        have eq : S.ncard=T.ncard := Nat.card_congr e.toEquiv
        have rest : Tᶜ.ncard=Sᶜ.ncard := by rw [Set.ncard_compl,Set.ncard_compl,ha,hb,eq]
        obtain ⟨q⟩ := ih _ dec ↥(Sᶜ : Set A) ↥(Tᶜ : Set B) _ _ rfl rest
          smaller (bounded_suborder sm Sᶜ)
        exact glue_iso left ct.2 e q
      · let : IsEmpty A := not_nonempty_iff.mp inhabited
        have zero : Nat.card A = 0 := Nat.card_eq_zero.mpr (.inl inferInstance)
        have zb : Nat.card B = 0 := by omega
        let : IsEmpty B := not_nonempty_iff.mp fun ne =>
          (Nat.card_pos_iff.mpr ⟨ne,fb⟩).ne' zb
        exact ⟨RelIso.relIsoOfIsEmpty _ _⟩
  exact recur _ A B r s rfl size.symm counts small

end DeckLocal.Components
