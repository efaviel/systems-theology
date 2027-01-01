import TripleRules
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Card

namespace PaperSeven
abbrev Family := Finset (Finset Nat)
abbrev Event := (_D : Finset Nat) × Nat

def closed (f : Family) : Prop := ∀ D ∈ f, ∀ E ∈ f, D ∩ E ∈ f
def losses (f : Family) (D : Finset Nat) := D.filter (fun v => D.erase v ∉ f)
def events (f : Family) : Finset Event := f.sigma (losses f)
def cost (w : Weight) (f : Family) := ∑ D ∈ f, ∑ v ∈ losses f D, w v
def slot (i : Nat) (e : Event) := if e.2 = i then e.1 else e.1.erase e.2

theorem event_mem {D : Finset Nat} {v : Nat} {f : Family} :
    (⟨D,v⟩ : Event) ∈ events f ↔ D ∈ f ∧ v ∈ D ∧ D.erase v ∉ f := by
  simp [events, losses]

/-- Charges for deleting i occupy present slots. Other charges occupy absent slots.
Two distinct deletions cannot occupy the same absent slot by closure under intersections. -/
theorem slot_injective (f : Family) (i : Nat) (hc : closed f) :
    Set.InjOn (slot i) (events f : Set Event) := by
  rintro ⟨D,v⟩ he ⟨E,u⟩ hg heq
  obtain ⟨hd,hv,hl⟩ := event_mem.mp he
  obtain ⟨hf,hu,hm⟩ := event_mem.mp hg
  change (if v = i then D else D.erase v) = (if u = i then E else E.erase u) at heq
  split at heq <;> split at heq
  · subst_vars
    rfl
  · exact False.elim (hm (heq ▸ hd))
  · exact False.elim (hl (heq.symm ▸ hf))
  · by_cases hvu : v = u
    · subst u
      have hde : D = E := by
        calc D = insert v (D.erase v) := (Finset.insert_erase hv).symm
             _ = insert v (E.erase v) := by rw [heq]
             _ = E := Finset.insert_erase hu
      subst E
      rfl
    · have hve : v ∉ E := by
        intro hve'
        have : v ∈ E.erase u := Finset.mem_erase.mpr ⟨hvu,hve'⟩
        rw [← heq] at this
        exact (Finset.mem_erase.mp this).1 rfl
      have meet : D ∩ E = D.erase v := by
        ext j
        rw [Finset.mem_inter, Finset.mem_erase]
        constructor
        · rintro ⟨hj,hj'⟩
          exact ⟨fun he => hve (he ▸ hj'),hj⟩
        · rintro ⟨hne,hj⟩
          have : j ∈ D.erase v := Finset.mem_erase.mpr ⟨hne,hj⟩
          rw [heq] at this
          exact ⟨hj,(Finset.mem_erase.mp this).2⟩
      exact False.elim (hl (meet ▸ hc D hd E hf))

theorem deletion_bound (f : Family) (i : Nat) (pool : Family) (w : Weight) (M : Nat)
    (hc : closed f) (hm : ∀ D ∈ f, ∀ v ∈ D, w v ≤ M)
    (hp : ∀ D ∈ f, D ∈ pool ∧ ∀ v ∈ D, v ≠ i → D.erase v ∈ pool) :
    cost w f ≤ pool.card * M := by
  have hmap : Set.MapsTo (slot i) (events f : Set Event) (pool : Set (Finset Nat)) := by
    rintro ⟨D,v⟩ he
    obtain ⟨hd,hv,_⟩ := event_mem.mp he
    change (if v = i then D else D.erase v) ∈ pool
    split
    · exact (hp D hd).1
    · exact (hp D hd).2 v hv (by assumption)
  have hcard := Finset.card_le_card_of_injOn (slot i) hmap (slot_injective f i hc)
  calc
    cost w f = ∑ e ∈ events f, w e.2 :=
      Finset.sum_sigma' f (losses f) (fun _ v => w v)
    _ ≤ ∑ _e ∈ events f, M := by
      apply Finset.sum_le_sum
      rintro ⟨D,v⟩ he
      obtain ⟨hd,hv,_⟩ := event_mem.mp he
      exact hm D hd v hv
    _ = (events f).card * M := by simp
    _ ≤ pool.card * M := Nat.mul_le_mul_right _ hcard

def neighbors (ps : List Port) := (ps.flatMap (fun p => [p.x,p.y])).dedup
def size (ps : List Port) := 1 + (neighbors ps).length + ps.length
def slots (i : Nat) (ps : List Port) : List (Finset Nat) :=
  {i} :: (((neighbors ps).map (fun x => {i,x})) ++ (ps.map (fun p => {i,p.x,p.y})))
def zone (i : Nat) (ps : List Port) (D : Finset Nat) : Prop :=
  i ∈ D ∧ ∃ p ∈ ps, D ⊆ {i,p.x,p.y}

theorem zone_cover {i : Nat} {ps : List Port} {D : Finset Nat} (h : zone i ps D) :
    D ∈ (slots i ps).toFinset := by
  obtain ⟨hi,p,hp,hs⟩ := h
  have part : ∀ j ∈ D, j = i ∨ j = p.x ∨ j = p.y :=
    fun j hj => by simpa using hs hj
  have hx : p.x ∈ neighbors ps := List.mem_dedup.mpr
    (List.mem_flatMap.mpr ⟨p,hp,by simp⟩)
  have hy : p.y ∈ neighbors ps := List.mem_dedup.mpr
    (List.mem_flatMap.mpr ⟨p,hp,by simp⟩)
  simp only [slots, List.mem_toFinset, List.mem_cons, List.mem_append, List.mem_map]
  by_cases ax : p.x ∈ D
  · by_cases ay : p.y ∈ D
    · refine Or.inr (Or.inr ⟨p, hp, Finset.Subset.antisymm ?_ hs⟩)
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl <;> assumption
    · refine Or.inr (Or.inl ⟨p.x,hx,Finset.Subset.antisymm ?_ ?_⟩)
      · intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl <;> assumption
      intro j hj
      rcases part j hj with h | h | h
      · simp [h]
      · simp [h]
      · exact False.elim (ay (h ▸ hj))
  · by_cases ay : p.y ∈ D
    · refine Or.inr (Or.inl ⟨p.y,hy,Finset.Subset.antisymm ?_ ?_⟩)
      · intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl <;> assumption
      intro j hj
      rcases part j hj with h | h | h
      · simp [h]
      · exact False.elim (ax (h ▸ hj))
      · simp [h]
    · left
      refine Finset.Subset.antisymm ?_ (by simp [hi])
      intro j hj
      rcases part j hj with h | h | h
      · simp [h]
      · exact False.elim (ax (h ▸ hj))
      · exact False.elim (ay (h ▸ hj))

theorem triple_bound (f : Family) (i : Nat) (ps : List Port) (w : Weight) (M : Nat)
    (hc : closed f) (hm : ∀ D ∈ f, ∀ v ∈ D, w v ≤ M)
    (hz : ∀ D ∈ f, zone i ps D) :
    cost w f ≤ size ps * M := by
  have count : (slots i ps).length = size ps := by
    simp [slots, size]
    omega
  refine le_trans (deletion_bound f i (slots i ps).toFinset w M hc hm ?_)
    (Nat.mul_le_mul_right _ (le_trans (List.toFinset_card_le _) (le_of_eq count)))
  intro D hD
  refine ⟨zone_cover (hz D hD), ?_⟩
  intro v _ hv
  obtain ⟨hi,p,hp,hs⟩ := hz D hD
  exact zone_cover ⟨Finset.mem_erase.mpr ⟨Ne.symm hv,hi⟩,p,hp,
    Finset.Subset.trans (Finset.erase_subset _ _) hs⟩

end PaperSeven
