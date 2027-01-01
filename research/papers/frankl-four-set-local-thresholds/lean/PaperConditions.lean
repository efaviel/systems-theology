import DeletionSlots

namespace PaperSeven

def Triangle.points (t : Triangle) : Finset Nat := {t.i,t.j,t.k}
def Triangle.check (t : Triangle) (labels : List Nat) (w : Weight) (q : Nat) :=
  decide (t.i < t.j ∧ t.j < t.k ∧ t.i ∈ labels ∧ t.j ∈ labels ∧ t.k ∈ labels ∧
    q ≤ 7 * w t.i ∧ q ≤ 7 * w t.j ∧ q ≤ 7 * w t.k ∧
    q * 3 ≤ 7 * (w t.i + w t.j) ∧ q * 3 ≤ 7 * (w t.i + w t.k) ∧
    q * 3 ≤ 7 * (w t.j + w t.k) ∧ q * 7 ≤ 7 * (w t.i + (w t.j + w t.k)))

def Triangle.good (t : Triangle) (labels : List Nat) (w : Weight) (q : Nat) : Prop :=
  t.i < t.j ∧ t.j < t.k ∧ t.i ∈ labels ∧ t.j ∈ labels ∧ t.k ∈ labels ∧
  ∀ J : Finset Nat, J ⊆ t.points → q * (2 ^ J.card - 1) ≤ 7 * ∑ v ∈ J, w v

theorem Triangle.sound {t : Triangle} {labels : List Nat} {w : Weight} {q : Nat}
    (h : t.check labels w q = true) : t.good labels w q := by
  obtain ⟨hij,hjk,hi,hj,hk,ai,aj,ak,aij,aik,ajk,aijk⟩ := of_decide_eq_true h
  refine ⟨hij,hjk,hi,hj,hk,?_⟩
  intro J hs
  have eq : J = t.points.filter (fun v => v ∈ J) := by
    ext v
    exact ⟨fun hv => Finset.mem_filter.mpr ⟨hs hv,hv⟩,fun hv => (Finset.mem_filter.mp hv).2⟩
  have h₁ : t.i ∉ ({t.j,t.k} : Finset Nat) := by
    simp [ne_of_lt hij, ne_of_lt (lt_trans hij hjk)]
  have h₂ : t.j ∉ ({t.k} : Finset Nat) := by simp [ne_of_lt hjk]
  rw [eq, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_filter]
  unfold points
  simp only [Finset.sum_insert h₁, Finset.sum_insert h₂, Finset.sum_singleton]
  by_cases i : t.i ∈ J <;> by_cases j : t.j ∈ J <;> by_cases k : t.k ∈ J <;>
    simp [i,j,k] <;> assumption

def Table.numerator (d : Table) : Nat :=
  if d.anchor = 0 then 7 else if d.anchor ≤ 2 then 8 else 4

/-- The last inequality is 2(q − 210j / (K − n)) > 2 or 1 respectively. -/
def Table.margin (d : Table) (lo hi : Nat) : Prop :=
  if d.anchor = 0 then 2 * hi ≤ 5 * lo else
    d.anchor ∈ d.labels ∧ d.n = 2 * d.ts.length ∧ hi ≤ 10 * d.scale ∧ d.n < 1000000 ∧
    2 * d.numerator * (1000000 - d.n) >
    2 * 7 * 210 * d.ts.length + (if d.anchor ≤ 2 then 2 else 1) * 7 * (1000000 - d.n)

instance (d : Table) (lo hi : Nat) : Decidable (d.margin lo hi) := by
  unfold Table.margin
  infer_instance

def Table.audit (d : Table) (lo hi cap : Nat) : Bool :=
  decide (0 < lo ∧ d.margin lo hi ∧ (d.anchor = 0 → cap ≤ 39)) &&
  d.ts.all (fun t => t.check d.labels d.w (d.numerator * d.scale)) &&
  d.labels.all (fun v =>
    decide (lo ≤ d.w v ∧ d.w v ≤ hi ∧
      size (d.fan v) * hi + d.n * d.scale ≤ (cap + 3) * d.scale) &&
    (d.fan v).all (fun p => decide (p.x ≠ p.y ∧ p.x ∈ d.labels ∧ p.y ∈ d.labels)))

def Table.literalOne (d : Table) : Prop :=
  ∀ v ∈ d.labels, ∀ S : Finset Nat, (∀ j ∈ S, j ∈ d.labels) → v ∉ S →
  (∀ p ∈ d.fan v, ¬ ({p.x,p.y} : Finset Nat) ⊂ S) →
  total (d.fan v) (fun p => (2 ^ (S ∩ {v,p.x,p.y}).card - 1) * p.a) ≤ ∑ j ∈ S, d.w j

def Table.literalTwo (d : Table) (cap : Nat) : Prop :=
  ∀ i ∈ d.labels, ∀ f : Family, closed f → (∀ D ∈ f, zone i (d.fan i) D) →
  cost d.w f + d.n * d.scale ≤ (cap + 3) * d.scale

def Table.certified (d : Table) (lo hi cap : Nat) : Prop :=
  d.valid ∧ d.literalOne ∧ d.literalTwo cap ∧
  (∀ t ∈ d.ts, t.good d.labels d.w (d.numerator * d.scale)) ∧
  0 < lo ∧ d.margin lo hi ∧ (d.anchor = 0 → cap ≤ 39) ∧
  ∀ v ∈ d.labels, lo ≤ d.w v ∧ d.w v ≤ hi

theorem Table.audit_sound {d : Table} {lo hi cap : Nat} (hv : d.valid)
    (ha : d.audit lo hi cap = true) : d.certified lo hi cap := by
  simp only [audit, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ha
  obtain ⟨⟨⟨hl,hm,capok⟩,ht⟩,hw⟩ := ha
  refine ⟨hv,?_,?_,fun t h => Triangle.sound (ht t h),hl,hm,capok,
    fun v h => ⟨(hw v h).1.1,(hw v h).1.2.1⟩⟩
  · intro v h S hs hn he
    have ha : admissible (d.fan v) S := by
      intro p hp hx hy
      have hsub : ({p.x,p.y} : Finset Nat) ⊆ S := by
        intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl <;> assumption
      exact Finset.Subset.antisymm (by_contra fun h' => he p hp ⟨hsub,h'⟩) hsub
    have heq : total (d.fan v) (fun p => (2 ^ (S ∩ {v,p.x,p.y}).card - 1) * p.a) =
        total (d.fan v) (hit (view S)) := by
      unfold total
      congr 1
      apply List.map_congr_left
      intro p hp
      rw [hit_finset p S ((hw v h).2 p hp).1]
      rw [Finset.inter_comm, Finset.insert_inter_of_notMem hn]
    rw [heq]
    exact (hv.2 v h).2.2 S hs ha
  · intro i h f hc hz
    have maxw : ∀ D ∈ f, ∀ v ∈ D, d.w v ≤ hi := by
      intro D hd v hD
      obtain ⟨_,p,hp,hs⟩ := hz D hd
      obtain ⟨_,hx,hy⟩ := (hw i h).2 p hp
      have hm' := hs hD
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm'
      rcases hm' with rfl | rfl | rfl
      · exact (hw _ h).1.2.1
      · exact (hw _ hx).1.2.1
      · exact (hw _ hy).1.2.1
    exact le_trans (Nat.add_le_add_right (triple_bound f i (d.fan i) d.w hi hc maxw hz) _)
      (hw i h).1.2.2

end PaperSeven
