import PairRecovery

namespace Paper7Threshold.Pairs

noncomputable section
variable {n m : ℕ} {w v : Weight n} {G : Blocks n}
set_option maxHeartbeats 1400000

def avoid (w : Weight n) (D : Labels n) := ∑ s, if Disjoint s D then w s else 0

theorem omitTwo (w : Weight n) (x y : Fin n) :
    avoid w {x,y} = (∑ s, w s) - degree w x - degree w y + pair w x y := by
  unfold avoid degree pair
  rw [←Finset.sum_sub_distrib,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro s _
  by_cases a : x ∈ s <;> by_cases b : y ∈ s <;>
    simp [Finset.disjoint_insert_right,Finset.disjoint_singleton_right,a,b]

theorem avoidEq (hw : Valid w) (hv : Valid v) (same : Same w v)
    {D : Labels n} (c : D.card ≤ 2) : avoid w D = avoid v D := by
  have cases : D.card = 0 ∨ D.card = 1 ∨ D.card = 2 := by omega
  rcases cases with h|h|h
  · rw [Finset.card_eq_zero.mp h]
    simpa [avoid] using totalEq hw hv same
  · obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp h
    have one (u : Weight n) : avoid u {x} = (∑ s, u s) - degree u x := by
      unfold avoid degree
      rw [←Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ => by
        by_cases a : x ∈ s <;> simp [Finset.disjoint_singleton_right,a]
    rw [one,one,totalEq hw hv same,degreeEq hw hv same]
  · obtain ⟨x,y,ne,rfl⟩ := Finset.card_eq_two.mp h
    rw [omitTwo,omitTwo,totalEq hw hv same,degreeEq hw hv same,degreeEq hw hv same,same x y ne]

theorem small (S : Labels n) (size : S.card ≤ 6) (sub : ∀ s ∈ G, s ⊆ S) : Recovers G := by
  intro w v hw hv inside same
  have sw : ∀ s, w s ≠ 0 → s ⊆ S := fun s nz => sub s (inside s nz)
  have sv : ∀ s, v s ≠ 0 → s ⊆ S := by
    intro s nz x hx
    by_contra out
    have zero : degree w x = 0 := by
      apply Finset.sum_eq_zero
      intro t _
      by_cases h : w t = 0
      · simp [h]
      · simp [show x ∉ t from fun k => out (sw t h k)]
    have high : v s ≤ degree v x := by
      have single := Finset.single_le_sum
        (f := fun t => if x ∈ t then v t else 0)
        (fun t _ => by split <;> first | exact le_rfl | exact (hv t).1) (Finset.mem_univ s)
      simpa [degree,hx] using single
    rw [←degreeEq hw hv same,zero] at high
    exact nz (le_antisymm high (hv s).1)
  funext s
  by_cases h : w s ≠ 0 ∨ v s ≠ 0
  · obtain ⟨c,inc⟩ : s.card = 4 ∧ s ⊆ S := by
      rcases h with k|k
      · exact ⟨(hw s).2 k,sw s k⟩
      · exact ⟨(hv s).2 k,sv s k⟩
    have read (u : Weight n) (hu : Valid u) (su : ∀ t, u t ≠ 0 → t ⊆ S) :
        avoid u (S \ s) = u s := by
      unfold avoid
      rw [Finset.sum_eq_single_of_mem s (Finset.mem_univ _)]
      · have dis : Disjoint s (S \ s) :=
          Finset.disjoint_left.mpr fun _ i j => (Finset.mem_sdiff.mp j).2 i
        simp [dis]
      · intro t _ ne
        by_cases d : Disjoint t (S \ s)
        · rw [ite_eq_left d]
          by_contra nz
          have sub' : t ⊆ s := by
            intro i hi
            by_contra out
            exact Finset.disjoint_left.mp d hi (Finset.mem_sdiff.mpr ⟨su t nz hi,out⟩)
          exact ne (Finset.eq_of_subset_of_card_le sub' (by rw [(hu t).2 nz,c]))
        · simp [d]
    rw [←read w hw sw,←read v hv sv]
    apply avoidEq hw hv same
    rw [Finset.card_sdiff_of_subset inc]
    omega
  · push Not at h
    rw [h.1,h.2]

theorem commonPair {a b : Fin n} (ne : a ≠ b)
    (common : ∀ s ∈ G, a ∈ s ∧ b ∈ s) : Recovers G := by
  induction G using Finset.strongInductionOn with
  | _ G ih =>
    by_cases ex : ∃ s ∈ G, ∃ x ∈ s, x ≠ a ∧ x ≠ b
    · obtain ⟨s,hs,x,hx,xa,xb⟩ := ex
      let H := G.filter fun t => x ∉ t
      have ss : H ⊂ G := by
        refine ⟨Finset.filter_subset _ _,?_⟩
        intro inc
        exact (Finset.mem_filter.mp (inc hs)).2 hx
      have rr : Recovers H := ih H ss fun t ht => common t (Finset.mem_filter.mp ht).1
      refine peel (x := x) (T := {x,a,b}) (by simp) ?_ ?_ ?_ rr
      · simp [xa,xb,ne]
      · intro t ht xt
        obtain ⟨a',b'⟩ := common t ht
        exact Finset.insert_subset xt (Finset.insert_subset a' (Finset.singleton_subset_iff.mpr b'))
      · exact fun _ ht nx => Finset.mem_filter.mpr ⟨ht,nx⟩
    · apply small ({a,b} : Labels n) (by simp [ne])
      intro s hs x hx
      by_contra out
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at out
      exact ex ⟨s,hs,x,hx,out⟩

/-- Structural certificates can be transported along arbitrary label injections. -/
inductive Certificate {n : ℕ} : Blocks n → Prop
  | base {G : Blocks n} (S : Labels n) (size : S.card ≤ 6) (sub : ∀ s ∈ G, s ⊆ S) : Certificate G
  | fixed {G : Blocks n} {a b : Fin n} (ne : a ≠ b) (both : ∀ s ∈ G, a ∈ s ∧ b ∈ s) : Certificate G
  | step {G H : Blocks n} {x : Fin n} {T : Labels n} (hx : x ∈ T) (c : T.card = 3)
      (front : ∀ s ∈ G, x ∈ s → T ⊆ s) (tail : ∀ s ∈ G, x ∉ s → s ∈ H)
      (rest : Certificate H) : Certificate G

theorem recover (h : Certificate G) : Recovers G := by
  induction h with
  | base S c sub => exact small S c sub
  | fixed ne both => exact commonPair ne both
  | step hx c front tail _ ih => exact peel hx c front tail ih

def send (e : Fin n ↪ Fin m) : Labels n ↪ Labels m :=
  ⟨Finset.map e, Finset.map_injective e⟩

theorem mapped (h : Certificate G) (e : Fin n ↪ Fin m) : Certificate (G.map (send e)) := by
  induction h with
  | base S c sub =>
    apply Certificate.base (S.map e) (by rw [Finset.card_map]; exact c)
    intro s hs
    obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hs
    exact Finset.map_subset_map.mpr (sub z hz)
  | @fixed G a b ne both =>
    apply Certificate.fixed (a := e a) (b := e b) (fun h => ne (e.injective h))
    intro s hs
    obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hs
    exact ⟨(Finset.mem_map' e).mpr (both z hz).1,(Finset.mem_map' e).mpr (both z hz).2⟩
  | @step G H x T hx c front tail _ ih =>
    refine Certificate.step (x := e x) (T := T.map e) ((Finset.mem_map' e).mpr hx)
      (by rw [Finset.card_map,c]) ?_ ?_ ih
    · intro s hs hit
      obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hs
      exact Finset.map_subset_map.mpr (front z hz ((Finset.mem_map' e).mp hit))
    · intro s hs miss
      obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hs
      exact (Finset.mem_map' _).mpr (tail z hz fun h => miss ((Finset.mem_map' e).mpr h))

def pairCount (G : Blocks n) (x y : Fin n) : ℕ :=
  (G.filter fun s => x ∈ s ∧ y ∈ s).card

def indicator (G : Blocks n) : Weight n := fun s => if s ∈ G then 1 else 0

theorem indicatorPair (G : Blocks n) (x y : Fin n) :
    pair (indicator G) x y = (pairCount G x y : ℝ) := by
  calc
    _ = ∑ _s ∈ G.filter (fun s => x ∈ s ∧ y ∈ s), (1:ℝ) := by
      rw [Finset.sum_filter,←Finset.sum_ite_mem_eq G]
      refine Finset.sum_congr rfl ?_
      intro s _
      by_cases h : s ∈ G <;> simp [indicator,h]
    _ = _ := by simp [pairCount]

theorem simple {A B : Blocks n} (h : Certificate G) (sub : A ⊆ G)
    (ua : ∀ s ∈ A, s.card = 4) (ub : ∀ s ∈ B, s.card = 4)
    (same : ∀ x y, x ≠ y → pairCount A x y = pairCount B x y) : A = B := by
  have valid (F : Blocks n) (u : ∀ s ∈ F, s.card = 4) : Valid (indicator F) := by
    intro s
    by_cases hs : s ∈ F <;> simp [indicator,hs]
    exact u s hs
  have inc : Inside (indicator A) G := by
    intro s nz
    by_contra out
    exact nz (by simp [indicator,show s ∉ A from fun h => out (sub h)])
  have eq := recover h _ _ (valid A ua) (valid B ub) inc (by
    intro x y ne
    rw [indicatorPair,indicatorPair,same x y ne])
  ext s
  have e := congrFun eq s
  by_cases a : s ∈ A <;> by_cases b : s ∈ B <;> simp [indicator,a,b] at e ⊢

#print axioms small
#print axioms commonPair
#print axioms mapped
#print axioms recover
#print axioms simple

end
end Paper7Threshold.Pairs
