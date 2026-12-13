import FCExact.CardSAT

/-! A satisfying marked assignment satisfies the cardinality counters. -/

namespace ThreeProblems.FCExact.CardSAT

set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

@[simp] theorem holds_nil {a : Nat → Bool} : ¬Holds a [] := by simp [Holds]

@[simp] theorem holds_cons {a : Nat → Bool} {v : Literal} {c : RawClause} :
    Holds a (v::c) ↔ a v.1=v.2 ∨ Holds a c := by simp [Holds]

@[simp] theorem holds_append {a : Nat → Bool} {p q : RawClause} :
    Holds a (p++q) ↔ Holds a p ∨ Holds a q := by simp [Holds,exists_or]

private theorem gates_valid (test : LitTest) (a : Nat → Bool) (g i j : Nat)
    (full : ∀ i<35, test 0 i=true) (hi : i<35) (hj : 0<j) (hj' : j<8) :
    ∀ c∈gates test g i j, Holds (assignment test a) c := by
  let v := assignment test a
  have here : v (counter g i j)=decide (j≤count test a g i) := on_counter _ _ _ (by omega) hj'
  have next : v (counter g (i+1) j)=decide (j≤count test a g (i+1)) := on_counter _ _ _ (by omega) hj'
  have low : v (counter g i (j-1))=decide (j-1≤count test a g i) := on_counter _ _ _ (by omega) (by omega)
  have atom : v i = a i := on_atom _ _ hi
  have inc := count_succ test a g i
  have monotone : count test a g i ≤ count test a g (i+1) := by rw [inc]; omega
  have step : count test a g (i+1) ≤ count test a g i + 1 := by
    split at inc <;> omega
  intro c member
  change Holds v c
  simp only [gates,List.mem_append,List.mem_singleton] at member
  rcases member with (rfl|mid)|endings
  · by_cases yes : test g i
    · cases hx : a i <;> simp [yes,hx] at inc <;> simp [yes,here,next,atom,hx] <;> omega
    · simp [yes] at inc
      simp [yes,here,next,inc]
  · split at mid
    · simp only [List.mem_singleton] at mid
      subst c
      simp [low,next]
      omega
    · contradiction
  · split at endings
    · next hg =>
      simp only [List.mem_cons,List.mem_singleton] at endings
      rcases endings with rfl|rfl
      · simp [here,next]
        omega
      · have active : test g i = true := hg ▸ full i hi
        by_cases pos : 1<j
        · cases hx : a i <;> simp [active,hx] at inc <;> simp [pos,low,next,atom,hx] <;> omega
        · cases hx : a i <;> simp [active,hx] at inc <;> simp [pos,next,atom,hx] <;> omega
    · contradiction

theorem group_valid (test : LitTest) (a : Nat → Bool) (g low : Nat)
    (full : ∀ i<35, test 0 i=true) (small : levels low g<8)
    (enough : low≤count test a g 35) (exactly : g=0 → count test a g 35=low) :
    ∀ c∈group test g low, Holds (assignment test a) c := by
  intro c hc
  simp only [group,List.mem_append] at hc
  rcases hc with ((first|mid)|terminal)|upper
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp first
    have hlt := List.mem_range.mp hj
    simp [on_counter test a g (by decide : 0<64) (show j+1<8 by omega),count]
  · obtain ⟨i,hi,cases'⟩ := List.mem_flatMap.mp mid
    obtain ⟨j,hj,hc⟩ := List.mem_flatMap.mp cases'
    apply gates_valid test a g i (j+1) full (List.mem_range.mp hi) (by omega) _ _ hc
    have := List.mem_range.mp hj
    omega
  · split at terminal
    · contradiction
    · simp only [List.mem_singleton] at terminal
      subst c
      have hh : low<8 := by unfold levels at small; split at small <;> omega
      simp [on_counter test a g (by decide : 35<64) hh,enough]
  · split at upper
    · next hz =>
      simp only [List.mem_singleton] at upper
      subst c
      simp [on_counter test a g (by decide : 35<64) small,levels,hz,exactly hz]
    · contradiction

theorem impossible (test : LitTest) (threshold : Nat → Nat) (positions keys : List Nat)
    (proof : Array Std.Tactic.BVDecide.LRAT.IntAction)
    (valid : Std.Tactic.BVDecide.LRAT.check proof (cnf (raw test threshold positions keys)))
    (a : Nat → Bool) (full : ∀ i<35, test 0 i=true)
    (small : ∀ g<8, levels (threshold g) g<8)
    (enough : ∀ g<8, threshold g ≤ count test a g 35)
    (exactly : count test a 0 35 = threshold 0)
    (forbidden : ∀ k∈keys, ∃ i<35, k.testBit i=true ∧ a i=false) : False := by
  have ok : ∀ c∈raw test threshold positions keys, Holds (assignment test a) c := by
    intro c hc
    rcases List.mem_append.mp hc with h|h
    · obtain ⟨i,_,found⟩ := List.mem_filterMap.mp h
      have member : c∈body test threshold := by
        simpa using Array.mem_of_getElem? found
      obtain ⟨g,hg,hc⟩ := List.mem_flatMap.mp member
      have hl := List.mem_range.mp hg
      exact group_valid test a g _ full (small g hl) (enough g hl) (fun e => e ▸ exactly) _ hc
    · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
      obtain ⟨i,hi,bit,off⟩ := forbidden k hk
      exact ⟨(i,false),List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨List.mem_range.mpr hi,bit⟩,rfl⟩,
        (on_atom _ _ hi).trans off⟩
  have banned := Std.Tactic.BVDecide.LRAT.check_sound _ _ valid (assignment test a)
  exact Bool.noConfusion ((satisfied ok).symm.trans banned)

#print axioms impossible

end ThreeProblems.FCExact.CardSAT

