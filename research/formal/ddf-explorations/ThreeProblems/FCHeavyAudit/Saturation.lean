import FCHeavyAudit.HeavyTriples

/-! An error bound for all robust four-generator patterns by saturating a test. -/
namespace FCHeavyAudit.Saturation
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open Sunflower Finset

variable {α : Type} [DecidableEq α]

private def step (F : Family α) (s : Finset α) := F ∪ F.image (· ∪ s)
private def stableAt (F : Family α) (s : Finset α) := ∀ u∈F, u∪s∈F
private theorem in_step {F : Family α} {s v : Finset α} :
    v∈step F s ↔ v∈F ∨ ∃ u∈F, u∪s=v := by simp [step]
private theorem incl (F : Family α) (s : Finset α) : F⊆step F s := subset_union_left

private theorem step_uc {F : Family α} (uc : UC F) (s : Finset α) : UC (step F s) := by
  intro u hu v hv
  rcases in_step.mp hu with h | ⟨a,ha,rfl⟩ <;> rcases in_step.mp hv with g | ⟨b,hb,rfl⟩
  · exact in_step.mpr (Or.inl (uc _ h _ g))
  · exact in_step.mpr (Or.inr ⟨u∪b,uc _ h _ hb,by ac_rfl⟩)
  · exact in_step.mpr (Or.inr ⟨a∪v,uc _ ha _ g,by ac_rfl⟩)
  · exact in_step.mpr (Or.inr ⟨a∪b,uc _ ha _ hb,by simp [union_left_comm,union_comm]⟩)

private theorem step_at (F : Family α) (s : Finset α) : stableAt (step F s) s := by
  intro v hv
  rcases in_step.mp hv with h | ⟨u,hu,rfl⟩
  · exact in_step.mpr (Or.inr ⟨v,h,rfl⟩)
  · simpa [union_assoc] using hv

private theorem persist {F : Family α} {s : Finset α} (h : stableAt F s) (t : Finset α) :
    stableAt (step F t) s := by
  intro v hv
  rcases in_step.mp hv with old | ⟨u,hu,rfl⟩
  · exact in_step.mpr (Or.inl (h _ old))
  · exact in_step.mpr (Or.inr ⟨u∪s,h _ hu,by ac_rfl⟩)

private theorem growth (B F : Family α) (s : Finset α) :
    (step F s \ B).card ≤ 2*(F\B).card+(defect B s).card := by
  let T := F\B
  let fx (u : Finset α) := u∪s
  have contained : step F s \ B ⊆ (T ∪ T.image fx) ∪ (defect B s).image fx := by
    intro v hv
    obtain ⟨hf,hn⟩ := mem_sdiff.mp hv
    rcases in_step.mp hf with old | ⟨u,hu,rfl⟩
    · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨old,hn⟩))
    · by_cases hs : u∈B
      · exact mem_union_right _ (mem_image_of_mem fx (mem_filter.mpr ⟨hs,hn⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_image_of_mem fx (mem_sdiff.mpr ⟨hu,hs⟩)))
  have a := (card_le_card contained).trans (card_union_le _ _)
  have b := card_union_le T (T.image fx)
  have c := card_image_le (s:=T) (f:=fx)
  have d := card_image_le (s:=defect B s) (f:=fx)
  change _ ≤ 2*T.card+(defect B s).card
  omega

private theorem ordered {β : Type} [DecidableEq β] {A : Finset β} (h : A.card=4) (f : β→ℕ) :
    ∃ a b c d, A={a,b,c,d} ∧ (∑ i ∈ A, f i)=f a+f b+f c+f d ∧
      f a ≤ f b ∧ f b ≤ f c ∧ f c ≤ f d := by
  obtain ⟨a,ha,mina⟩ := exists_min_image A f (card_pos.mp (by omega))
  let S := A.erase a
  have hS : S.card=3 := by simp [S,card_erase_of_mem ha,h]
  obtain ⟨b,hb,minb⟩ := exists_min_image S f (card_pos.mp (by omega))
  let T := S.erase b
  have hT : T.card=2 := by simp [T,card_erase_of_mem hb,hS]
  obtain ⟨c,hc,minc⟩ := exists_min_image T f (card_pos.mp (by omega))
  let U := T.erase c
  have hU : U.card=1 := by simp [U,card_erase_of_mem hc,hT]
  obtain ⟨d,hd⟩ := card_eq_one.mp hU
  have hdU : d∈U := hd.symm ▸ mem_singleton_self d
  have eA : insert a S=A := insert_erase ha
  have eS : insert b T=S := insert_erase hb
  have eT : insert c U=T := insert_erase hc
  refine ⟨a,b,c,d,?_,?_,mina b (mem_of_mem_erase hb),minb c (mem_of_mem_erase hc),minc d (mem_of_mem_erase hdU)⟩
  · rw [← eA,← eS,← eT,hd]
  · have wA := sum_erase_add A f ha
    have wS := sum_erase_add S f hb
    have wT := sum_erase_add T f hc
    change (∑ i ∈ S, f i)+f a=_ at wA
    change (∑ i ∈ T, f i)+f b=_ at wS
    change (∑ i ∈ U, f i)+f c=_ at wT
    rw [hd,sum_singleton] at wT
    omega

/-- Any union-closed family can be saturated under four generators with
at most fifteen fourths as many additions as there were failed extensions. -/
theorem four_saturation {A B : Family α} (nA : A.card=4) (uc : UC B) :
    ∃ F : Family α, B⊆F ∧ StableTest A F ∧
      4*(F\B).card ≤ 15*∑ E ∈ A, (defect B E).card := by
  obtain ⟨a,b,c,d,eA,s,hab,hbc,hcd⟩ := ordered nA (fun k => (defect B k).card)
  let f₁ := step B a
  let f₂ := step f₁ b
  let f₃ := step f₂ c
  let f₄ := step f₃ d
  have b₁ : B⊆f₁ := incl _ _
  have b₂ : B⊆f₂ := b₁.trans (incl _ _)
  have b₃ : B⊆f₃ := b₂.trans (incl _ _)
  refine ⟨f₄,b₃.trans (incl _ _),⟨step_uc (step_uc (step_uc (step_uc uc a) b) c) d,?_⟩,?_⟩
  · intro u hu E hE
    rw [eA] at hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with h | h | h | h <;> subst E
    · exact persist (persist (persist (step_at B a) b) c) d u hu
    · exact persist (persist (step_at f₁ b) c) d u hu
    · exact persist (step_at f₂ c) d u hu
    · exact step_at f₃ d u hu
  · have g₁ := growth B B a
    have g₂ := growth B f₁ b
    have g₃ := growth B f₂ c
    have g₄ := growth B f₃ d
    simp only [Finset.sdiff_self,card_empty,mul_zero,zero_add] at g₁
    change (f₁\B).card ≤ _ at g₁
    change (f₂\B).card ≤ 2*(f₁\B).card+_ at g₂
    change (f₃\B).card ≤ 2*(f₂\B).card+_ at g₃
    change (f₄\B).card ≤ 2*(f₃\B).card+_ at g₄
    omega

private theorem loss {B F : Family α} (sub : B⊆F) (E : Finset α) :
    (high B E).card ≤ (high F E).card+(F\B).card := by
  have good : ((high B E).filter fun u => u\E∉F) ⊆ high F E := by
    intro u hu
    obtain ⟨hh,hn⟩ := mem_filter.mp hu
    obtain ⟨hh,_⟩ := mem_filter.mp hh
    obtain ⟨hub,he⟩ := mem_filter.mp hh
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨sub hub,he⟩,hn⟩
  have paid : ((high B E).filter fun u => u\E∈F).card ≤ (F\B).card := by
    apply card_le_card_of_injOn (fun u => u\E)
    · intro u hu
      obtain ⟨hh,hin⟩ := mem_filter.mp hu
      exact mem_sdiff.mpr ⟨hin,(mem_filter.mp hh).2⟩
    · intro u hu v hv eq
      have inside (w : Finset α) (hw : w∈(high B E).filter fun u => u\E∈F) : E⊆w :=
        (mem_filter.mp (mem_filter.mp (mem_filter.mp hw).1).1).2
      simpa [sdiff_union_of_subset (inside _ hu),sdiff_union_of_subset (inside _ hv)] using
        congrArg (fun w : Finset α => w ∪ E) eq
  have h := (high B E).card_filter_add_card_filter_not (fun u => u\E∈F)
  have other := card_le_card good
  omega

private theorem row_rise {B F : Family α} (sub : B⊆F) (x : α) :
    frequencyRow F x ≤ frequencyRow B x + ((F\B).card : ℤ) := by
  let value (u : Finset α) : ℤ := if x∈u then 1 else -1
  have sep := sum_sdiff sub (f:=value)
  have cap := sum_le_sum (s:=F\B) (f:=value) (g:=fun _ => (1:ℤ)) (fun u _ => by
    dsimp [value]
    split <;> decide)
  simp only [sum_const,nsmul_eq_mul,mul_one] at cap
  change (∑ u ∈ F, value u) ≤ (∑ u ∈ B, value u) + _
  omega

variable [Fintype α]

/-- The full-row stable inequality for a four-generator pattern extends
to all union-closed tests at cost 15(W+4δ)/4 per failed extension. -/
theorem local_budget {A : Family α} {w : α → ℝ} {margin : ℝ} (nA : A.card=4)
    (hw : ∀ x, 0 ≤ w x) (hm : 0 ≤ margin)
    (rob : ∀ C, StableTest A C → margin*(∑ E ∈ A, ((high C E).card : ℝ)) ≤
      ∑ x, w x*(frequencyRow C x : ℝ)) (B : Family α) (uc : UC B) :
    margin*(∑ E ∈ A, ((high B E).card : ℝ)) ≤ (∑ x, w x*(frequencyRow B x : ℝ)) +
      (15/4)*(4*margin + ∑ x, w x) * ∑ E ∈ A, ((defect B E).card : ℝ) := by
  obtain ⟨F,sub,st,cap⟩ := four_saturation nA uc
  have lc := sum_le_sum (s:=A) fun E _ => loss sub E
  simp [sum_add_distrib,nA] at lc
  have upper : (∑ E ∈ A, ((high B E).card : ℝ)) ≤
      (∑ E ∈ A, ((high F E).card : ℝ)) + 4*((F\B).card : ℝ) := by exact_mod_cast lc
  have rise (x : α) : w x*(frequencyRow F x : ℝ) ≤
      w x*((frequencyRow B x : ℝ)+((F\B).card : ℝ)) := by
    apply mul_le_mul_of_nonneg_left _ (hw x)
    exact_mod_cast row_rise sub x
  have total := sum_le_sum (s:=univ) fun x _ => rise x
  simp only [mul_add,sum_add_distrib,← sum_mul] at total
  have cc : 4*((F\B).card : ℝ) ≤ 15*∑ E ∈ A, ((defect B E).card : ℝ) := by exact_mod_cast cap
  have pos : 0 ≤ 4*margin + ∑ x, w x := add_nonneg (by positivity) (sum_nonneg fun x _ => hw x)
  have p := mul_le_mul_of_nonneg_left cc pos
  nlinarith only [p,mul_le_mul_of_nonneg_left upper hm,rob F st,total]

/-- If the generators pairwise intersect, a newly saturated member meets
every generator. It cannot fill a missing lower endpoint. -/
theorem intersecting_budget {A : Family α} {w : α → ℝ} {margin : ℝ} (nA : A.card=4)
    (hit : ∀ E ∈ A, ∀ g ∈ A, ¬Disjoint g E)
    (hw : ∀ x, 0 ≤ w x) (hm : 0 ≤ margin)
    (rob : ∀ C, StableTest A C → margin*(∑ E ∈ A, ((high C E).card : ℝ)) ≤
      ∑ x, w x*(frequencyRow C x : ℝ)) (B : Family α) (uc : UC B) :
    margin*(∑ E ∈ A, ((high B E).card : ℝ)) ≤ (∑ x, w x*(frequencyRow B x : ℝ)) +
      (15/4)*(∑ x, w x) * ∑ E ∈ A, ((defect B E).card : ℝ) := by
  classical
  obtain ⟨F,sub,st,cap⟩ := four_saturation nA uc
  let T := F.filter fun v => v∈B ∨ ∃ g∈A, g⊆v
  have old : B⊆T := fun _ h => mem_filter.mpr ⟨sub h,Or.inl h⟩
  have stable : StableTest A T := by
    constructor
    · intro u hu v hv
      obtain ⟨uF,h₁⟩ := mem_filter.mp hu
      obtain ⟨vF,h₂⟩ := mem_filter.mp hv
      refine mem_filter.mpr ⟨st.1 _ uF _ vF,?_⟩
      rcases h₁ with ub | ⟨g,hg,inc⟩
      · rcases h₂ with vb | ⟨g,hg,inc⟩
        · exact Or.inl (uc _ ub _ vb)
        · exact Or.inr ⟨g,hg,inc.trans subset_union_right⟩
      · exact Or.inr ⟨g,hg,inc.trans subset_union_left⟩
    · intro u hu g hg
      exact mem_filter.mpr ⟨st.2 _ (mem_filter.mp hu).1 _ hg,Or.inr ⟨g,hg,subset_union_right⟩⟩
  have retain (E : Finset α) (he : E∈A) : high B E ⊆ high T E := by
    intro u h
    obtain ⟨lo,hn⟩ := mem_filter.mp h
    obtain ⟨ub,yes⟩ := mem_filter.mp lo
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨old ub,yes⟩,?_⟩
    intro bad
    obtain hold | ⟨g,hg,inside⟩ := (mem_filter.mp bad).2
    · exact hn hold
    · exact hit E he g hg (disjoint_left.mpr fun x hx => (mem_sdiff.mp (inside hx)).2)
  have compare (E : Finset α) (he : E ∈ A) : ((high B E).card : ℝ) ≤ (high T E).card := by
    exact_mod_cast card_le_card (retain E he)
  have upper := sum_le_sum (s:=A) compare
  have each (x : α) : w x*(frequencyRow T x : ℝ) ≤
      w x*((frequencyRow B x : ℝ)+((T\B).card : ℝ)) := by
    apply mul_le_mul_of_nonneg_left _ (hw x)
    exact_mod_cast row_rise old x
  have total := sum_le_sum (s:=univ) fun x _ => each x
  simp only [mul_add,sum_add_distrib,← sum_mul] at total
  have small : (T\B).card ≤ (F\B).card := card_le_card fun u hu =>
    mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp hu).1).1,(mem_sdiff.mp hu).2⟩
  have c' : 4*(T\B).card ≤ 15*∑ E ∈ A, (defect B E).card :=
    (Nat.mul_le_mul_left _ small).trans cap
  have cc : 4*((T\B).card : ℝ) ≤ 15*∑ E ∈ A, ((defect B E).card : ℝ) := by exact_mod_cast c'
  have pos : 0 ≤ ∑ x, w x := sum_nonneg fun x _ => hw x
  nlinarith only [mul_le_mul_of_nonneg_left cc pos,mul_le_mul_of_nonneg_left upper hm,rob T stable,total]

end FCHeavyAudit.Saturation

#print axioms FCHeavyAudit.Saturation.local_budget
