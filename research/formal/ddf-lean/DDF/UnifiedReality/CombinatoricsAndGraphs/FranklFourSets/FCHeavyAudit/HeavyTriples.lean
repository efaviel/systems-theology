import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCAsym.SingletonOrdering
import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCAsym.Quadratic

/-! Counting endpoint charges with explicit errors for failed generator extensions. -/

namespace FCHeavyAudit
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open Sunflower Finset

variable {α : Type} [DecidableEq α]

abbrev UC (B : Family α) := ∀ u ∈ B, ∀ v ∈ B, u ∪ v ∈ B

def defect (B : Family α) (E : Finset α) : Family α := B.filter fun u => u ∪ E ∉ B

def missed (B : Family α) (c p : Finset α) := (low B p).filter fun u => u ∪ (c ∪ p) ∉ B

private def hits (B : Family α) (c p : Finset α) :=
  (low B p).filter fun u => u ∪ (c ∪ p) ∈ B

private theorem reunite {u v p q : Finset α} (he : u ∪ p = v ∪ q) (hd : Disjoint p q) :
    u ∪ v = u ∪ p := by
  ext x
  have hx : x ∈ p → x ∉ q := fun h => disjoint_left.mp hd h
  have hm := Finset.ext_iff.mp he x
  simp only [mem_union] at hm ⊢
  tauto

theorem perturbed_exact {B P : Family α} {c : Finset α}
    (uc : UC B) (hs : ∀ p ∈ P, Disjoint p c)
    (hd : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint p q) :
    ∑ p ∈ P, (low B p).card ≤ (high B c).card * (2^c.card-1) +
      ∑ p ∈ P, (missed B c p).card := by
  let f : (Σ _ : Finset α, Finset α) → Finset α × Finset α :=
    fun z => (z.2 ∪ (c ∪ z.1), z.2 ∩ c)
  have bound : (P.sigma (hits B c)).card ≤ (high B c ×ˢ c.powerset.erase c).card := by
    apply card_le_card_of_injOn f
    · rintro ⟨p,u⟩ hu
      simp only [mem_coe,mem_sigma,hits,low,mem_filter] at hu
      obtain ⟨hp, ⟨⟨hu,_⟩,hmiss⟩,hf⟩ := hu
      have hpc := hs p hp
      simp only [mem_coe,f,mem_product,high,mem_filter,mem_erase,mem_powerset]
      refine ⟨⟨⟨hf, subset_union_left.trans subset_union_right⟩,?_⟩,?_,inter_subset_right⟩
      · intro h
        have e : u ∪ ((u ∪ (c ∪ p)) \ c) = u ∪ p := by
          ext x
          have hx : x ∈ p → x ∉ c := fun h => disjoint_left.mp hpc h
          simp only [mem_union,mem_sdiff]
          tauto
        exact hmiss (e ▸ uc _ hu _ h)
      · intro h
        rw [← union_assoc,union_eq_left.mpr (inter_eq_right.mp h)] at hf
        exact hmiss hf
    · rintro ⟨p,u⟩ hu ⟨q,v⟩ hv he
      simp only [mem_coe,mem_sigma,hits,low,mem_filter] at hu hv
      obtain ⟨hp,⟨⟨hub,hup⟩,hmiss⟩,_⟩ := hu
      obtain ⟨hq,⟨⟨hvb,hvq⟩,_⟩,_⟩ := hv
      simp only [f,Prod.mk.injEq] at he
      have heq : u ∪ p = v ∪ q := by
        rw [← restore u (hs p hp), ← restore v (hs q hq), he.1, he.2]
      have hpq : p=q := by
        by_contra hn
        exact hmiss (reunite heq (hd p hp q hq hn) ▸ uc _ hub _ hvb)
      subst q
      have huv := (union_left_inj hup.symm hvq.symm).mp heq
      rw [huv]
  rw [card_sigma,card_product,card_erase_of_mem (mem_powerset.mpr (Subset.refl c)),card_powerset] at bound
  have split (p : Finset α) : (low B p).card = (hits B c p).card+(missed B c p).card :=
    ((low B p).card_filter_add_card_filter_not (fun u => u ∪ (c ∪ p) ∈ B)).symm
  rw [sum_congr rfl (fun p _ => split p),sum_add_distrib]
  omega

theorem perturbed {B P : Family α} {c : Finset α}
    (uc : UC B) (hs : ∀ p ∈ P, Disjoint p c)
    (hd : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint p q) :
    ∑ p ∈ P, (low B p).card ≤ (high B c).card*(2^c.card-1)+
      ∑ p ∈ P, (defect B (c∪p)).card := by
  apply (perturbed_exact uc hs hd).trans
  apply Nat.add_le_add_left
  apply sum_le_sum
  intro p _
  apply card_le_card
  intro u hu
  obtain ⟨hm,hn⟩ := mem_filter.mp hu
  exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hm).1).1,hn⟩

theorem reversed {B P : Family α} {c : Finset α} {d : ℕ} (uc : UC B)
    (hs : ∀ p ∈ P, Disjoint p c) (hc : ∀ p ∈ P, p.card=d) :
    P.card * (low B c).card ≤ (∑ p ∈ P, (high B p).card)*(2^d-1) +
      ∑ p ∈ P, (defect B (c ∪ p)).card := by
  have each (p : Finset α) (hp : p ∈ P) :
      (low B c).card ≤ (high B p).card*(2^d-1)+(defect B (c ∪ p)).card := by
    have h := @perturbed α _ B {c} p uc (by simpa using (hs p hp).symm) (by simp)
    simpa [hc p hp,union_comm p c] using h
  have H := sum_le_sum each
  simpa [sum_add_distrib,← sum_mul] using H

theorem high_union (B : Family α) {c p : Finset α} (hpc : Disjoint p c) :
    (high B (c ∪ p)).card ≤ (high B c).card+(high B p).card := by
  let S := high B (c ∪ p)
  have h₁ : (S.filter fun u => u \ c ∉ B) ⊆ high B c := by
    intro u hu
    obtain ⟨h,hn⟩ := mem_filter.mp hu
    obtain ⟨h',h''⟩ := mem_filter.mp h
    obtain ⟨hub,hsub⟩ := mem_filter.mp h'
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hub,subset_union_left.trans hsub⟩,hn⟩
  have h₂ : (S.filter fun u => u \ c ∈ B).card ≤ (high B p).card := by
    apply card_le_card_of_injOn (fun u => u \ c)
    · intro u hu
      obtain ⟨h,hin⟩ := mem_filter.mp hu
      obtain ⟨h',hmiss⟩ := mem_filter.mp h
      obtain ⟨_,hsub⟩ := mem_filter.mp h'
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨hin,?_⟩,?_⟩
      · intro x hx
        exact mem_sdiff.mpr ⟨hsub (mem_union_right _ hx),disjoint_left.mp hpc hx⟩
      · simpa [Finset.sdiff_union_distrib, Finset.sdiff_sdiff_left'] using hmiss
    · intro u hu v hv eq
      have incl (w : Finset α) (hw : w ∈ S.filter fun u => u \ c ∈ B) : c⊆w :=
        subset_union_left.trans (mem_filter.mp (mem_filter.mp (mem_filter.mp hw).1).1).2
      simpa [sdiff_union_of_subset (incl u hu),sdiff_union_of_subset (incl v hv)] using
        congrArg (fun w : Finset α => w ∪ c) eq
  have e := S.card_filter_add_card_filter_not (fun u => u \ c ∈ B)
  exact Nat.le_trans (by omega : S.card ≤ (S.filter fun u => u \ c ∉ B).card +
    (S.filter fun u => u \ c ∈ B).card) (Nat.add_le_add (card_le_card h₁) h₂)

end FCHeavyAudit


/-! Transporting a triple defect into the singleton boundary of its leaves. -/

namespace FCHeavyAudit
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open Sunflower Finset

variable {α : Type} [DecidableEq α] [Fintype α]

theorem single_row (B : Family α) (x : α) :
    frequencyRow B x = ((high B {x}).card : ℤ)-(low B {x}).card := by
  have h₁ : (high B {x}).card = (FCAsym.singletonHigh B x).card := by
    refine card_bij' (fun u _ => u.erase x) (fun u _ => insert x u) ?_ ?_ ?_ ?_
    · intro u hu
      obtain ⟨h,hn⟩ := mem_filter.mp hu
      obtain ⟨hub,hx⟩ := mem_filter.mp h
      have hk : x ∈ u := singleton_subset_iff.mp hx
      exact mem_filter.mpr ⟨mem_univ _,notMem_erase _ _,by simpa [sdiff_singleton_eq_erase] using hn,
        by simpa [insert_erase hk] using hub⟩
    · intro u hu
      obtain ⟨_,hx,hn,hm⟩ := mem_filter.mp hu
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hm,by simp⟩,by simpa [sdiff_singleton_eq_erase,hx] using hn⟩
    · intro u hu
      exact insert_erase (singleton_subset_iff.mp (mem_filter.mp (mem_filter.mp hu).1).2)
    · intro u hu
      exact erase_insert (mem_filter.mp hu).2.1
  have h₂ : low B {x} = FCAsym.singletonLow B x := by
    ext u
    simp [low, FCAsym.singletonLow, union_singleton, and_assoc]
  rw [FCAsym.singleton_row, h₁, h₂]

private theorem defect_leaf {G B : Family α} {c : Finset α} {x : α}
    (st : StableTest G B) (hx : x ∉ c) (hg : insert x c ∈ G) :
    (defect B c).card ≤ (high B {x}).card*(2^c.card-1) := by
  let f (u : Finset α) := (insert x (u ∪ c),u ∩ c)
  have bound : (defect B c).card ≤ (high B {x} ×ˢ c.powerset.erase c).card := by
    apply card_le_card_of_injOn f
    · intro u hu
      obtain ⟨hub,hn⟩ := mem_filter.mp hu
      have hf : insert x (u ∪ c) ∈ B := by simpa [union_insert] using st.2 u hub _ hg
      have hxu : x ∉ u := fun h => hn ((insert_eq_of_mem (mem_union_left c h)) ▸ hf)
      apply mem_product.mpr
      refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hf,by simp [f]⟩,?_⟩,
        mem_erase.mpr ⟨?_,mem_powerset.mpr inter_subset_right⟩⟩
      · simpa [f,sdiff_singleton_eq_erase,hxu,hx] using hn
      · intro hi
        exact hn ((union_eq_left.mpr (inter_eq_right.mp hi)).symm ▸ hub)
    · intro u hu v hv eq
      have nox (u : Finset α) (hu : u ∈ defect B c) : x ∉ u := by
        obtain ⟨hub,hn⟩ := mem_filter.mp hu
        intro hu
        apply hn
        simpa [union_insert,insert_eq_of_mem (mem_union_left c hu)] using st.2 u hub _ hg
      have he := congrArg (fun p : Finset α × Finset α => (p.1.erase x \ c) ∪ p.2) eq
      simpa [f,nox u hu,nox v hv,hx] using he
  simpa [card_product,card_erase_of_mem (mem_powerset.mpr (Subset.refl c))] using bound

omit [Fintype α] in
theorem leaf_low {G B : Family α} (st : StableTest G B) (c : Finset α) (hc : c.card=3)
    (s : Finset α) (hs : ∀ x ∈ s, x ∉ c ∧ insert x c ∈ G) :
    (∑ x ∈ s, (low B {x}).card) ≤ (high B c).card*7 := by
  let singles : Family α := s.image (fun x => {x})
  have dis : ∀ p ∈ singles, Disjoint p c := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    simpa using (hs x hx).1
  have apart : ∀ p ∈ singles, ∀ r ∈ singles, p ≠ r → Disjoint p r := by
    intro p hp r hr h
    obtain ⟨x,_,rfl⟩ := mem_image.mp hp
    obtain ⟨y,_,rfl⟩ := mem_image.mp hr
    simpa using h
  have inj : Set.InjOn (fun x : α => ({x} : Finset α)) (↑s : Set α) :=
    fun _ _ _ _ h => singleton_inj.mp h
  have ok : ∀ p ∈ singles, defect B (c ∪ p) = ∅ := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    apply eq_empty_iff_forall_notMem.mpr
    intro u h
    obtain ⟨hub,hn⟩ := mem_filter.mp h
    exact hn (st.2 u hub _ (by simpa [union_singleton] using (hs x hx).2))
  have hL := perturbed st.1 dis apart
  rw [sum_congr rfl (fun p hp => congrArg card (ok p hp)),card_empty,sum_const_zero,add_zero] at hL
  dsimp only [singles] at hL
  rw [sum_image inj] at hL
  simpa [hc] using hL

/-- The integer estimate holds for each single stable test, with its signed
leaf-frequency sum. Leaves belonging to different triples can overlap. -/
theorem outer {G B : Family α} (st : StableTest G B) (c : Finset α) (hc : c.card=3)
    (s : Finset α) (hs : ∀ x ∈ s, x ∉ c ∧ insert x c ∈ G) (q : ℕ) (hq : q ≤ s.card) :
    (q : ℤ)*(defect B c).card ≤ 49*(high B c).card + 7*∑ x ∈ s, frequencyRow B x := by
  have l := leaf_low st c hc s hs
  have h := sum_le_sum (s := s) (fun x hx => defect_leaf st (hs x hx).1 (hs x hx).2)
  have y : q*(defect B c).card ≤ (∑ x ∈ s,(high B {x}).card)*7 :=
    (Nat.mul_le_mul_right _ hq).trans (by simpa [hc,← sum_mul] using h)
  have e₁ : (∑ x ∈ s, ((low B {x}).card : ℤ)) ≤ (high B c).card*7 := by exact_mod_cast l
  have e₂ : (q : ℤ)*(defect B c).card ≤ (∑ x ∈ s, ((high B {x}).card : ℤ))*7 := by exact_mod_cast y
  simp_rw [single_row, sum_sub_distrib]
  omega

end FCHeavyAudit


/-! Integer row inequalities for both four-petal triple patterns. -/

namespace FCHeavyAudit
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open Sunflower Finset

variable {α : Type} [DecidableEq α] [Fintype α]

def patternRow (a b : ℤ) (B : Family α) (c : Finset α) (P : Family α) :=
  a*(∑ x ∈ c, frequencyRow B x) + b*∑ p ∈ P, ∑ x ∈ p, frequencyRow B x

private theorem little (B : Family α) (s : Finset α) (h : s.card=1 ∨ s.card=2) :
    (∑ x ∈ s, frequencyRow B x) = s.card*(((high B s).card : ℤ)-(low B s).card) := by
  rcases h with h | h
  · obtain ⟨x,rfl⟩ := card_eq_one.mp h
    simp [single_row]
  · simpa [h] using pair_total B h

/-- Singleton core with four pair petals. Every failed extension is paid
at most twenty-one times after the row inequality is cleared of denominators. -/
theorem robust {B P : Family α} {c : Finset α} (uc : UC B)
    (np : P.card=4) (hs : ∀ p ∈ P, Disjoint p c)
    (hd : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint p q) (h : c.card=1 ∨ c.card=2)
    (hsize : ∀ p ∈ P, p.card = 3-c.card) :
    (∑ p ∈ P, ((high B (c ∪ p)).card : ℤ)) ≤
      (if c.card=1 then 4*patternRow 5 2 B c P else 2*patternRow 7 4 B c P) +
      (if c.card=1 then 21 else 15) * ∑ p ∈ P, ((defect B (c ∪ p)).card : ℤ) := by
  have h₁ := perturbed uc hs hd
  have h₂ := reversed uc hs hsize
  have h₃ := sum_le_sum (s := P) fun p hp => high_union B (hs p hp)
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,np] at h₃ h₂
  have h₁z : (∑ p ∈ P, ((low B p).card : ℤ)) ≤
      (high B c).card * ((2^c.card-1 : ℕ) : ℤ) + ∑ p ∈ P, ((defect B (c ∪ p)).card : ℤ) := by
    exact_mod_cast h₁
  have h₂z : 4*((low B c).card : ℤ) ≤ (∑ p ∈ P, ((high B p).card : ℤ))*
      ((2^(3-c.card)-1 : ℕ) : ℤ) + ∑ p ∈ P, ((defect B (c ∪ p)).card : ℤ) := by
    exact_mod_cast h₂
  have h₃z : (∑ p ∈ P, ((high B (c ∪ p)).card : ℤ)) ≤ 4*(high B c).card +
      ∑ p ∈ P, ((high B p).card : ℤ) := by exact_mod_cast h₃
  have petals : (∑ p ∈ P, ∑ x ∈ p, frequencyRow B x) =
      ((3-c.card : ℕ) : ℤ) * ((∑ p ∈ P, ((high B p).card : ℤ))-
       ∑ p ∈ P, ((low B p).card : ℤ)) := by
    rw [mul_sub,mul_sum,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro p hp
    have hp' := hsize p hp
    rw [little B p (by omega),hp',mul_sub]
  simp only [patternRow, little B c h, petals]
  rcases h with h | h <;> norm_num [h] at h₁z h₂z ⊢ <;> omega

end FCHeavyAudit


/-! Promotion of both heavy-triple sunflower patterns to Frankl completeness. -/

namespace FCHeavyAudit
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open Sunflower Finset

variable {α : Type} [DecidableEq α] [Fintype α]

private def bump (s : Finset α) (x : α) : ℕ := if x∈s then 1 else 0
private def dot (w : α → ℕ) (r : α → ℤ) := ∑ x, (w x : ℤ)*r x
private theorem dot_one (s : Finset α) (r : α → ℤ) : dot (bump s) r = ∑ x ∈ s, r x := by
  simp [dot,bump,ite_mul]
omit [DecidableEq α] in
private theorem dot_add (u v : α → ℕ) (r : α → ℤ) :
    dot (fun x => u x+v x) r = dot u r + dot v r := by
  simp [dot,add_mul,sum_add_distrib]
omit [DecidableEq α] in
private theorem dot_scale (k : ℕ) (w : α → ℕ) (r : α → ℤ) :
    dot (fun x => k*w x) r = k*dot w r := by
  simp [dot,mul_assoc,mul_sum]
omit [DecidableEq α] in
private theorem dot_each {β : Type} (P : Finset β) (v : β → α → ℕ) (r : α → ℤ) :
    dot (fun x => ∑ p ∈ P, v p x) r = ∑ p ∈ P, dot (v p) r := by
  unfold dot
  simp_rw [Nat.cast_sum,sum_mul]
  rw [sum_comm]

def fanThreshold (c : Finset α) := if c.card=1 then 1029 else 735

theorem certify_fan {G P : Family α} {c : Finset α} (hc : c.card=1 ∨ c.card=2)
    (valid : ∀ B, StableTest G B → 0 ≤ (if c.card=1 then 28*patternRow 5 2 B c P
      else 14*patternRow 7 4 B c P) + ∑ p ∈ P, ∑ x ∈ FCAsym.leafSet G (c∪p), frequencyRow B x) :
    ¬PoonenNonFC G := by
  let leaf (p : Finset α) := FCAsym.leafSet G (c∪p)
  let d : ℕ := if c.card=1 then 28 else 14
  let a : ℕ := if c.card=1 then 5 else 7
  let b : ℕ := if c.card=1 then 2 else 4
  let w (x : α) : ℕ := d*(a*bump c x+b*∑ p ∈ P, bump p x) + ∑ p ∈ P, bump (leaf p) x
  intro hn
  apply hn
  refine ⟨fun x => (w x : ℝ),fun _ => Nat.cast_nonneg _,?_,?_⟩
  · obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0<c.card)
    refine ⟨x, Nat.cast_pos.mpr ?_⟩
    dsimp only [w,bump]
    rcases hc with h | h <;> simp [d,a,h,hx]
  · intro B stable
    have score : dot w (frequencyRow B) = d*patternRow a b B c P +
        ∑ p ∈ P, ∑ x ∈ leaf p, frequencyRow B x := by
      unfold w
      rw [dot_add,dot_scale,dot_add,dot_scale,dot_one,dot_scale,dot_each,dot_each]
      simp only [dot_one,patternRow]
    have good : 0 ≤ dot w (frequencyRow B) := by
      rw [score]
      have H := valid B stable
      rcases hc with h | h <;> simpa [h,leaf,d,a,b] using H
    change 0 ≤ ∑ x, (w x : ℝ)*(frequencyRow B x : ℝ)
    unfold dot at good
    exact_mod_cast good

/-- Four disjoint pairs about a singleton of triple codegree at least 1,029,
or four distinct singleton petals about a pair of codegree at least 735,
force Frankl completeness in any ambient family. The codegree condition
is applied separately to every triple made of the core and a petal. -/
theorem heavy_fan_FC {G P : Family α} {c : Finset α}
    (np : P.card=4) (hs : ∀ p ∈ P, Disjoint p c)
    (hd : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint p q) (hc : c.card=1 ∨ c.card=2)
    (hsize : ∀ p ∈ P, p.card = 3-c.card)
    (hdeg : ∀ p ∈ P, fanThreshold c ≤ (FCAsym.leafSet G (c∪p)).card) :
    ¬PoonenNonFC G := by
  apply certify_fan hc
  intro B stable
  let leaf (p : Finset α) := FCAsym.leafSet G (c∪p)
  have one := robust stable.1 np hs hd hc hsize
  have outer_by_p (p : Finset α) (hp : p∈P) :
      ((fanThreshold c : ℕ) : ℤ)*(defect B (c∪p)).card ≤
        49*(high B (c∪p)).card + 7*∑ x ∈ leaf p, frequencyRow B x := by
    apply outer stable (c∪p) ?_ (leaf p) (fun x hx => (mem_filter.mp hx).2)
      (fanThreshold c) (hdeg p hp)
    rw [card_union_of_disjoint (hs p hp).symm,hsize p hp]
    omega
  have two := sum_le_sum outer_by_p
  simp only [sum_add_distrib,← mul_sum] at two
  rcases hc with h | h <;> norm_num [h,fanThreshold] at one two ⊢ <;> dsimp only [leaf] at two <;> linarith

end FCHeavyAudit

namespace FCHeavyAudit
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open Finset FCAsym

variable {α : Type} [DecidableEq α] [Fintype α]

def NoFans (H : Family α) : Prop :=
  ∀ (c : Finset α) (P : Family α), P.card=4 → (∀ p ∈ P, Disjoint p c) →
    (∀ p ∈ P, ∀ q ∈ P, p≠q → Disjoint p q) → (c.card=1 ∨ c.card=2) →
    (∀ p ∈ P, p.card=3-c.card) → (∀ p ∈ P, c∪p∈H) → False

omit [Fintype α] in
theorem degree_of_no_fans {H : Family α} (ht : ∀ e ∈ H, e.card=3)
    (bad : NoFans H) (x₀ : α) : deg H x₀ ≤12 := by
  have bound (x : α) : Bounded (link H x) 3 := by
    intro Q hQ apart
    by_contra! many
    obtain ⟨P,sub,nP⟩ := exists_subset_card_eq (show 4≤Q.card by omega)
    have inlink (p : Finset α) (hp : p ∈ P) := mem_link.mp (hQ (sub hp))
    exact bad {x} P nP (fun p hp => by simpa using (inlink p hp).1)
      (fun p hp q hq => apart p (sub hp) q (sub hq)) (Or.inl (by simp))
      (fun p hp => by simpa using uniform_link (d:=2) ht x p (hQ (sub hp)))
      (fun p hp => by simpa using (inlink p hp).2)
  have maxdegree (x y : α) : deg (link H x) y ≤ 3 := by
    rw [← card_link]
    by_contra! many
    obtain ⟨P,sub,nP⟩ := exists_subset_card_eq (show 4 ≤ (link (link H x) y).card by omega)
    have inlink (p : Finset α) (hp : p ∈ P) := mem_link.mp (sub hp)
    have orig (p : Finset α) (hp : p ∈ P) := mem_link.mp (inlink p hp).2
    obtain ⟨p0,h0⟩ := card_pos.mp (by omega : 0<P.card)
    have hxy : x ≠ y := fun eq => (orig p0 h0).1 (eq ▸ mem_insert_self y p0)
    have hps (p : Finset α) (hp : p∈P) : p.card=1 :=
      uniform_link (d:=1) (uniform_link (d:=2) ht x) y p (sub hp)
    apply bad {x,y} P nP (fun p hp => by
      have hy := (inlink p hp).1
      have hx : x ∉ p := fun z => (orig p hp).1 (mem_insert_of_mem z)
      simp [hx,hy]) (fun p hp q hq hn => by
        obtain ⟨a,rfl⟩ := card_eq_one.mp (hps p hp)
        obtain ⟨b,rfl⟩ := card_eq_one.mp (hps q hq)
        simpa using hn)
      (Or.inr (by simp [hxy])) (fun p hp => by simpa [hxy] using hps p hp)
      (fun p hp => by simpa using (orig p hp).2)
  obtain ⟨S,hS,hcover⟩ := degree_capture (uniform_link (d:=2) ht x₀) (bound x₀)
  have lim := sum_le_sum (s:=S) (fun y _ => maxdegree x₀ y)
  simp only [sum_const,smul_eq_mul] at lim
  rw [← card_link]
  omega

theorem linear_of_no_fans {H : Family α} (ht : ∀ e ∈ H, e.card=3)
    (bad : NoFans H) : H.card ≤ 4*Fintype.card α := by
  have all := sum_le_sum (s:=univ) (fun x _ => degree_of_no_fans ht bad x)
  rw [degree_sum ht (fun e _ => subset_univ e)] at all
  simp only [sum_const,smul_eq_mul,card_univ] at all
  omega

theorem no_heavy_fans {G H : Family α} (nonfc : PoonenNonFC G)
    (rich : ∀ e ∈ H, 1029 ≤ (leafSet G e).card) : NoFans H := by
  intro c P np hs hd hc hsize sub
  apply heavy_fan_FC np hs hd hc hsize _ nonfc
  intro p hp
  have v := rich _ (sub p hp)
  rcases hc with h | h <;> simp [fanThreshold,h] <;> omega

/-- Each point belongs to at most twelve triples with at least 1,029 extensions. -/
theorem heavy_degree_twelve {G H : Family α} (nonfc : PoonenNonFC G)
    (ht : ∀ e ∈ H, e.card=3) (rich : ∀ e ∈ H, 1029 ≤ (leafSet G e).card) (x : α) :
    deg H x ≤12 := degree_of_no_fans ht (no_heavy_fans nonfc rich) x

/-- The number of triples with at least 1,029 extensions is at most four
times the number of ground points. No symmetry assumption is needed. -/
theorem linear_heavy {G H : Family α} (nonfc : PoonenNonFC G)
    (ht : ∀ e ∈ H, e.card=3) (rich : ∀ e ∈ H, 1029 ≤ (leafSet G e).card) :
    H.card ≤ 4*Fintype.card α := linear_of_no_fans ht (no_heavy_fans nonfc rich)

end FCHeavyAudit
