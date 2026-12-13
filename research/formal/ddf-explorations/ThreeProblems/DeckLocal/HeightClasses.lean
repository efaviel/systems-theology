import DeckLocal.HeightNine

/-! Repeated vertices of one degree class are allowed when the comparison on
each unresolved ordered class pair is constant. A polynomial then recovers
the common comparison by counting all edges in that class pair. -/

namespace DeckLocal.Height

open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped BigOperators

variable {n k d : ℕ}

def UniformClasses (r : Fin n → Fin n → Prop) [DecidableRel r] : Prop :=
  ∀ v ∈ unresolved r,∀ w ∈ unresolved r,key r v=key r w → (r v.1 v.2 ↔ r w.1 w.2)

noncomputable def unresolvedKeys (r : Fin n → Fin n → Prop) [DecidableRel r] :=
  (unresolved r).image (key r)

theorem class_pair_iff_or_fixed (A B : BoundedCausalSet (Fin n))
    [DecidableRel A.before] [DecidableRel B.before] (e : Equiv.Perm (Fin n))
    (matchLabel : ∀ x,label B.before (e x)=label A.before x) (constant : UniformClasses A.before)
    (v : Fin n × Fin n) (hv : v ∈ unresolved A.before) (cuts : Fin d → Cut)
    (mom : edgeMoment A.before cuts=edgeMoment B.before cuts)
    (nonzero : weight cuts (key A.before v).1 (key A.before v).2≠0)
    (others : ∀ w ∈ unresolved A.before,key A.before w ≠ key A.before v →
      weight cuts (key A.before w).1 (key A.before w).2=0 ∨ (B.before (e w.1) (e w.2) ↔ A.before w.1 w.2)) :
    B.before (e v.1) (e v.2) ↔ A.before v.1 v.2 := by
  classical
  let C := Finset.univ.filter fun w => w ∈ unresolved A.before ∧ key A.before w=key A.before v
  let inc (w : Fin n × Fin n) : ℤ :=
    (if A.before w.1 w.2 then 1 else 0) - (if B.before (e w.1) (e w.2) then 1 else 0)
  let value (w : Fin n × Fin n) := weight cuts (key A.before w).1 (key A.before w).2
  have delta (w : Fin n × Fin n) : difference A.before B.before e cuts w=inc w * value w := by
    by_cases a : A.before w.1 w.2 <;> by_cases b : B.before (e w.1) (e w.2) <;>
      simp [difference,inc,value,key,a,b]
  have eq : (∑ w ∈ C,inc w)*value v = ∑ w,difference A.before B.before e cuts w := by
    rw [Finset.sum_mul]
    unfold C
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro w _
    by_cases same : w ∈ unresolved A.before ∧ key A.before w=key A.before v
    · rw [ite_eq_left same,delta]
      change inc w * weight cuts (key A.before v).1 (key A.before v).2 =
        inc w * weight cuts (key A.before w).1 (key A.before w).2
      rw [same.2]
    · rw [ite_eq_right same]
      by_cases hw : w∈unresolved A.before
      · rcases others w hw (fun h => same ⟨hw,h⟩) with z | eqn
        · have zero : value w=0 := z
          simp [delta,zero]
        · simp [difference,eqn]
      · have fixed := known_iff A.irrefl A.trans B.irrefl B.trans e matchLabel
          w.1 w.2 (fun h => hw ((mem_unresolved _).2 h))
        simp [difference,fixed]
  have total : (∑ w ∈ C,inc w)=0 := by
    have z := eq.trans (difference_sum e matchLabel cuts mom)
    exact (mul_eq_zero.mp z).resolve_right nonzero
  have contains : v∈C := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv,rfl⟩
  have same (w : Fin n × Fin n) (hw : w∈C) : A.before w.1 w.2 ↔ A.before v.1 v.2 := by
    have prop := (Finset.mem_filter.mp hw).2
    exact constant w prop.1 v hv prop.2
  have zero : inc v=0 := by
    by_cases a : A.before v.1 v.2
    · apply (Finset.sum_eq_zero_iff_of_nonneg (s:=C) (f:=inc) ?_).mp total v contains
      intro w hw
      have aw := (same w hw).mpr a
      by_cases b : B.before (e w.1) (e w.2) <;> simp [inc,aw,b]
    · apply (Finset.sum_eq_zero_iff_of_nonpos (s:=C) (f:=inc) ?_).mp total v contains
      intro w hw
      have aw : ¬ A.before w.1 w.2 := fun h => a ((same w hw).mp h)
      by_cases b : B.before (e w.1) (e w.2) <;> simp [inc,aw,b]
  by_cases a : A.before v.1 v.2 <;> by_cases b : B.before (e v.1) (e v.2) <;>
    simp_all [inc]

theorem class_pair_iff (A B : BoundedCausalSet (Fin n))
    [DecidableRel A.before] [DecidableRel B.before] (e : Equiv.Perm (Fin n))
    (matchLabel : ∀ x,label B.before (e x)=label A.before x) (constant : UniformClasses A.before)
    (v : Fin n × Fin n) (hv : v ∈ unresolved A.before) (cuts : Fin d → Cut)
    (mom : edgeMoment A.before cuts=edgeMoment B.before cuts)
    (nonzero : weight cuts (key A.before v).1 (key A.before v).2≠0)
    (others : ∀ w ∈ unresolved A.before,key A.before w ≠ key A.before v →
      weight cuts (key A.before w).1 (key A.before w).2=0) :
    B.before (e v.1) (e v.2) ↔ A.before v.1 v.2 :=
  class_pair_iff_or_fixed A B e matchLabel constant v hv cuts mom nonzero
    (fun w hw neq => Or.inl (others w hw neq))

theorem reconstruct_class_cuts (A B : BoundedCausalSet (Fin n))
    [DecidableRel A.before] [DecidableRel B.before]
    (profile : degreeProfile A.before=degreeProfile B.before) (mom : MomentData A.before B.before k)
    (constant : UniformClasses A.before)
    (separates : ∀ t ∈ unresolvedKeys A.before,∃ d,d+2≤k ∧ ∃ cuts : Fin d → Cut,
      weight cuts t.1 t.2 ≠ 0 ∧ ∀ u ∈ unresolvedKeys A.before,u≠t → weight cuts u.1 u.2=0) :
    Nonempty (A.before ≃r B.before) := by
  classical
  obtain ⟨e,matchLabel⟩ := match_labels profile
  refine ⟨⟨e,fun {x y} => ?_⟩⟩
  by_cases ha : (x,y)∈unresolved A.before
  · obtain ⟨d,hd,cuts,atPair,others⟩ := separates _ (Finset.mem_image_of_mem _ ha)
    exact class_pair_iff A B e matchLabel constant (x,y) ha cuts (mom d hd cuts) atPair
      (fun w hw => others _ (Finset.mem_image_of_mem _ hw))
  · exact known_iff A.irrefl A.trans B.irrefl B.trans e matchLabel x y
      (fun h => ha ((mem_unresolved _).2 h))

/-- Interpolation costs one degree per other class pair, independently of multiplicities. -/
theorem cuts_for_finite_keys (S : Finset (Degree × Degree)) (t : Degree × Degree) (ht : t∈S) :
    ∃ d,d+1=S.card ∧ ∃ cuts : Fin d → Cut,
      weight cuts t.1 t.2 ≠ 0 ∧ ∀ u ∈ S,u ≠ t → weight cuts u.1 u.2=0 := by
  classical
  let rest := S.erase t
  let enum : Fin rest.card ≃ {u // u∈rest} := (Fintype.equivFinOfCardEq (by simp)).symm
  have sep (u : Degree × Degree) (hu : u∈rest) :
      ∃ c : Cut,c.eval t.1 t.2 ≠ 0 ∧ c.eval u.1 u.2=0 :=
    affine_separates _ _ _ _ (Finset.mem_erase.mp hu).1.symm
  let cuts (i : Fin rest.card) := Classical.choose (sep (enum i).val (enum i).property)
  have spec (i : Fin rest.card) := Classical.choose_spec (sep (enum i).val (enum i).property)
  refine ⟨rest.card,Finset.card_erase_add_one ht,cuts,
    Finset.prod_ne_zero_iff.mpr (fun i _ => (spec i).1),?_⟩
  intro u hu hne
  have mem : u∈rest := Finset.mem_erase.mpr ⟨hne,hu⟩
  obtain ⟨i,hi⟩ := enum.surjective ⟨u,mem⟩
  have ident : (enum i).val=u := congrArg Subtype.val hi
  have zero : (cuts i).eval (enum i).val.1 (enum i).val.2 = 0 := (spec i).2
  rw [ident] at zero
  exact Finset.prod_eq_zero (Finset.mem_univ i) zero

theorem iso_of_nine_and_few_classes (A B : BoundedCausalSet (Fin n))
    [DecidableRel A.before] [DecidableRel B.before] (hn : 9≤n)
    (five : SameFiveInvariants A B) (deck : SameDeck A.before B.before 9)
    (constant : UniformClasses A.before) (count : (unresolvedKeys A.before).card≤8) :
    Nonempty (A.before ≃r B.before) := by
  apply reconstruct_class_cuts A B five.2.2.2.1 (momentData_of_sameDeck deck hn (by omega)) constant
  intro t ht
  obtain ⟨d,hd,cuts,h₁,h₂⟩ := cuts_for_finite_keys _ t ht
  exact ⟨d,by omega,cuts,h₁,h₂⟩

#print axioms iso_of_nine_and_few_classes

end DeckLocal.Height
