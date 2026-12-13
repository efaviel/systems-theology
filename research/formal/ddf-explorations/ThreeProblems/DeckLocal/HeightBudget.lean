import DeckLocal.HeightPairs

/-! A finite reconstruction criterion with an explicit budget. Each competing
unresolved ordered pair costs one witness when its ordered degree label is distinct. -/

namespace DeckLocal.Height

open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants

variable {n k : ℕ}

def key (r : Fin n → Fin n → Prop) [DecidableRel r] (v : Fin n × Fin n) : Degree × Degree :=
  (label r v.1,label r v.2)

noncomputable def unresolved (r : Fin n → Fin n → Prop) [DecidableRel r] :
    Finset (Fin n × Fin n) := by
  classical
  exact Finset.univ.filter fun v => Ambiguous r v.1 v.2

@[simp] theorem mem_unresolved {r : Fin n → Fin n → Prop} [DecidableRel r] (v : Fin n × Fin n) :
    v ∈ unresolved r ↔ Ambiguous r v.1 v.2 := by classical simp [unresolved]

theorem affine_separates (p q a b : Degree) (ne : (p,q) ≠ (a,b)) :
    ∃ c : Cut,c.eval p q ≠ 0 ∧ c.eval a b=0 := by
  by_cases h₁ : p.1=a.1
  · by_cases h₂ : p.2=a.2
    · by_cases h₃ : q.1=b.1
      · have h₄ : q.2≠b.2 := fun h => ne (Prod.ext (Prod.ext h₁ h₂) (Prod.ext h₃ h))
        exact ⟨⟨-(b.2:ℤ),0,0,0,1⟩,by simp [Cut.eval] ; omega,by simp [Cut.eval]⟩
      · exact ⟨⟨-(b.1:ℤ),0,0,1,0⟩,by simp [Cut.eval] ; omega,by simp [Cut.eval]⟩
    · exact ⟨⟨-(a.2:ℤ),0,1,0,0⟩,by simp [Cut.eval] ; omega,by simp [Cut.eval]⟩
  · exact ⟨⟨-(a.1:ℤ),1,0,0,0⟩,by simp [Cut.eval] ; omega,by simp [Cut.eval]⟩

/-- Only the unresolved ordered pairs need distinct labels. Vertices in the forced
part of the order may have any multiplicity. -/
theorem reconstruct_few_pairs (A B : BoundedCausalSet (Fin n))
    [DecidableRel A.before] [DecidableRel B.before]
    (profile : degreeProfile A.before=degreeProfile B.before) (mom : MomentData A.before B.before k)
    (budget : (unresolved A.before).card+1≤k)
    (distinct : Set.InjOn (key A.before) ↑(unresolved A.before)) :
    Nonempty (A.before ≃r B.before) := by
  classical
  apply reconstruct_by_cuts A B profile mom
  intro x y ha
  have here : (x,y) ∈ unresolved A.before := (mem_unresolved _).2 ha
  let rest := (unresolved A.before).erase (x,y)
  have bound : rest.card+2 ≤ k := by
    have := Finset.card_erase_add_one here
    change ((unresolved A.before).erase (x,y)).card+2≤k
    omega
  let enum : Fin rest.card ≃ {v // v∈rest} := (Fintype.equivFinOfCardEq (by simp)).symm
  have sep (v : Fin n × Fin n) (hv : v∈rest) :
      ∃ c : Cut,c.eval (label A.before x) (label A.before y) ≠ 0 ∧
        c.eval (label A.before v.1) (label A.before v.2)=0 := by
    have h := Finset.mem_erase.mp hv
    exact affine_separates _ _ _ _ (fun eq => h.1 (distinct here h.2 eq).symm)
  let cuts (t : Fin rest.card) := Classical.choose (sep (enum t).val (enum t).property)
  have spec (t : Fin rest.card) := Classical.choose_spec (sep (enum t).val (enum t).property)
  refine ⟨rest.card,bound,cuts,Finset.prod_ne_zero_iff.mpr (fun t _ => (spec t).1),?_⟩
  intro i j hamb neq
  have mem : (i,j)∈rest := Finset.mem_erase.mpr ⟨neq,(mem_unresolved _).2 hamb⟩
  obtain ⟨t,ht⟩ := enum.surjective ⟨(i,j),mem⟩
  have ident : (enum t).val=(i,j) := congrArg Subtype.val ht
  have zero : (cuts t).eval (label A.before (enum t).val.1) (label A.before (enum t).val.2) = 0 := (spec t).2
  rw [ident] at zero
  exact Finset.prod_eq_zero (Finset.mem_univ t) zero

theorem key_injective_of_labels {r : Fin n → Fin n → Prop} [DecidableRel r]
    (unique : Function.Injective (label r)) : Function.Injective (key r) := by
  intro a b h
  exact Prod.ext (unique (congrArg Prod.fst h)) (unique (congrArg Prod.snd h))

#print axioms reconstruct_few_pairs

end DeckLocal.Height
