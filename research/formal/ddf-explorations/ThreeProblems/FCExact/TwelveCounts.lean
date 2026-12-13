import FCExact.TwelveSATData
import FCNineCover.Invariant

/-! Old and marked incidence counts for an eight-point minimum-degree augmentation. -/

namespace ThreeProblems.FCExact.Twelve

open ThreeProblems.FCDual ThreeProblems.FCExact.Catalogue ThreeProblems.FCSearch.Augment
open ThreeProblems.FCSeedEight ThreeProblems.FCNineCover
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity

set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

def chosenBits (L : List Nat) (i : Nat) := decide (i∈L)

private theorem pool_props : ∀ i : Fin 35, 128≤vertex pool i.val ∧ vertex pool i.val<256 ∧
    ∀ j : Fin 35, vertex pool i.val=vertex pool j.val → i=j := by decide +kernel

private theorem range_of {L : List Nat} (hl : L.Sublist (List.range 35)) {i : Nat} (hi : i∈L) :
    i<35 := List.mem_range.mp (hl.subset hi)

private theorem mark_nodup {L : List Nat} (hl : L.Sublist (List.range 35)) :
    (L.map (vertex pool)).Nodup := by
  apply (List.nodup_range.sublist hl).map_on
  intro i hi j hj eq
  exact congrArg Fin.val ((pool_props ⟨i,range_of hl hi⟩).2.2 ⟨j,range_of hl hj⟩ eq)

private theorem union_good {base L : List Nat} (b : Good 7 base) (hl : L.Sublist (List.range 35)) :
    Good 8 (base ++ L.map (vertex pool)) := by
  constructor
  · apply List.nodup_append'.mpr
    refine ⟨b.1,mark_nodup hl,?_⟩
    intro a ha hm
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
    have large := (pool_props ⟨i,range_of hl hi⟩).1
    exact (b.2 _ ha).not_ge large
  · intro a ha
    rcases List.mem_append.mp ha with ha|ha
    · exact (b.2 _ ha).trans (by decide)
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
      exact (pool_props ⟨i,range_of hl hi⟩).2.1

private theorem degree_of_good {as : List Nat} (good : Good 8 as) (v : Fin 8) :
    vertexDegree (unpack 8 as) v = degree as v.val := by
  let f := fun a : Nat => a.testBit v.val
  have hset : (unpack 8 as).filter (v∈·) = unpack 8 (as.filter f) := by
    ext a
    constructor
    · intro hm
      obtain ⟨h,mem⟩ := Finset.mem_filter.mp hm
      obtain ⟨b,hb,rfl⟩ := mem_maskFamily.mp h
      exact mem_maskFamily.mpr ⟨b,List.mem_filter.mpr ⟨hb,by simpa [f] using mem⟩,rfl⟩
    · intro hm
      obtain ⟨b,h,rfl⟩ := mem_maskFamily.mp hm
      obtain ⟨hb,hv⟩ := List.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨mem_maskFamily.mpr ⟨_,hb,rfl⟩,by simpa [f] using hv⟩
  have hf : Good 8 (as.filter f) := ⟨good.1.filter _,fun a ha => good.2 a (List.mem_filter.mp ha).1⟩
  exact hset.symm ▸ good_card hf

private theorem count_all (L : List Nat) (hl : L.Sublist (List.range 35)) (g : Nat) :
    CardSAT.count test (chosenBits L) g 35 = (L.filter (test g)).length := by
  have eq : (Finset.range 35).filter (fun i => test g i && chosenBits L i) =
      (L.filter (test g)).toFinset := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Bool.and_eq_true,
      chosenBits,decide_eq_true_eq,List.mem_toFinset,List.mem_filter]
    constructor
    · rintro ⟨_,h,m⟩
      exact ⟨m,h⟩
    · rintro ⟨m,h⟩
      exact ⟨range_of hl m,h,m⟩
  rw [CardSAT.count,eq,List.toFinset_card_of_nodup ((List.nodup_range.sublist hl).filter _)]

theorem counts {base L : List Nat} {H : Family (Fin 8)} {d : Nat}
    (b : Good 7 base) (total : base.length+d=12) (hL : L.Sublist (List.range 35))
    (hlen : L.length=d) (size : H.card=12) (lo : ∀ v, d≤vertexDegree H v)
    (old : ∀ q∈base, maskSet 8 q∈H)
    (marks : ∀ i∈L, maskSet 8 (vertex pool i)∈H) :
    (∀ g<8, lower d base g ≤ CardSAT.count test (chosenBits L) g 35) ∧
        CardSAT.count test (chosenBits L) 0 35 = lower d base 0 := by
  let all := base ++ L.map (vertex pool)
  have good : Good 8 all := union_good b hL
  have sub : unpack 8 all ⊆ H := by
    intro a ha
    obtain ⟨q,hq,rfl⟩ := mem_maskFamily.mp ha
    rcases List.mem_append.mp hq with h|h
    · exact old q h
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
      exact marks i hi
  have hcard : (unpack 8 all).card = H.card := by
    rw [good_card good,size]
    simpa [all,hlen] using total
  have familyEq := Finset.eq_of_subset_of_card_le sub hcard.ge
  have zero : CardSAT.count test (chosenBits L) 0 35 = lower d base 0 := by
    simp [count_all L hL,test,lower,hlen]
  refine ⟨?_,zero⟩
  intro g hg
  by_cases gz : g=0
  · subst g
    exact zero.ge
  · let v : Fin 8 := ⟨g-1,by omega⟩
    have needed := lo v
    rw [←familyEq,degree_of_good good] at needed
    have decomp : degree all v.val = degree base v.val + (L.filter (test g)).length := by
      simp [degree,all,List.filter_append,List.filter_map,test,gz,v]
    rw [decomp] at needed
    rw [count_all L hL g]
    simp only [lower,ite_eq_right gz]
    change d ≤ degree base (g-1) + (L.filter (test g)).length at needed
    omega

#print axioms counts

end ThreeProblems.FCExact.Twelve

