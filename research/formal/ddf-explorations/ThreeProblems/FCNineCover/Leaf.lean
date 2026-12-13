import FCNineCover.LeafBits
import FCNineCover.Degrees
import FCNineCover.NineData
import FCExact.EightData

/-! # Rejecting a pair completion through another eight-point deletion -/

namespace ThreeProblems.FCNineCover.Double

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity
open ThreeProblems.FCDual ThreeProblems.FCExact.Catalogue ThreeProblems.FCExact
open ThreeProblems.FCSearch.Augment ThreeProblems.FCDeletePair

set_option maxHeartbeats 4000000
set_option maxRecDepth 65536

def dropRow (a : List Nat) (v : Nat) : List Nat :=
  (a.filter (fun t => !t.testBit v)).map (fun t => eraseBit t v)

theorem drop_unpacked (a : List Nat) (v : Fin 9) (small : ∀ t∈a, t < 512) :
    unpack 8 (dropRow a v.val) = deleteVertexFamily v (unpack 9 a) := by
  ext s
  constructor
  · intro h
    obtain ⟨t,ht,rfl⟩ := mem_maskFamily.mp h
    obtain ⟨b,hm,rfl⟩ := List.mem_map.mp ht
    obtain ⟨hb,hv⟩ := List.mem_filter.mp hm
    apply Finset.mem_image.mpr
    refine ⟨maskSet 9 b,Finset.mem_filter.mpr ⟨mem_maskFamily.mpr ⟨b,hb,rfl⟩,?_⟩,
      (eraseBit_spec ⟨b,small b hb⟩ v).symm⟩
    simpa using hv
  · intro h
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨m,hm,rfl⟩ := mem_maskFamily.mp (Finset.mem_filter.mp hb).1
    apply mem_maskFamily.mpr
    refine ⟨_,List.mem_map.mpr ⟨m,List.mem_filter.mpr ⟨hm,?_⟩,rfl⟩,eraseBit_spec ⟨m,small m hm⟩ v⟩
    simpa using (Finset.mem_filter.mp hb).2

private theorem projected_bad (H : Family (Fin 9)) (v : Fin 9) (bad : HasDeficientExtension H) :
    HasDeficientExtension (deleteVertexFamily v H) := by
  have h := (subfamily_and_vertex_deletion_preserve_nonFC.2 v H).2.2
  exact (deficient_extension_iff_strict_separator _).2
    (h ((deficient_extension_iff_strict_separator _).1 bad))

def baseRows : Nat → Array (List Nat)
  | 9 => Eight.keep9
  | 10 => Eight.keep10
  | 11 => Eight.keep11
  | _ => #[]

private theorem weights8 : ∀ z : Fin 256, nineWeight z.val = 32^(maskSet 8 z.val).card := by
  decide +kernel

def spectrum8 : Invariant 8 := intersectionInvariant 8 nineWeight
  (fun a b _ hb => weights8 ⟨a &&& b,Nat.lt_of_le_of_lt Nat.and_le_right hb⟩)

def finger (mode : Bool) : Invariant 8 := if mode then spectrum8 else degreeInvariant 8

def four8 : Nat := 0x1011601161668011616681668688001161668166868801668688068808000

private theorem four8_ok : ∀ i : Fin 256, (if four8.testBit i.val then 1 else 0) =
    (if (maskSet 8 i.val).card=4 then 1 else 0 : Nat) := by decide +kernel

def rowGood (A : List Nat) : Bool :=
  decide A.Nodup && A.all (fun a => decide (a<256) && four8.testBit a)

private theorem good_uniform {A : List Nat} (h : rowGood A) : Good 8 A ∧ FourUniform (unpack 8 A) := by
  obtain ⟨nd,all⟩ := Bool.and_eq_true_iff.mp h
  have data (a : Nat) (ha : a∈A) := Bool.and_eq_true_iff.mp (List.all_eq_true.mp all a ha)
  refine ⟨⟨of_decide_eq_true nd,fun a ha => of_decide_eq_true (data a ha).1⟩,?_⟩
  intro b hb
  obtain ⟨a,ha,rfl⟩ := mem_maskFamily.mp hb
  have card := four8_ok ⟨a,of_decide_eq_true (data a ha).1⟩
  by_contra nope
  simp [nope,(data a ha).2] at card

def leaf (allow : Nat → Bool → Nat → Bool) (A : List Nat) (w : Nat) : Bool :=
  let v := w%8
  let mode := 8 ≤ w
  let B := dropRow A v
  let k := B.length
  decide (9≤k) && decide (k≤11) && rowGood B &&
    !allow k mode ((finger mode).value B)

theorem leaf_sound (allow : Nat → Bool → Nat → Bool)
    (seen : ∀ k, 9≤k → k≤11 → ∀ mode, ∀ A∈(baseRows k).toList,
      Good 8 A ∧ allow k mode ((finger mode).value A) = true)
    (cov : ∀ k, 9≤k → k≤11 → Covers 8 k (baseRows k).toList)
    (A : List Nat) (w : Nat) (small : ∀ a∈A, a<512) (h : leaf allow A w) :
    ¬HasDeficientExtension (unpack 9 A) := by
  intro bad
  have v : w%8<9 := by omega
  let B := dropRow A (w%8)
  obtain ⟨hk,absent⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨bounds,good⟩ := Bool.and_eq_true_iff.mp hk
  obtain ⟨lo,hi⟩ := Bool.and_eq_true_iff.mp bounds
  have hl : 9≤B.length := of_decide_eq_true lo
  have hu : B.length≤11 := of_decide_eq_true hi
  change rowGood B = true at good
  obtain ⟨ok,uf⟩ := good_uniform good
  have bd : HasDeficientExtension (unpack 8 B) := by
    rw [show unpack 8 B = deleteVertexFamily ⟨w%8,v⟩ (unpack 9 A) from drop_unpacked A ⟨w%8,v⟩ small]
    exact projected_bad _ _ bad
  obtain ⟨r,hr,matchrow⟩ := cov B.length hl hu (unpack 8 B) uf (good_card ok) bd
  have accept := seen B.length hl hu (decide (8≤w)) r hr
  have eqn := (finger (decide (8≤w))).agrees ok accept.1 matchrow
  change (! allow B.length _ ((finger _).value B))=true at absent
  rw [eqn,accept.2] at absent
  contradiction

end ThreeProblems.FCNineCover.Double
