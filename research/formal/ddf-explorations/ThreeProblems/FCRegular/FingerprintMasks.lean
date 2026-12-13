import FCRegular.Fingerprint
import FCRegular.TriMasks

/-! Computing the rooted block-incidence color from an ordinary nine-point mask row. -/

namespace ThreeProblems.FCRegular.Fingerprint

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity
open ThreeProblems.FCSearch ThreeProblems.FCSearch.Augment ThreeProblems.FCExact.Catalogue
open ThreeProblems.FCDual ThreeProblems.FCRegular.Triangle

set_option maxHeartbeats 2800000

def rawTag (s : List ℕ) (i j u : ℕ) :=
  mix (2*(9*rawDegree s i u+rawPair s i u j)+(if u=j then 1 else 0))

def rawWeight (s : List ℕ) (i j m : ℕ) :=
  mix (∑ u : Fin 10, if m.testBit u then rawTag s i j u else 0)

def rawKey (s : List ℕ) (i j : Fin 9) :=
  (mix (1024+rawDegree s i j) + (∑ u : Fin 10, rawTag s i j u) +
    (s.map (fun m => if m.testBit i then 0 else rawWeight s i j m)).sum +
    2*(modulus-mix 0))%modulus

private theorem tag_masks (s : List ℕ) (hd : s.Nodup) (hs : ∀ a ∈ s, a < 512)
    (i j : Fin 9) (u : Fin 10) :
    tag (trim (unpack 10 s) i.castSucc) j.castSucc u = rawTag s i j u := by
  simp only [tag,rawTag,raw_degree _ _ _ hd hs,raw_pair _ _ _ _ hd hs,Fin.ext_iff,Fin.val_castSucc]

private theorem weight_masks (s : List ℕ) (hd : s.Nodup) (hs : ∀ a ∈ s, a < 512)
    (i j : Fin 9) (m : ℕ) : weight (trim (unpack 10 s) i.castSucc) j.castSucc (maskSet 10 m) =
      rawWeight s i j m := by
  unfold weight rawWeight
  congr 1
  change (∑ u ∈ Finset.univ.filter _, _) = _
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro u _
  simp only [tag_masks _ hd hs]

private theorem sum_list (s : List ℕ) (f : Finset (Fin 10) → ℕ) (hd : s.Nodup)
    (hs : ∀ a ∈ s, a < 512) :
    (∑ a ∈ unpack 10 s, f a) = (s.map fun m => f (maskSet 10 m)).sum := by
  induction s with
  | nil => simp
  | cons a s ih =>
    obtain ⟨ha,hnd⟩ := List.nodup_cons.mp hd
    have hs' (u) (hu : u ∈ s) := hs u (List.mem_cons_of_mem _ hu)
    have hnot : maskSet 10 a ∉ unpack 10 s := by
      intro hm
      obtain ⟨t,ht,eq⟩ := mem_maskFamily.mp hm
      have hx := hs a List.mem_cons_self
      have hy := hs' t ht
      have he := (maskSet_bijective 10).injective
        (a₁ := (⟨t,by omega⟩ : Fin (2^10))) (a₂ := (⟨a,by omega⟩ : Fin (2^10))) eq
      have equal : t = a := congrArg Fin.val he
      exact ha (equal ▸ ht)
    simp [unpack_cons,Finset.sum_insert hnot,ih hnd hs']

theorem key_masks (s : List ℕ) (hd : s.Nodup) (hs : ∀ a ∈ s, a < 512) (i j : Fin 9) :
    key (trim (unpack 10 s) i.castSucc) j.castSucc = rawKey s i j := by
  have hw :
      (∑ a ∈ trim (unpack 10 s) i.castSucc, weight (trim (unpack 10 s) i.castSucc) j.castSucc a) =
      (s.map (fun m => if m.testBit i then 0 else rawWeight s i j m)).sum := by
    let f := weight (trim (unpack 10 s) i.castSucc) j.castSucc
    change (∑ a ∈ (unpack 10 s).filter (i.castSucc ∉ ·), f a) = _
    rw [Finset.sum_filter,sum_list _ _ hd hs]
    congr 1
    apply List.map_congr_left
    intro m _
    cases hm : m.testBit i <;> simp [hm,f,weight_masks _ hd hs]
  simp only [key,rawKey,raw_degree _ _ _ hd hs,Fin.val_castSucc,tag_masks _ hd hs,hw]

#print axioms key_masks

end ThreeProblems.FCRegular.Fingerprint
