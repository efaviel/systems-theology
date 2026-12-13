import FCSearch.Rectangles
import FCNineCover.Sources

namespace ThreeProblems.FCSearch.Rectangles

open ThreeProblems.FCSearch.Colors ThreeProblems.FCSearch.Augment ThreeProblems.FCSearch.Hyper
open ThreeProblems.FCExact.Catalogue ThreeProblems.FCDual (maskFamily mem_maskFamily)
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

def select (pool : Array Nat) (bits : Nat) : List Nat :=
  ((List.range pool.size).filter bits.testBit).map (vertex pool)

def blocks (core : List Nat) (left right : Array Nat) (x y : Nat) : List Nat :=
  (core ++ select left x) ++ select right y

private theorem select_mono {a b : Nat} (pool : Array Nat) (small : subsetBits a b) :
    select pool a ⊆ select pool b := by
  intro s h
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  obtain ⟨bound,on⟩ := List.mem_filter.mp hi
  exact List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨bound,present_of_subset small on⟩,rfl⟩

theorem blocks_mono {core : List Nat} {left right : Array Nat} {a b x y : Nat}
    (lx : subsetBits a x) (ry : subsetBits b y) :
    unpack 9 (blocks core left right a b) ⊆ unpack 9 (blocks core left right x y) := by
  intro s h
  obtain ⟨m,hm,rfl⟩ := mem_maskFamily.mp h
  refine mem_maskFamily.mpr ⟨m,?_,rfl⟩
  simp only [blocks,List.mem_append] at hm ⊢
  rcases hm with (hc|hl)|hr
  · exact Or.inl (Or.inl hc)
  · exact Or.inl (Or.inr (select_mono left lx hl))
  · exact Or.inr (select_mono right ry hr)

structure Claim where
  box : Box
  pattern : List Nat
  reference : Nat
  perm : Nat

def claimOK (core : List Nat) (lp rp : Array Nat) (c : Claim) : Bool :=
  FCNineCover.sourceOK c.pattern c.reference && valid 9 c.perm &&
    matchesRow 9 c.perm (blocks core lp rp c.box.left (Fast.pack c.box.right)) c.pattern false

theorem claim_positive {core : List Nat} {lp rp : Array Nat} {c : Claim}
    (red7 : ∀ r ∈ FCExact.Seven.positive, ¬HasDeficientExtension (unpack 7 r))
    (red8 : ∀ r ∈ FCExact.Eight.positive, ¬HasDeficientExtension (unpack 8 r))
    (supp : ∀ r ∈ FCBulk.supplement, ¬HasDeficientExtension (unpack 8 r))
    (h : claimOK core lp rp c) :
    ¬HasDeficientExtension (unpack 9 (blocks core lp rp c.box.left (Fast.pack c.box.right))) := by
  obtain ⟨old,matchRow⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨pattern,perm⟩ := Bool.and_eq_true_iff.mp old
  intro bad
  exact FCNineCover.source_sound red7 red8 supp pattern
    (deficient_subset (matches_subset perm matchRow) (deficient_rename (permutation perm) bad))

theorem covered_positive {core : List Nat} {lp rp columns tails : Array Nat} {claims : Array Claim}
    {x guard j : Nat} {ids : List Nat} (cols : columnAt columns tails j)
    (valid : ∀ b ∈ claims.map Claim.box, boxOK columns b = true)
    (live : present guard j)
    (check : subsetBits guard (coveredBy (claims.map Claim.box) x ids))
    (positive : ∀ c ∈ claims, ¬HasDeficientExtension
      (unpack 9 (blocks core lp rp c.box.left (Fast.pack c.box.right)))) :
    ¬HasDeficientExtension (unpack 9 (blocks core lp rp x (vertex tails j))) := by
  obtain ⟨b,hb,l,r⟩ := witness cols valid live check
  obtain ⟨c,hc,rfl⟩ := Array.mem_map.mp hb
  exact fun bad => positive c hc (deficient_subset (blocks_mono l r) bad)

end ThreeProblems.FCSearch.Rectangles
