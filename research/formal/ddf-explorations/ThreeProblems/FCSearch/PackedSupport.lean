import FCSearch.ColorHarness
import FCSearch.HyperInputs
import FCExact.Consequences
import FCNineCover.MoveSieve

/-! Positive witness checks on a whole family bitmap under point transpositions. -/

namespace ThreeProblems.FCSearch.PackedSupport

open ThreeProblems.FCDual ThreeProblems.FCExact.Catalogue
open ThreeProblems.FCSearch.Clique ThreeProblems.FCSearch.Screen ThreeProblems.FCSearch.Augment
open ThreeProblems.FCSearch.Hyper ThreeProblems.FCSearch.Colors
open ThreeProblems.FCNineCover.Moves (Realizes action swapValid realizes_bits)
open ThreeProblems.FCSeedEight.Fast (Swap bits bits_mem)
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

set_option maxHeartbeats 2500000

private theorem pad {m n : Nat} {r : List Nat} (mn : m ≤ n) (bounds : ∀ a ∈ r, a < 2^m)
    (p : ¬HasDeficientExtension (maskFamily m r)) : ¬HasDeficientExtension (maskFamily n r) := by
  induction n,mn using Nat.le_induction with
  | base => exact p
  | succ k h ih =>
    exact lift_positive (fun a ha => (bounds a ha).trans_le (Nat.pow_le_pow_right (by decide) h)) ih

def library (db : Array Pattern) := db.map (fun q => bits q.blocks)

def bounded (db : Array Pattern) : Bool :=
  db.all fun q => decide (q.n ≤ 10) && q.blocks.all (fun a => decide (a < 2^q.n))

def soundLibrary (codes : Array Nat) : Prop :=
  ∀ v ∈ codes, ∃ r : List Nat, Realizes 10 r v ∧ ¬HasDeficientExtension (maskFamily 10 r)

theorem library_sound {db : Array Pattern} {codes : Array Nat} (eq : codes = library db) (ok : bounded db)
    (pos : ∀ q ∈ db, ¬HasDeficientExtension (maskFamily q.n q.blocks)) : soundLibrary codes := by
  intro v hv
  rw [eq] at hv
  obtain ⟨q,hq,rfl⟩ := Array.mem_map.mp hv
  obtain ⟨i,hi,rfl⟩ := Array.mem_iff_getElem.mp hq
  obtain ⟨hn,hs⟩ := Bool.and_eq_true_iff.mp (Array.all_eq_true.mp ok i hi)
  have h := of_decide_eq_true hn
  have bound (a) (ha : a ∈ db[i].blocks) := of_decide_eq_true (List.all_eq_true.mp hs a ha)
  exact ⟨_,realizes_bits (fun a ha => (bound a ha).trans_le (Nat.pow_le_pow_right (by decide) h)),
    pad h bound (pos _ (Array.getElem_mem hi))⟩

def accepts (table : Array Swap) (codes : Array Nat) (target w : Nat) : Bool :=
  codes[w%8192]?.any fun src => subsetBits (action table 10 (w >>> 13) src) target

theorem forbid {table : Array Swap} {codes : Array Nat} (ok : ∀ t ∈ table, swapValid 10 t)
    (good : soundLibrary codes) {H : Family (Fin 10)} {source w : Nat}
    (provided : ∀ i : Fin (2^10), source.testBit i.val = true → maskSet 10 i.val ∈ H)
    (test : accepts table codes source w) : ¬HasDeficientExtension H := by
  intro bad
  unfold accepts at test
  cases h : codes[w%8192]? with
  | none => simp [h] at test
  | some src =>
    simp only [h,Option.any_some] at test
    obtain ⟨row,real,pos⟩ := good src (Array.mem_of_getElem? h)
    obtain ⟨e,sub⟩ := FCNineCover.Moves.hit ok real provided (beq_iff_eq.mp test)
    exact pos (deficient_subset sub (deficient_rename e bad))

structure Words where
  single : Nat
  pairs : Array Nat
  cuts : Array Nat

def wordAt (w i : Nat) := (w >>> (72*i)) % 2^72

def singleAt (table : Array Swap) (codes pool : Array Nat) (r : Record) (ws : Words) (i : Nat) : Bool :=
  r.anchor.allowed.testBit i || accepts table codes (bits r.anchor.base ||| 2^(vertex pool i)) (wordAt ws.single i)

def pairAt (table : Array Swap) (codes pool : Array Nat) (r : Record) (ws : Words) (i : Nat) : Bool :=
  !r.anchor.allowed.testBit i || (List.range i).all fun j => !r.anchor.allowed.testBit j ||
    pair r.anchor i j || accepts table codes (bits r.anchor.base ||| 2^(vertex pool i) ||| 2^(vertex pool j))
      (wordAt (vertex ws.pairs i) j)

def cutAt (table : Array Swap) (codes pool : Array Nat) (r : Record) (ws : Words) (i : Nat) : Bool :=
  r.cuts[i]?.any fun q => q.ids.all q.key.testBit && accepts table codes
    (bits r.anchor.base ||| bits (q.ids.map (vertex pool))) (vertex ws.cuts i)

structure Tested (table : Array Swap) (codes pool : Array Nat) (r : Record) (ws : Words) : Prop where
  singles : RangePasses (singleAt table codes pool r ws) 0 pool.size
  pairs : RangePasses (pairAt table codes pool r ws) 0 pool.size
  cuts : RangePasses (cutAt table codes pool r ws) 0 r.cuts.size

structure Support (pool : Array Nat) (r : Record) (P : Nat → Prop) : Prop where
  allowed : ∀ i < pool.size, P i → present r.anchor.allowed i
  edges : ∀ i < pool.size, ∀ j < pool.size, i ≠ j → P i → P j → adjacent r.anchor i j
  deny : Denies r.cuts P

theorem witnesses {table : Array Swap} {codes pool : Array Nat} {r : Record} {ws : Words}
    (ok : ∀ t ∈ table, swapValid 10 t) (good : soundLibrary codes)
    (tests : Tested table codes pool r ws) (cohere : Fast.coherent r.anchor pool.size)
    {H : Family (Fin 10)} (old : ∀ a ∈ r.anchor.base, maskSet 10 a ∈ H) (bad : HasDeficientExtension H) :
    Support pool r (fun i => maskSet 10 (vertex pool i) ∈ H) := by
  have single (i : Nat) (hi : i < pool.size) (chosen : maskSet 10 (vertex pool i) ∈ H) :
      present r.anchor.allowed i := by
    have h := tests.singles i (Nat.zero_le _) hi
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact h
    · apply False.elim (forbid ok good (fun a ha => ?_) h bad)
      simp only [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq] at ha
      rcases ha with z | z
      · exact old _ ((bits_mem _ _).mp z)
      · simpa only [← z] using chosen
  have edge (i j : Nat) (hi : i < pool.size) (lt : j < i)
      (pi : maskSet 10 (vertex pool i) ∈ H) (pj : maskSet 10 (vertex pool j) ∈ H) : pair r.anchor i j = true := by
    have h := tests.pairs i (Nat.zero_le _) hi
    have si := single i hi pi
    have sj := single j (lt.trans hi) pj
    simp only [pairAt, present] at h si sj
    simp only [si,Bool.not_true,Bool.false_or] at h
    have t := List.all_eq_true.mp h j (List.mem_range.mpr lt)
    simp only [sj,Bool.not_true,Bool.false_or,Bool.or_eq_true] at t
    rcases t with pass | pass
    · exact pass
    · apply False.elim (forbid ok good (fun a ha => ?_) pass bad)
      simp only [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq] at ha
      rcases ha with (z | z) | z
      · exact old _ ((bits_mem _ _).mp z)
      · simpa only [← z] using pi
      · simpa only [← z] using pj
  refine ⟨single,?_,?_⟩
  · intro i hi j hj ne pi pj
    have eq := List.all_eq_true.mp (List.all_eq_true.mp cohere i (List.mem_range.mpr hi)) j (List.mem_range.mpr hj)
    apply (beq_iff_eq.mp eq).trans
    rcases lt_or_gt_of_ne ne with lt | lt
    · simpa only [pair,max_comm i j,min_comm i j] using edge j i hj lt pj pi
    · exact edge i j hi lt pi pj
  · intro Y id cert known
    unfold Colors.hit at cert
    cases ee : r.cuts[id]? with
    | none => simp [ee] at cert
    | some q =>
      simp only [ee,Option.any_some,beq_iff_eq] at cert
      have lim : id < r.cuts.size := by by_contra! out; simp [Nat.not_lt.mpr out] at ee
      have chk := tests.cuts id (Nat.zero_le _) lim
      simp only [cutAt,ee,Option.any_some,Bool.and_eq_true] at chk
      apply forbid ok good (fun a ha => ?_) chk.2 bad
      rcases Bool.or_eq_true_iff.mp (Nat.testBit_or .. ▸ ha) with oldBit | extra
      · exact old _ ((bits_mem _ _).mp oldBit)
      · obtain ⟨j,hj,he⟩ := List.mem_map.mp ((bits_mem _ _).mp extra)
        rw [← he]
        exact known j (bit_and_subset cert (List.all_eq_true.mp chk.1 j hj))

theorem solved {table : Array Swap} {codes pool : Array Nat} {r : Record} {ws : Words}
    {db : Array Pattern} {t : Colors.Tree} {d : Nat}
    (valid : ∀ t ∈ table, swapValid 10 t) (lib : codes = library db) (bounds : bounded db)
    (tests : Tested table codes pool r ws) (cohere : Fast.coherent r.anchor pool.size)
    (checked : verify r.anchor r.cuts t d 0 r.anchor.allowed = true) : Solved db 9 d pool r := by
  intro pos old full T card uniform deficient
  obtain ⟨s,sub,len,mem⟩ := choose_indices pool full uniform
  have S := witnesses valid (library_sound lib bounds pos) tests cohere
    (fun _ ha => old_in_restore old T ha) deficient
  have lim (i : Nat) (hi : i ∈ s) := List.mem_range.mp (sub.subset hi)
  apply verify_sound S.deny t (s := s.toFinset) (by simp [Known,present])
    (fun i hi => mem i (List.mem_toFinset.mp hi)) _ _
    (by rw [List.toFinset_card_of_nodup (List.nodup_range.sublist sub),len,card]) checked
  · intro i hi
    have hin := List.mem_toFinset.mp hi
    exact S.allowed i (lim i hin) (mem i hin)
  · intro i hi j hj ne
    have hin := List.mem_toFinset.mp hi
    have hjn := List.mem_toFinset.mp hj
    exact S.edges i (lim i hin) j (lim j hjn) ne (mem i hin) (mem j hjn)

end ThreeProblems.FCSearch.PackedSupport
