import SharpSeven
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.List.Sublists

namespace PaperSeven.Common
open Finset

abbrev Mask := Nat → Bool

def clicks (s : Mask) (t : Triangle) : Nat :=
  (s t.i).toNat + (s t.j).toNat + (s t.k).toNat

def quoteFor (s : Mask) (t : Triangle) : Nat := 2 ^ clicks s t - 1
def quoteSum (ts : List Triangle) (s : Mask) : Nat := (ts.map (quoteFor s)).sum
def score (ts : List Triangle) (S : Finset Nat) : Nat :=
  (ts.map fun t => 2 ^ (t.points ∩ S).card - 1).sum

def occurs (v : Nat) (t : Triangle) : Nat :=
  (if t.i = v then 1 else 0) + (if t.j = v then 1 else 0) + (if t.k = v then 1 else 0)

def degree (ts : List Triangle) (v : Nat) := (ts.map (occurs v)).sum

def tri (t : Triangle) (v : Nat) : Bool := decide (v = t.i) || (decide (v = t.j) || decide (v = t.k))

def feasible (ts : List Triangle) (S : Finset Nat) : Prop := ∀ t ∈ ts, ¬t.points ⊂ S

theorem exact_score {d : Table} {lo hi cap : Nat} (h : d.certified lo hi cap)
    (S : Finset Nat) : score d.ts S = quoteSum d.ts (view S) := by
  unfold score quoteSum
  congr 1
  apply List.map_congr_left
  intro t ht
  obtain ⟨hij,hjk,_⟩ := h.2.2.2.1 t ht
  have hij' := ne_of_lt hij
  have hjk' := ne_of_lt hjk
  have hik' := ne_of_lt (lt_trans hij hjk)
  by_cases i : t.i ∈ S <;> by_cases j : t.j ∈ S <;> by_cases k : t.k ∈ S <;>
    simp [Triangle.points,quoteFor,clicks,view,i,j,k,hij',hjk',hik',
      Finset.insert_inter_of_mem, Finset.insert_inter_of_notMem]

theorem proper_bound (ts : List Triangle) (S : Finset Nat) (h : ∀ t ∈ ts, ¬t.points ⊆ S) :
    2 * quoteSum ts (view S) ≤ 3 * ∑ j ∈ S, degree ts j := by
  induction ts with
  | nil => simp [quoteSum,degree]
  | cons t ts ih =>
    have hj := ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
    have no : ¬(t.i ∈ S ∧ t.j ∈ S ∧ t.k ∈ S) := by
      rintro ⟨i,j,k⟩
      apply h t (by simp)
      intro v hv
      simp only [Triangle.points,mem_insert,mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> assumption
    have term : 2 * quoteFor (view S) t ≤ 3 * ∑ j ∈ S, occurs j t := by
      simp only [occurs,Finset.sum_add_distrib,reward]
      by_cases i : t.i ∈ S <;> by_cases j : t.j ∈ S <;> by_cases k : t.k ∈ S <;>
        first | exact False.elim (no ⟨i,j,k⟩) | simp [quoteFor,clicks,view,i,j,k]
    simp only [degree,quoteSum,List.map_cons,List.sum_cons,Finset.sum_add_distrib] at hj ⊢
    omega

def regularTest (d : Table) (W : Nat) : Bool :=
  decide (0 < W) && d.ts.all (fun t => decide (t.weight d.w ≤ W ∧
    5 * W * quoteSum d.ts (tri t) ≤ 21 * d.ts.length * t.weight d.w)) &&
  d.labels.all (fun v => decide ((5 * W * 3) * degree d.ts v ≤ 2 * (21 * d.ts.length) * d.w v))

def priced (d : Table) (W : Nat) : Prop :=
  0 < W ∧ (∀ t ∈ d.ts, (∑ v ∈ t.points, d.w v) ≤ W) ∧
  ∀ S : Finset Nat, (∀ j ∈ S, j ∈ d.labels) → feasible d.ts S →
    5 * W * score d.ts S ≤ 21 * d.ts.length * ∑ j ∈ S, d.w j

theorem regular_sound {d : Table} {W lo hi cap : Nat} (h : d.certified lo hi cap)
    (ok : regularTest d W = true) : priced d W := by
  simp only [regularTest,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨hw,ht⟩,hv⟩ := ok
  refine ⟨hw,fun t h' => ?_,?_⟩
  · rw [← Triangle.weight_eq (h.2.2.2.1 t h')]
    exact (ht t h').1
  intro S hs ha
  rw [exact_score h]
  by_cases hex : ∃ t ∈ d.ts, t.points ⊆ S
  · obtain ⟨t,hm,he⟩ := hex
    have eq : S = t.points := Subset.antisymm (by_contra fun hn => ha t hm ⟨he, hn⟩) he
    have mask : view t.points = tri t := by
      funext j
      simp [view,tri,Triangle.points]
    rw [eq,mask,← Triangle.weight_eq (h.2.2.2.1 t hm)]
    exact (ht t hm).2
  · have sum := Finset.sum_le_sum (s := S) (fun v h' => hv v (hs v h'))
    rw [← Finset.mul_sum, ← Finset.mul_sum] at sum
    have hh := proper_bound d.ts S (fun p hp hh => hex ⟨p,hp,hh⟩)
    have scaled := Nat.mul_le_mul_left (5 * W) hh
    rw [Nat.mul_left_comm, ← Nat.mul_assoc (5 * W) 3] at scaled
    have both := le_trans scaled sum
    rw [Nat.mul_assoc 2 (21 * d.ts.length)] at both
    omega

def ordinary : List (Table × Nat) := [(FM4,896),(FM5,84),(FT1,336),(FT2,168),
  (FX,126),(FD,126),(FE,70),(F4,168),(FE1,336),(FE2,126),
  (FP,273),(FZ,1092),(FY,70),(FC,168)]

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

theorem regular_checks : ordinary.all (fun p => regularTest p.1 p.2) = true := by decide +kernel

theorem allOrdinary : ∀ p ∈ ordinary, priced p.1 p.2 := by
  intro p hp
  have hf : p.1 ∈ forest := by
    change p.1 ∈ [FM1, FM2, FM3] ++ ordinary.map Prod.fst
    exact List.mem_append_right _ (List.mem_map.mpr ⟨p,hp,rfl⟩)
  obtain ⟨_,lo,hi,cap,h⟩ := forestCertified _ hf
  exact regular_sound h (List.all_eq_true.mp regular_checks p hp)

#print axioms allOrdinary
end PaperSeven.Common
