import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCUpper.NinePetal
import Mathlib.Analysis.Asymptotics.Defs

/-!
# A degree bound for finite graphs with bounded matching number

Choose at most k vertices of a simple graph of matching number at most k.
Their degrees can be made to sum to at least the number of edges minus k.
The exchange argument below proves this directly, with no edge-colouring
or structural matching theorem as an additional assumption.
-/

namespace FCAsym
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open Finset

variable {α : Type} [DecidableEq α]

def Apart (M : Family α) : Prop :=
  ∀ p ∈ M, ∀ q ∈ M, p ≠ q → Disjoint p q

def Bounded (E : Family α) (k : ℕ) : Prop :=
  ∀ M, M ⊆ E → Apart M → M.card ≤ k

def nodes (M : Family α) : Finset α := M.biUnion id

theorem mem_nodes {M : Family α} {x : α} : x ∈ nodes M ↔ ∃ e ∈ M, x ∈ e :=
  mem_biUnion

def deg (E : Family α) (x : α) : ℕ := (E.filter (x ∈ ·)).card

private structure Pack (E M : Family α) (k : ℕ) : Prop where
  sub : M ⊆ E
  apart : Apart M
  size : M.card = k

variable {E M N : Family α} {k : ℕ}

private theorem Pack.insert_edge (h : Pack E M k) {e : Finset α}
    (he : e ∈ E) (ne : e.Nonempty) (avoid : ∀ x ∈ e, x ∉ nodes M) :
    Pack E (insert e M) (k+1) := by
  have hem : e ∉ M := by
    obtain ⟨x,hx⟩ := ne
    exact fun hm => avoid x hx (mem_nodes.mpr ⟨e,hm,hx⟩)
  have sep (p : Finset α) (hp : p ∈ M) : Disjoint e p :=
    disjoint_left.mpr fun x hx hxp => avoid x hx (mem_nodes.mpr ⟨p,hp,hxp⟩)
  refine ⟨insert_subset he h.sub, ?_, by rw [card_insert_of_notMem hem, h.size]⟩
  intro p hp q hq hn
  rcases mem_insert.mp hp with rfl | hp' <;> rcases mem_insert.mp hq with rfl | hq'
  · exact (hn rfl).elim
  · exact sep _ hq'
  · exact (sep _ hp').symm
  · exact h.apart _ hp' _ hq' hn

private theorem Pack.hits (h : Pack E M k) (bd : Bounded E k)
    {e : Finset α} (he : e ∈ E) (ne : e.Nonempty) : ∃ x ∈ e, x ∈ nodes M := by
  by_contra! bad
  have a := h.insert_edge he ne bad
  have b := bd _ a.sub a.apart
  rw [a.size] at b
  omega

private theorem Pack.avoids_erased (h : Pack E M k) {e : Finset α} (he : e ∈ M) :
    ∀ x ∈ e, x ∉ nodes (M.erase e) := by
  intro x hx he'
  obtain ⟨p,hp,hxp⟩ := mem_nodes.mp he'
  obtain ⟨hne,hpm⟩ := mem_erase.mp hp
  exact disjoint_left.mp (h.apart p hpm e he hne) hxp hx

private theorem Pack.erase_edge (h : Pack E M (k+1)) {e : Finset α} (he : e ∈ M) :
    Pack E (M.erase e) k := by
  refine ⟨(erase_subset _ _).trans h.sub, ?_, by rw [card_erase_of_mem he, h.size]; omega⟩
  intro p hp q hq
  exact h.apart p (mem_erase.mp hp).2 q (mem_erase.mp hq).2

private theorem other_point {e : Finset α} {x : α} (h : e.card = 2) (hx : x ∈ e) :
    ∃ y, x ≠ y ∧ e = {x,y} := by
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp h
  rcases mem_insert.mp hx with rfl | hb
  · exact ⟨b,hab,rfl⟩
  · rw [mem_singleton] at hb
    subst x
    exact ⟨a,hab.symm,pair_comm _ _⟩

private theorem Pack.restrict_of_avoids (h : Pack E M k) (x y : α)
    (hx : x ∉ nodes M) (hy : y ∉ nodes M) :
    Pack (E.filter fun e => x ∉ e ∧ y ∉ e) M k := by
  refine ⟨?_, h.apart, h.size⟩
  intro p hp
  exact mem_filter.mpr ⟨h.sub hp, fun h' => hx (mem_nodes.mpr ⟨p,hp,h'⟩),
      fun h' => hy (mem_nodes.mpr ⟨p,hp,h'⟩)⟩

private theorem extend_pair {x y : α} (hxy : ({x,y} : Finset α) ∈ E)
    (h : Pack (E.filter fun e => x ∉ e ∧ y ∉ e) M k) :
    Pack E (insert {x,y} M) (k+1) := by
  have h' : Pack E M k := ⟨h.sub.trans (filter_subset _ _), h.apart, h.size⟩
  apply h'.insert_edge hxy (by simp)
  intro z hz hn
  obtain ⟨p,hp,hzp⟩ := mem_nodes.mp hn
  obtain ⟨_,hx,hy⟩ := mem_filter.mp (h.sub hp)
  simp only [mem_insert, mem_singleton] at hz
  rcases hz with rfl | rfl
  · exact hx hzp
  · exact hy hzp

/-- Starting from a maximum matching covering x, uncover x while covering
at most one previously uncovered vertex. Peel two adjacent matching edges
at each step, retaining maximum cardinality in the smaller graph. -/
private theorem exchange (pairs : ∀ e ∈ E, e.card = 2) (bd : Bounded E k)
    (hM : Pack E M k) (hN : Pack E N k) {x : α} (hx : x ∈ nodes M)
    (hn : x ∉ nodes N) :
    ∃ T t, Pack E T k ∧ x ∉ nodes T ∧ nodes T ⊆ insert t (nodes M) := by
  induction k generalizing E M N x with
  | zero =>
    obtain ⟨e,he,_⟩ := mem_nodes.mp hx
    have hm := hM.size
    have hp := card_pos.mpr (show M.Nonempty from ⟨e,he⟩)
    omega
  | succ k ih =>
    obtain ⟨e,he,hxe⟩ := mem_nodes.mp hx
    obtain ⟨y,hxy,rfl⟩ := other_point (pairs e (hM.sub he)) hxe
    have hey := hM.sub he
    have hyN : y ∈ nodes N := by
      obtain ⟨a,ha,haN⟩ := hN.hits bd hey (by simp)
      simp only [mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact (hn haN).elim
      · exact haN
    obtain ⟨f,hf,hyf⟩ := mem_nodes.mp hyN
    obtain ⟨z,hyz,rfl⟩ := other_point (pairs f (hN.sub hf)) hyf
    have hxz : x ≠ z := by
      rintro rfl
      exact hn (mem_nodes.mpr ⟨_,hf,by simp⟩)
    let E' := E.filter fun p => x ∉ p ∧ y ∉ p
    let M' := M.erase {x,y}
    let N' := N.erase {y,z}
    have m' : Pack E' M' k :=
      (hM.erase_edge he).restrict_of_avoids _ _
        (hM.avoids_erased he _ (by simp)) (hM.avoids_erased he _ (by simp))
    have n' : Pack E' N' k :=
      (hN.erase_edge hf).restrict_of_avoids _ _
        (by
          intro h
          obtain ⟨p,hp,hxp⟩ := mem_nodes.mp h
          exact hn (mem_nodes.mpr ⟨_,(mem_erase.mp hp).2,hxp⟩))
        (hN.avoids_erased hf _ (by simp))
    have bd' : Bounded E' k := by
      intro Q hQ hsep
      have a := extend_pair hey (show Pack E' Q Q.card from ⟨hQ,hsep,rfl⟩)
      have b := bd _ a.sub a.apart
      have := a.size
      omega
    have subM : nodes M' ⊆ nodes M := by
      intro a ha
      obtain ⟨p,hp,hap⟩ := mem_nodes.mp ha
      exact mem_nodes.mpr ⟨_,(mem_erase.mp hp).2,hap⟩
    have step : ∃ Q t, Pack E' Q k ∧ z ∉ nodes Q ∧
        nodes Q ⊆ insert t (nodes M) ∧ z ∈ insert t (nodes M) := by
      by_cases hz : z ∈ nodes M'
      · obtain ⟨Q,t,hQ,hzQ,hs⟩ := ih (fun p hp => pairs p (mem_filter.mp hp).1) bd'
          m' n' hz (hN.avoids_erased hf _ (by simp))
        exact ⟨Q,t,hQ,hzQ,hs.trans (insert_subset_insert _ subM),mem_insert_of_mem (subM hz)⟩
      · exact ⟨M',z,m',hz,subM.trans (subset_insert _ _),mem_insert_self _ _⟩
    obtain ⟨Q,t,hQ,hzQ,hs,hzt⟩ := step
    have q : Pack E Q k := ⟨hQ.sub.trans (filter_subset _ _), hQ.apart, hQ.size⟩
    have havoid : x ∉ nodes Q ∧ y ∉ nodes Q := by
      constructor <;> intro h <;> obtain ⟨p,hp,hp'⟩ := mem_nodes.mp h
      · exact (mem_filter.mp (hQ.sub hp)).2.1 hp'
      · exact (mem_filter.mp (hQ.sub hp)).2.2 hp'
    refine ⟨insert {y,z} Q,t,q.insert_edge (hN.sub hf) (by simp) ?_,?_,?_⟩
    · intro a ha
      simp only [mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact havoid.2
      · exact hzQ
    · intro h
      obtain ⟨p,hp,hxp⟩ := mem_nodes.mp h
      rcases mem_insert.mp hp with rfl | hp
      · simp [hxy,hxz] at hxp
      · exact havoid.1 (mem_nodes.mpr ⟨_,hp,hxp⟩)
    · intro a ha
      obtain ⟨p,hp,hap⟩ := mem_nodes.mp ha
      rcases mem_insert.mp hp with rfl | hp
      · simp only [mem_insert, mem_singleton] at hap
        rcases hap with rfl | rfl
        · exact mem_insert_of_mem (mem_nodes.mpr ⟨_,he,by simp⟩)
        · exact hzt
      · exact hs (mem_nodes.mpr ⟨_,hp,hap⟩)

private theorem thin_boundary (pairs : ∀ e ∈ E, e.card = 2) (bd : Bounded E k)
    (hM : Pack E M k) (free : ∀ x, ∃ N, Pack E N k ∧ x ∉ nodes N)
    (x : α) (hx : x ∈ nodes M) :
    (E.filter fun e => x ∈ e ∧ ¬ e ⊆ nodes M).card ≤ 1 := by
  obtain ⟨N,hN,hn⟩ := free x
  obtain ⟨T,t,hT,hxT,hs⟩ := exchange pairs bd hM hN hx hn
  have only (e : Finset α) (he : e ∈ E) (hxe : x ∈ e) (hne : ¬e ⊆ nodes M) :
      e = {x,t} := by
    obtain ⟨y,_,rfl⟩ := other_point (pairs e he) hxe
    obtain ⟨z,hz,hzt⟩ := hT.hits bd he (by simp)
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact (hxT hzt).elim
    rcases mem_insert.mp (hs hzt) with rfl | hm
    · rfl
    · exact (hne (insert_subset hx (singleton_subset_iff.mpr hm))).elim
  apply card_le_one.mpr
  intro e he f hf
  obtain ⟨he,hxe,hoe⟩ := mem_filter.mp he
  obtain ⟨hf,hxf,hof⟩ := mem_filter.mp hf
  exact (only e he hxe hoe).trans (only f hf hxf hof).symm

private theorem boundary_count (pairs : ∀ e ∈ E, e.card = 2) (bd : Bounded E k)
    (hM : Pack E M k) (free : ∀ x, ∃ N, Pack E N k ∧ x ∉ nodes N) :
    2 * E.card ≤ (∑ x ∈ nodes M, deg E x) + (nodes M).card := by
  let score (x : α) (e : Finset α) : ℕ :=
    (if x ∈ e then 1 else 0) + (if x ∈ e ∧ ¬ e ⊆ nodes M then 1 else 0)
  have each (e : Finset α) (he : e ∈ E) : 2 ≤ ∑ x ∈ nodes M, score x e := by
    by_cases hs : e ⊆ nodes M
    · simp [score, hs, pairs e he]
    · obtain ⟨x,hxe,hx⟩ := hM.hits bd he (card_pos.mp (by rw [pairs e he]; decide))
      calc
        2 = score x e := by simp [score,hs,hxe]
        _ ≤ ∑ a ∈ nodes M, score a e := single_le_sum (f := fun a => score a e)
          (fun _ _ => Nat.zero_le _) hx
  calc
    2 * E.card = ∑ _e ∈ E, 2 := by simp [mul_comm]
    _ ≤ ∑ e ∈ E, ∑ x ∈ nodes M, score x e := sum_le_sum each
    _ = ∑ x ∈ nodes M, ∑ e ∈ E, score x e := sum_comm
    _ ≤ ∑ x ∈ nodes M, (deg E x + 1) := by
      apply sum_le_sum
      intro x hx
      simp only [score,sum_add_distrib,sum_boole,Nat.cast_id,deg]
      exact Nat.add_le_add_left (thin_boundary pairs bd hM free x hx) _
    _ = _ := by simp [sum_add_distrib]

private theorem half_sum (U : Finset α) (d : α → ℕ) (hU : U.card = 2*k) :
    ∃ S : Finset α, S.card = k ∧ (∑ x ∈ U, d x) ≤ 2 * ∑ x ∈ S, d x := by
  obtain ⟨S,hs,hk⟩ := exists_subset_card_eq (show k ≤ U.card by omega)
  have h := sum_sdiff (f := d) hs
  by_cases hi : (∑ x ∈ U, d x) ≤ 2 * ∑ x ∈ S, d x
  · exact ⟨S,hk,hi⟩
  · have heq := card_sdiff_of_subset hs
    exact ⟨U \ S,by omega,by omega⟩

private theorem no_essential (pairs : ∀ e ∈ E, e.card = 2) (bd : Bounded E k)
    (hM : Pack E M k) (free : ∀ x, ∃ N, Pack E N k ∧ x ∉ nodes N) :
    ∃ S : Finset α, S.card ≤ k ∧ E.card ≤ (∑ x ∈ S, deg E x) + k := by
  have hcard : (nodes M).card = 2 * k := by
    unfold nodes
    rw [card_biUnion (show (↑M : Set (Finset α)).PairwiseDisjoint id from
      fun p hp q hq hne => hM.apart p hp q hq hne)]
    simp only [id_eq]
    rw [sum_const_nat (m := 2) (fun p hp => pairs p (hM.sub hp)), hM.size, mul_comm]
  obtain ⟨S,hS,hs⟩ := half_sum (nodes M) (deg E) hcard
  have h := boundary_count pairs bd hM free
  exact ⟨S, hS.le, by omega⟩

/-- A graph without a matching of size k+1 admits at most k vertices
whose degree sum misses the total number of edges by at most k. -/
theorem degree_capture (pairs : ∀ e ∈ E, e.card = 2) (bd : Bounded E k) :
    ∃ S : Finset α, S.card ≤ k ∧ E.card ≤ (∑ x ∈ S, deg E x) + k := by
  classical
  induction k generalizing E with
  | zero =>
    have h : E = ∅ := by
      by_contra hne
      obtain ⟨e,he⟩ := nonempty_iff_ne_empty.mpr hne
      have ht : Apart ({e} : Family α) := by simp [Apart]
      have a := bd {e} (singleton_subset_iff.mpr he) ht
      simp at a
    exact ⟨∅,by simp,by simp [h]⟩
  | succ k ih =>
    by_cases existsPack : ∃ M, Pack E M (k+1)
    · obtain ⟨M,hM⟩ := existsPack
      by_cases free : ∀ x, ∃ N, Pack E N (k+1) ∧ x ∉ nodes N
      · exact no_essential pairs bd hM free
      push Not at free
      obtain ⟨x,hx⟩ := free
      let E' := E.filter (x ∉ ·)
      have sub : E' ⊆ E := filter_subset _ _
      have bd' : Bounded E' k := by
        intro Q hQ hsep
        have hsub := hQ.trans sub
        have hsize := bd Q hsub hsep
        by_contra! lt
        obtain ⟨p,hp,hxp⟩ := mem_nodes.mp (hx Q ⟨hsub,hsep,by omega⟩)
        exact (mem_filter.mp (hQ hp)).2 hxp
      obtain ⟨S,hS,hs⟩ := ih (fun p hp => pairs p (sub hp)) bd'
      have deq : deg E' x = 0 := by simp [deg, E', filter_filter]
      have withoutX : (∑ y ∈ S.erase x, deg E' y) = ∑ y ∈ S, deg E' y := by
        by_cases h : x ∈ S
        · simpa [deq] using sum_erase_add (s := S) (deg E') h
        · rw [erase_eq_of_notMem h]
      have larger : (∑ y ∈ S.erase x, deg E' y) ≤ ∑ y ∈ S.erase x, deg E y := by
        apply sum_le_sum
        intro y _
        exact card_le_card (filter_subset_filter _ sub)
      have split : deg E x + E'.card = E.card := card_filter_add_card_filter_not (x ∈ ·)
      refine ⟨insert x (S.erase x),?_,?_⟩
      · rw [card_insert_of_notMem (notMem_erase _ _)]
        exact Nat.succ_le_succ ((card_le_card (erase_subset _ _)).trans hS)
      · rw [sum_insert (notMem_erase _ _)]
        omega
    · have bd' : Bounded E k := by
        intro Q hQ hsep
        have hsize := bd Q hQ hsep
        by_contra! lt
        exact existsPack ⟨Q,hQ,hsep,by omega⟩
      obtain ⟨S,hS,hs⟩ := ih pairs bd'
      exact ⟨S, by omega, by omega⟩

end FCAsym



/-!
# The sunflower bound in triple systems

Suppose every graph obtained by fixing a vertex in a triple system has
matching number at most k. The degree-capture lemma gives at most k outgoing
arcs at each vertex. Counting length-two paths around the two possible
orientations of a triple bounds the number of triples by k(k+1) times
the number of vertices, uniformly in the ground-set size.
-/

namespace FCAsym
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open Finset

variable {α : Type} [DecidableEq α]

def link (H : Family α) (x : α) : Family α :=
  (H.filter (x ∈ ·)).image (fun e => e.erase x)

theorem mem_link {H : Family α} {x : α} {p : Finset α} :
    p ∈ link H x ↔ x ∉ p ∧ insert x p ∈ H := by
  constructor
  · intro h
    obtain ⟨e,he,rfl⟩ := mem_image.mp h
    obtain ⟨he,hx⟩ := mem_filter.mp he
    exact ⟨notMem_erase _ _, by rwa [insert_erase hx]⟩
  · rintro ⟨hx,he⟩
    exact mem_image.mpr ⟨insert x p,mem_filter.mpr ⟨he,mem_insert_self _ _⟩,erase_insert hx⟩

private theorem erase_inj (H : Family α) (x : α) :
    Set.InjOn (fun e : Finset α => e.erase x) ↑(H.filter (x ∈ ·)) := by
  intro p hp q hq heq
  simpa only [insert_erase (mem_filter.mp hp).2,insert_erase (mem_filter.mp hq).2]
    using congrArg (insert x) heq

theorem card_link (H : Family α) (x : α) : (link H x).card = deg H x :=
  card_image_of_injOn (erase_inj H x)

theorem uniform_link {H : Family α} {d : ℕ} (h : ∀ p ∈ H, p.card = d+1) (x : α) :
    ∀ p ∈ link H x, p.card = d := by
  intro p hp
  obtain ⟨hx,he⟩ := mem_link.mp hp
  have hcard := h _ he
  rw [card_insert_of_notMem hx] at hcard
  exact Nat.succ.inj hcard

theorem degree_sum {H : Family α} {d : ℕ} (h : ∀ p ∈ H, p.card = d)
    {V : Finset α} (sub : ∀ p ∈ H, p ⊆ V) :
    ∑ x ∈ V, deg H x = H.card * d := by
  have eq (x : α) : deg H x = ∑ e ∈ H, if x ∈ e then 1 else 0 := by simp [deg]
  simp_rw [eq]
  rw [sum_comm]
  exact sum_const_nat fun e he => by simp [sub e he,h e he]

private def arcs (S : α → Finset α) (g : Finset α) (x : α) : ℕ :=
  ∑ y ∈ g.erase x, if y ∈ S x then 1 else 0

private def paths (S : α → Finset α) (g : Finset α) (x : α) : ℕ :=
  ∑ y ∈ S x, ∑ z ∈ S y, if ({x,y,z} : Finset α) = g then 1 else 0

private def turn (S : α → Finset α) (x y z : α) : ℕ :=
  if y ∈ S x ∧ z ∈ S y then 1 else 0

private theorem cycle_count (S : α → Finset α) (x y z : α) :
    (if y ∈ S x then 1 else 0) + (if z ∈ S y then 1 else 0) +
      (if x ∈ S z then 1 else 0) ≤ turn S x y z + turn S y z x + turn S z x y + 1 := by
  by_cases a : y ∈ S x <;> by_cases b : z ∈ S y <;> by_cases c : x ∈ S z <;>
    simp [turn,a,b,c]

private theorem two_paths (S : α → Finset α) {x y z : α} (hyz : y ≠ z) :
    turn S x y z + turn S x z y ≤ paths S {x,y,z} x := by
  let f (a : α) := ∑ b ∈ S a, if ({x,a,b} : Finset α) = {x,y,z} then 1 else 0
  have twoTerms : (if y ∈ S x then f y else 0) + (if z ∈ S x then f z else 0)
      ≤ ∑ a ∈ S x, f a := by
    have h := sum_le_sum_of_subset (f := f) (inter_subset_right (s₁ := ({y,z} : Finset α))
      (s₂ := S x))
    rw [← sum_ite_mem, sum_insert (by simp [hyz]), sum_singleton] at h
    exact h
  apply le_trans _ twoTerms
  apply Nat.add_le_add
  · by_cases h : y ∈ S x ∧ z ∈ S y
    · rw [turn,ite_eq_left h, ite_eq_left h.1]
      have ht := single_le_sum (s := S y)
        (f := fun b => if ({x,y,b} : Finset α) = {x,y,z} then (1 : ℕ) else 0)
        (fun _ _ => Nat.zero_le _) h.2
      simpa [f] using ht
    · exact (show turn S x y z = 0 from ite_eq_right h).le.trans (Nat.zero_le _)
  · by_cases h : z ∈ S x ∧ y ∈ S z
    · rw [turn,ite_eq_left h, ite_eq_left h.1]
      have ht := single_le_sum (s := S z)
        (f := fun b => if ({x,z,b} : Finset α) = {x,y,z} then (1 : ℕ) else 0)
        (fun _ _ => Nat.zero_le _) h.2
      have perm : ({x,z,y} : Finset α) = {x,y,z} := by rw [pair_comm z y]
      simpa only [perm, ite_true] using ht
    · exact (show turn S x z y = 0 from ite_eq_right h).le.trans (Nat.zero_le _)

private theorem arcs_at (S : α → Finset α) {x y z : α}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    arcs S {x,y,z} x = (if y ∈ S x then 1 else 0) + (if z ∈ S x then 1 else 0) := by
  rw [arcs,erase_insert (by simp [hxy,hxz]),sum_insert (by simp [hyz]),sum_singleton]

private theorem local_paths (S : α → Finset α) {g : Finset α} (hg : g.card = 3) :
    (∑ x ∈ g, arcs S g x) ≤ (∑ x ∈ g, paths S g x) + 2 := by
  obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := card_eq_three.mp hg
  have py : ({y,z,x} : Finset α) = {x,y,z} := by ext t; simp; tauto
  have pz : ({z,x,y} : Finset α) = {x,y,z} := by ext t; simp; tauto
  have ax := arcs_at S hxy hxz hyz
  have ay := arcs_at S hyz hxy.symm hxz.symm
  have az := arcs_at S hxz.symm hyz.symm hxy
  have px' := two_paths (x := x) S hyz
  have py' := two_paths (x := y) S hxz.symm
  have pz' := two_paths (x := z) S hxy
  rw [py] at ay py'
  rw [pz] at az pz'
  have a := cycle_count S x y z
  have b := cycle_count S x z y
  have nx : x ∉ ({y,z} : Finset α) := by simp [hxy,hxz]
  have ny : y ∉ ({z} : Finset α) := by simp [hyz]
  rw [sum_insert nx,sum_insert ny,sum_singleton,sum_insert nx,sum_insert ny,sum_singleton]
  omega

private theorem arcs_sum (S : α → Finset α) (H : Family α) (x : α) :
    (∑ y ∈ S x, deg (link H x) y) =
      ∑ g ∈ H, if x ∈ g then arcs S g x else 0 := by
  have eq (y : α) : deg (link H x) y =
      ∑ p ∈ link H x, if y ∈ p then 1 else 0 := by simp [deg]
  simp_rw [eq]
  rw [sum_comm,link,sum_image (erase_inj H x),sum_filter]
  apply sum_congr rfl
  intro g _
  split
  · rw [arcs, sum_ite_mem, sum_ite_mem,inter_comm]
  · rfl

private theorem paths_sum (S : α → Finset α) (H : Family α) (x : α)
    {k : ℕ} (hs : ∀ y, (S y).card ≤ k) : (∑ g ∈ H, paths S g x) ≤ k * k := by
  unfold paths
  rw [sum_comm]
  calc
    _ ≤ ∑ _y ∈ S x, k := by
      apply sum_le_sum
      intro y _
      rw [sum_comm]
      calc
        _ ≤ ∑ _z ∈ S y, 1 := by
          apply sum_le_sum
          intro z _
          rw [sum_ite_eq]
          split <;> omega
        _ ≤ k := by simpa using hs y
    _ ≤ _ := by simpa using Nat.mul_le_mul_right k (hs x)

/-- An explicit three-uniform bound for every ground-set size. -/
theorem triples_bound {H : Family α} {V : Finset α} {k : ℕ}
    (triples : ∀ g ∈ H, g.card = 3) (sub : ∀ g ∈ H, g ⊆ V)
    (bounded : ∀ x, Bounded (link H x) k) :
    H.card ≤ V.card * (k * k + k) := by
  choose S hcard hsum using fun x => degree_capture (uniform_link (d := 2) triples x) (bounded x)
  have vertex (x : α) :
      deg H x ≤ (∑ g ∈ H, if x ∈ g then arcs S g x else 0) + k := by
    rw [← arcs_sum,← card_link]
    exact hsum x
  have total := sum_le_sum (s := V) (fun x _ => vertex x)
  rw [degree_sum triples sub,sum_add_distrib,sum_comm] at total
  have perTriple (g : Finset α) (hg : g ∈ H) :
      (∑ x ∈ V, if x ∈ g then arcs S g x else 0) ≤ (∑ x ∈ V, paths S g x) + 2 := by
    rw [sum_ite_mem, inter_eq_right.mpr (sub g hg)]
    exact (local_paths S (triples g hg)).trans
      (Nat.add_le_add_right (sum_le_sum_of_subset (sub g hg)) 2)
  have each := sum_le_sum perTriple
  rw [sum_add_distrib,sum_comm (s := H) (t := V) (f := fun g x => paths S g x)] at each
  have limited := sum_le_sum (s := V) (fun x _ => paths_sum S H x hcard)
  simp only [sum_const, smul_eq_mul] at each total limited
  rw [Nat.mul_add]
  omega

end FCAsym



/-!
# Quadratic growth of the four-uniform Frankl threshold

The nine-petal criterion is due to Mingchang Liu, *Frankl-complete sunflowers
and extremal families of four-sets*, version 1, https://zenodo.org/records/22702735.
Here an explicit finite matching argument and a directed path count give
the quadratic upper estimate for every n. The lower estimate iterates the
existing four-point attachment directly on the repository's threshold.
-/

namespace FCAsym
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open Finset

variable {n : ℕ} {G : Family (Fin n)}

/-- Double links of a non-FC four-family have matching number at most eight. -/
theorem link_matching_bound (hu : FourUniform G) (hn : PoonenNonFC G) (x y : Fin n) :
    Bounded (link (link G x) y) 8 := by
  intro P hp hap
  by_contra! large
  obtain ⟨Q,hQ,size⟩ := exists_subset_card_eq (show 9 ≤ P.card by omega)
  have sub := hQ.trans hp
  obtain ⟨q,hq⟩ := card_pos.mp (show 0 < Q.card by omega)
  have ne : x ≠ y := by
    have h := (mem_link.mp (mem_link.mp (sub hq)).2).1
    exact fun hxy => h (mem_insert.mpr (Or.inl hxy))
  apply ninePetalFC (c := {x,y}) (by simp [ne]) size _ _ hn
  · intro p h
    obtain ⟨hy,hp'⟩ := mem_link.mp (sub h)
    obtain ⟨hx,hg⟩ := mem_link.mp hp'
    have hxp : x ∉ p := fun h' => hx (mem_insert_of_mem h')
    refine ⟨uniform_link (d := 2) (uniform_link (d := 3) hu x) y _ (sub h), ?_, ?_⟩
    · apply disjoint_right.mpr
      intro z hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hxp
      · exact hy
    · simpa only [insert_union,singleton_union] using hg
  · exact fun p h q' h' => hap p (hQ h) q' (hQ h')

/-- Counting each four-block once in each vertex link. -/
theorem four_bound {k : ℕ} (hu : FourUniform G)
    (bound : ∀ x y, Bounded (link (link G x) y) k) :
    G.card * 4 ≤ n * ((n - 1) * (k * k + k)) := by
  have one (x : Fin n) : deg G x ≤ (n-1) * (k*k+k) := by
    have sub : ∀ p ∈ link G x, p ⊆ univ.erase x := by
      intro p hp a ha
      exact mem_erase.mpr ⟨fun eq => (mem_link.mp hp).1 (eq ▸ ha),mem_univ _⟩
    rw [← card_link]
    have h := triples_bound (uniform_link (d := 3) hu x) sub (bound x)
    simpa only [card_erase_of_mem (mem_univ x),card_univ,Fintype.card_fin] using h
  have h := sum_le_sum (s := univ) (fun x _ => one x)
  rw [degree_sum (d := 4) hu (fun p _ => subset_univ p),sum_const,smul_eq_mul,
    card_univ,Fintype.card_fin] at h
  exact h

theorem nonfc_four_bound (hu : FourUniform G) (hn : PoonenNonFC G) :
    G.card ≤ 18 * n * (n-1) := by
  have h := four_bound hu (link_matching_bound hu hn)
  have eq : n * ((n - 1) * (8 * 8 + 8)) = 4 * (18 * n * (n-1)) := by ring
  rw [eq] at h
  omega

theorem fcFour_upper (n : ℕ) : fcFour n ≤ 18 * n * (n-1) + 1 := by
  apply (fc_four_forcing_threshold _ _).2
  intro G hu large extn
  have hn := (poonen_nonFC_iff_strict_separator G).2
    ((deficient_extension_iff_strict_separator G).1 extn)
  exact (Nat.not_succ_le_self _ (large.trans (nonfc_four_bound hu hn)))

theorem fcFour_lower (n : ℕ) : n^2 + 4 ≤ 4 * fcFour n + 3*n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases small : n < 4
    · rw [fcFour_of_lt_four small]
      interval_cases n <;> decide
    let k := n-4
    have step : k+4 = n := by dsimp [k]; omega
    have h := ih k (by omega)
    have hrec := frankl_fc_four_threshold_recurrence k
    rw [step] at hrec
    have square : n^2 = k^2 + 8*k + 16 := by rw [← step]; ring
    omega

/-- The stronger seeds at 12 through 15 propagate in each residue class. -/
theorem fcFour_residue_lower (n : ℕ) (hn : 12 ≤ n) :
    n^2 + 8 + 2 * ((n % 4 + 1) / 2) ≤ 4 * fcFour n + 3*n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases small : n < 16
    · obtain ⟨h12,h13,h14,h15,_⟩ := frankl_five_certified_lower_bounds
      interval_cases n <;> norm_num <;> omega
    let k := n-4
    have step : k+4 = n := by dsimp [k]; omega
    have h := ih k (by omega) (by omega)
    have hrec := frankl_fc_four_threshold_recurrence k
    rw [step] at hrec
    have square : n^2 = k^2 + 8*k + 16 := by rw [← step]; ring
    omega

/-- Explicit finite bounds, stated without real-valued rounding. -/
theorem fcFour_quadratic (n : ℕ) :
    n^2 + 4 ≤ 4 * fcFour n + 3*n ∧ fcFour n ≤ 18 * n * (n-1) + 1 :=
  ⟨fcFour_lower n, fcFour_upper n⟩

open Filter Asymptotics

/-- Morris's four-uniform asymptotic statement for the original FC threshold. -/
theorem fcFour_theta :
    (fun n : ℕ => (fcFour n : ℝ)) =Θ[atTop] (fun n : ℕ => (n : ℝ)^2) := by
  constructor
  · apply IsBigO.of_bound 18
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [Real.norm_eq_abs, Nat.abs_cast,abs_of_nonneg (sq_nonneg (n : ℝ))]
    have h := fcFour_upper n
    have he : 18*n*(n-1) + 18*n = 18*n^2 := by
      rw [← mul_add_one, Nat.sub_add_cancel hn]
      ring
    have hi : fcFour n ≤ 18*n^2 := by omega
    exact_mod_cast hi
  · apply IsBigO.of_bound 5
    filter_upwards [eventually_ge_atTop 15] with n hn
    simp only [Real.norm_eq_abs, Nat.abs_cast,abs_of_nonneg (sq_nonneg (n : ℝ))]
    have h := fcFour_lower n
    have he : 15*n ≤ n^2 := by rw [sq]; exact Nat.mul_le_mul_right _ hn
    have hi : n^2 ≤ 5 * fcFour n := by omega
    exact_mod_cast hi

end FCAsym

