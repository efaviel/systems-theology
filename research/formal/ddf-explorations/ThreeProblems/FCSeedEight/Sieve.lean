import FCSeedEight.Pattern

/-!
# Exhaustion of the possible triples at a marked point

A cell lists next indices excluded by a fixed earlier subset. Its numerical
witnesses are verified independently of the search. A hash lookup contributes
an exclusion only when the retrieved cell has the requested subset mask.
-/

namespace ThreeProblems.FCSeedEight
open ThreeProblems.FCExact
open ThreeProblems.FCExact.Catalogue
open ThreeProblems.FCSearch.Augment
open ThreeProblems.FCDual
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000

structure Cell where
  pre : Nat
  excluded : Nat
  entries : List Nat
deriving Inhabited

structure Table where
  cells : Array Cell
  slots : Array Nat
  fuel : Nat

private def maskOf : List Nat → Nat
  | [] => 0
  | e::es => 2^(e % 64) ||| maskOf es

def genericCheckCell (f : Nat → Nat → Bool) (c : Cell) : Bool :=
  decide (c.excluded = maskOf c.entries) &&
    c.entries.all (fun e => f (c.pre ||| 2^(e % 64)) (e >>> 6))

def checkEntries (base : List Nat) (t : Table) : Bool := t.cells.toList.all (genericCheckCell (accepts base))

private def seek (t : Table) (u : Nat) : Nat → Nat → Nat
  | 0,_ => 0
  | fuel+1, pos =>
    let p := (t.slots[pos % t.slots.size]?).getD 0
    if p=0 || (t.cells[p-1]?.any fun c => c.pre == u)
      then p else seek t u fuel (pos+1)

def ban (t : Table) (u : Nat) : Nat :=
  match t.cells[(seek t u t.fuel u)-1]? with
  | none => 0
  | some c => if c.pre = u then c.excluded else 0

private def unionBan (t : Table) : List Nat → Nat
  | [] => 0
  | s::ss => ban t s ||| unionBan t ss

private def remaining (width lo : Nat) := (2^width-1) ^^^ (2^lo-1)

private def rangeDone (width blocked lo : Nat) : Bool :=
  let need := remaining width lo
  decide (need &&& blocked = need)

private theorem rangeDone_bit {width blocked lo i : Nat} (hl : lo ≤ i) (hu : i < width)
    (h : rangeDone width blocked lo) : blocked.testBit i = true := by
  have hm : (remaining width lo).testBit i = true := by
    simp only [remaining,Nat.testBit_xor,Nat.testBit_two_pow_sub_one]
    simp [hu,Nat.not_lt_of_ge hl]
  have he := congrArg (fun x : Nat => x.testBit i)
    (of_decide_eq_true h : (remaining width lo) &&& blocked = remaining width lo)
  simpa only [Nat.testBit_and,hm,Bool.true_and] using he

def scanN (width : Nat) (t : Table) : Nat → Nat → List Nat → Bool
  | 0,_,_ => false
  | d+1,lo,subs =>
    let blocked := unionBan t subs
    rangeDone width blocked lo || (List.range' lo (width-lo)).all fun i =>
      blocked.testBit i || scanN width t d (i+1) (subs ++ subs.map (fun s => s ||| 2^i))

private def useMask {α : Type} (m : Nat) (f : Nat → α) : α :=
  match m with
  | 0 => f 0
  | k+1 => f (k+1)

private theorem useMask_eq {α : Type} (m : Nat) (f : Nat → α) : useMask m f = f m := by
  cases m <;> rfl

/-- Evaluate the common exclusion mask before checking a node's children. -/
def scanStrict (width : Nat) (t : Table) : Nat → Nat → List Nat → Bool
  | 0,_,_ => false
  | d+1,lo,subs =>
    useMask (unionBan t subs) fun blocked =>
      rangeDone width blocked lo || (List.range' lo (width-lo)).all fun i =>
        blocked.testBit i || scanStrict width t d (i+1) (subs ++ subs.map (fun s => s ||| 2^i))

theorem scanStrict_eq (width : Nat) (t : Table) (d lo : Nat) (subs : List Nat) :
    scanStrict width t d lo subs = scanN width t d lo subs := by
  induction d generalizing lo subs with
  | zero => rfl
  | succ d ih => simp only [scanStrict,useMask_eq,scanN,ih]

private theorem bit_entry (es : List Nat) (j : Nat) (hb : (maskOf es).testBit j) :
    ∃ e ∈ es, e%64=j := by
  induction es with
  | nil => simp [maskOf] at hb
  | cons e es ih =>
    simp only [maskOf,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hb
    rcases hb with h | h
    · exact ⟨e,List.mem_cons_self,h⟩
    · obtain ⟨x,hx,hi⟩ := ih h
      exact ⟨x,List.mem_cons_of_mem _ hx,hi⟩

private def Holds (live : Nat → Prop) (s : Nat) := ∀ i, s.testBit i = true → live i

private theorem next_holds {live : Nat → Prop} {s i : Nat} (hs : Holds live s) (hi : live i) :
    Holds live (s ||| 2^i) := by
  intro j hj
  rcases (show s.testBit j = true ∨ i=j by simpa [Nat.testBit_two_pow] using hj) with h | rfl
  · exact hs j h
  · exact hi

private theorem ban_false {f : Nat → Nat → Bool} {t : Table} {live : Nat → Prop}
    (ch : t.cells.toList.all (genericCheckCell f))
    (no : ∀ u w, f u w = true → Holds live u → False)
    {s i : Nat} (hs : Holds live s) (hi : live i) : (ban t s).testBit i = false := by
  unfold ban
  cases hc : t.cells[seek t s t.fuel s - 1]? with
  | none => simp
  | some c =>
    by_cases hp : c.pre = s
    · simp only [hp,↓reduceIte]
      have hm : c ∈ t.cells := Array.mem_of_getElem? hc
      have all : ∀ a ∈ t.cells.toList, genericCheckCell f a = true := List.all_eq_true.mp ch
      obtain ⟨he,hv⟩ := Bool.and_eq_true_iff.mp (all c (by simpa using hm))
      have he' : c.excluded = maskOf c.entries := of_decide_eq_true he
      cases hb : c.excluded.testBit i with
      | false => rfl
      | true =>
        obtain ⟨e,hm',hi'⟩ := bit_entry c.entries i (he' ▸ hb)
        have hvalid := List.all_eq_true.mp hv e hm'
        rw [hp,hi'] at hvalid
        exact (no _ _ hvalid (next_holds hs hi)).elim
    · simp [hp]

private theorem union_false {t : Table} (ss : List Nat) {i : Nat}
    (h : ∀ s ∈ ss, (ban t s).testBit i = false) : (unionBan t ss).testBit i = false := by
  induction ss with
  | nil => simp [unionBan]
  | cons s ss ih =>
    simp [unionBan,h s List.mem_cons_self,ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]

private theorem scan_contra {width : Nat} {t : Table} {live : Nat → Prop}
    (exclude : ∀ {s i : Nat}, Holds live s → live i → (ban t s).testBit i = false)
    (L : List Nat) (lo : Nat) (subs : List Nat)
    (sort : L.Pairwise (· < ·)) (bounds : ∀ i ∈ L, lo ≤ i ∧ i < width)
    (used : ∀ i ∈ L, live i) (seen : ∀ s ∈ subs, Holds live s)
    (proof : scanN width t L.length lo subs) : False := by
  induction L generalizing lo subs with
  | nil => simp [scanN] at proof
  | cons i L ih =>
    obtain ⟨hs,ht⟩ := List.pairwise_cons.mp sort
    obtain ⟨hl,hu⟩ := bounds i List.mem_cons_self
    have hin : i ∈ List.range' lo (width-lo) := by
      apply List.mem_range'.mpr
      exact ⟨i-lo,by omega,by omega⟩
    have hlive := used i List.mem_cons_self
    have hf := union_false subs (fun s h => exclude (seen s h) hlive)
    obtain hp | hp := Bool.or_eq_true_iff.mp proof
    · exact Bool.noConfusion ((rangeDone_bit hl hu hp).symm.trans hf)
    have htest := List.all_eq_true.mp hp i hin
    rcases Bool.or_eq_true_iff.mp htest with hbad | hok
    · simp [hf] at hbad
    · apply ih (i+1) _ ht (fun j hj => ⟨hs j hj,(bounds j (List.mem_cons_of_mem _ hj)).2⟩)
        (fun j hj => used j (List.mem_cons_of_mem _ hj)) _ hok
      intro s hs'
      rcases List.mem_append.mp hs' with h | h
      · exact seen s h
      · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
        exact next_holds (seen v hv) hlive

/-- Exhaustion for any verified set of forbidden subsets in the pool. -/
theorem scanN_covered (width : Nat) (t : Table) (d : Nat) (f : Nat → Nat → Bool)
    (cert : t.cells.toList.all (genericCheckCell f)) (ok : scanN width t d 0 [0])
    (live : Nat → Prop) (no : ∀ u w, f u w = true → (∀ i, u.testBit i = true → live i) → False)
    (L : List Nat) (hL : L.Sublist (List.range width)) (hlen : L.length = d)
    (hmarks : ∀ i ∈ L, live i) : False := by
  apply scan_contra (ban_false cert no) L 0 [0] (List.pairwise_lt_range.sublist hL)
    (fun i hi => ⟨Nat.zero_le _,List.mem_range.mp (hL.subset hi)⟩) hmarks _ (hlen ▸ ok)
  intro s hs i hi
  simp only [List.mem_singleton] at hs
  simp [hs] at hi

abbrev scan := scanN 35

/-- Specialization to triples of seven old points. -/
theorem scan_covered (t : Table) (d : Nat) (f : Nat → Nat → Bool)
    (cert : t.cells.toList.all (genericCheckCell f)) (ok : scan t d 0 [0])
    (live : Nat → Prop) (no : ∀ u w, f u w = true → (∀ i, u.testBit i = true → live i) → False)
    (L : List Nat) (hL : L.Sublist (List.range 35)) (hlen : L.length = d)
    (hmarks : ∀ i ∈ L, live i) : False :=
  scanN_covered 35 t d f cert ok live no L hL hlen hmarks

def RowCovered (base : List Nat) (d : Nat) : Prop :=
  ∀ H : Family (Fin 8), H.card = 9 → HasDeficientExtension H →
    (∀ b ∈ base, maskSet 8 b ∈ H) → ∀ L : List Nat, L.Sublist (List.range 35) →
    L.length = d → (∀ i ∈ L, maskSet 8 (vertex pool i) ∈ H) → Covered H Eight.keep9.toList

theorem checked_row {base : List Nat} {d : Nat} (t : Table) (b7 : Bad7) (b8 : Bad8)
    (cert : checkEntries base t) (ok : scan t d 0 [0]) : RowCovered base d := by
  intro H hsize hbad hbase L hL hlen hmarks
  by_contra hn
  let live := fun i => maskSet 8 (vertex pool i) ∈ H
  have no : ∀ u w, accepts base u w = true → Holds live u → False :=
    fun _ _ hw hu => hn (accepts_sound b7 b8 H hsize hbad hbase hu hw)
  exact scan_covered t d _ cert ok live no L hL hlen hmarks

theorem checked_empty {base : List Nat} {w : Nat} (b7 : Bad7) (b8 : Bad8)
    (ok : accepts base 0 w) : RowCovered base 0 := by
  intro H hs hb ho _ _ _ _
  exact accepts_sound b7 b8 H hs hb ho (by intro i h; simp at h) ok

/-- A numerical hash table for repeated exclusions during the search. Each nonempty
slot is validated once against the original table. A missing entry excludes nothing. -/
structure ScanCache where
  width : Nat
  sizePred : Nat
  fuel : Nat
  keys : Nat
  values : Nat

namespace ScanCache

private def digit (c : ScanCache) (board position : Nat) :=
  (board >>> (c.width*position)) % 2^c.width

private def key (c : ScanCache) := c.digit c.keys
private def value (c : ScanCache) := c.digit c.values

def check (c : ScanCache) (t : Table) : Bool :=
  (List.range (c.sizePred+1)).all fun j =>
    useMask (c.key j) fun code => code == 0 || c.value j == ban t (code-1)

private def probe (c : ScanCache) (u : Nat) : Nat → Nat → Nat
  | 0,_ => 0
  | k+1,p =>
    let j := p % (c.sizePred+1)
    useMask (c.key j) fun h =>
      if h=u+1 then c.value j else if h=0 then 0 else probe c u k (p+1)

private theorem probe_ok {c : ScanCache} {t : Table} (hc : c.check t) (u k p : Nat) :
    c.probe u k p = 0 ∨ c.probe u k p = ban t u := by
  induction k generalizing p with
  | zero => exact Or.inl rfl
  | succ k ih =>
    simp only [probe,useMask_eq]
    generalize hj : p % (c.sizePred+1) = j
    have bound : j < c.sizePred+1 := hj ▸ Nat.mod_lt _ (Nat.succ_pos _)
    by_cases hit : c.key j = u+1
    · have good := List.all_eq_true.mp hc j (List.mem_range.mpr bound)
      have val : c.value j = ban t u := by simpa [useMask_eq,hit] using good
      exact Or.inr (by simpa only [ite_eq_left hit] using val)
    · by_cases empty : c.key j = 0
      · left
        simp only [ite_eq_right hit,ite_eq_left empty]
      · simpa only [ite_eq_right hit,ite_eq_right empty] using ih (p+1)

private def read (c : ScanCache) (u : Nat) := c.probe u c.fuel u

private def combine (c : ScanCache) : List Nat → Nat
  | [] => 0
  | s::ss => c.read s ||| combine c ss

private theorem combine_ok {c : ScanCache} {t : Table} (hc : c.check t)
    (ss : List Nat) (i : Nat) (h : (c.combine ss).testBit i = true) :
    (unionBan t ss).testBit i = true := by
  induction ss with
  | nil => exact h
  | cons s ss ih =>
    simp only [combine,unionBan,Nat.testBit_or,Bool.or_eq_true] at h ⊢
    rcases h with hs | hs
    · rcases probe_ok hc s c.fuel s with hz | he
      · change (c.probe s c.fuel s).testBit i = true at hs
        simp [hz] at hs
      · left
        simpa only [read,he] using hs
    · exact Or.inr (ih hs)

private theorem done_mono {width lo a b : Nat}
    (bits : ∀ i, a.testBit i = true → b.testBit i = true)
    (h : rangeDone width a lo) : rangeDone width b lo := by
  apply decide_eq_true
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  cases hbit : (remaining width lo).testBit i with
  | false => rfl
  | true =>
    have same := congrArg (fun n : Nat => n.testBit i)
      (of_decide_eq_true h : remaining width lo &&& a = remaining width lo)
    have ha : a.testBit i = true := by
      simpa only [Nat.testBit_and,hbit,Bool.true_and] using same
    exact bits i ha

def run (c : ScanCache) (width : Nat) : Nat → Nat → List Nat → Bool
  | 0,_,_ => false
  | d+1,lo,ss =>
    useMask (c.combine ss) fun blocked =>
      rangeDone width blocked lo || (List.range' lo (width-lo)).all fun i =>
        blocked.testBit i || run c width d (i+1) (ss ++ ss.map (fun s => s ||| 2^i))

theorem sound {c : ScanCache} {t : Table} (hc : c.check t) (width d lo : Nat)
    (ss : List Nat) (result : c.run width d lo ss) : scanN width t d lo ss := by
  induction d generalizing lo ss with
  | zero => exact result
  | succ d ih =>
    simp only [run,useMask_eq,Bool.or_eq_true] at result
    simp only [scanN,Bool.or_eq_true]
    rcases result with finished | children
    · exact Or.inl (done_mono (combine_ok hc ss) finished)
    · right
      apply List.all_eq_true.mpr
      intro i hi
      obtain banned | child := Bool.or_eq_true_iff.mp (List.all_eq_true.mp children i hi)
      · exact Bool.or_eq_true_iff.mpr (Or.inl (combine_ok hc ss i banned))
      · exact Bool.or_eq_true_iff.mpr (Or.inr (ih _ _ child))

end ScanCache

end ThreeProblems.FCSeedEight
