import DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks

/-!
# A kernel-checked cover of the small strict orders

In a linear extension, removing the last vertex gives a smaller order.
The vertices below the removed vertex form a down-set. We test every possible
subset of a representative of the smaller order. A certificate either points
to a failure of down-closure or gives a representative and a permutation.
No uniqueness, validity or completeness of the proposed tables is assumed.
-/

namespace DeckFour

open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

/-- Byte j contains the incidences i < j of a proposed representative. -/
def edge (a i j : ℕ) : Bool := a.testBit (8*j+i)

def rel (n a : ℕ) (i j : Fin n) : Prop := edge a i.val j.val = true

instance (n a : ℕ) : DecidableRel (rel n a) := fun i j =>
  inferInstanceAs (Decidable (edge a i.val j.val = true))

def upto : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n+1, p => p n && upto n p

theorem upto_sound {n : ℕ} {p : ℕ → Bool} (h : upto n p = true) (i : Fin n) :
    p i.val = true := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [upto, Bool.and_eq_true] at h
    by_cases hi : i.val = n
    · exact hi.symm ▸ h.1
    · exact ih h.2 ⟨i.val, by omega⟩

def slot (p i : ℕ) : ℕ := (p >>> (3*i)) % 8

def isoCheck (n : ℕ) (r s : ℕ → ℕ → Bool) (p : ℕ) : Bool :=
  upto n fun i =>
    let k := slot p i
    decide (k < n) && upto n fun j =>
      let l := slot p j
      (i == j || k != l) && (r i j == s k l)

theorem isoCheck_sound {n p : ℕ} {r s : ℕ → ℕ → Bool} (h : isoCheck n r s p = true) :
    Nonempty ((fun i j : Fin n => r i.val j.val = true) ≃r
      (fun i j : Fin n => s i.val j.val = true)) := by
  unfold isoCheck at h
  have h₁ (i : Fin n) := Bool.and_eq_true_iff.mp (upto_sound h i)
  let f : Fin n → Fin n := fun i => ⟨slot p i.val, of_decide_eq_true (h₁ i).1⟩
  have h₂ (i j : Fin n) := Bool.and_eq_true_iff.mp (upto_sound (h₁ i).2 j)
  have inj : Function.Injective f := by
    intro i j hij
    have he : slot p i.val = slot p j.val := congrArg Fin.val hij
    have hne := (h₂ i j).1
    simp [he] at hne
    exact Fin.ext hne
  let e := Equiv.ofBijective f ⟨inj, Finite.injective_iff_surjective.mp inj⟩
  refine ⟨⟨e, @fun i j => ?_⟩⟩
  exact Iff.of_eq (congrArg (· = true) (eq_of_beq (h₂ i j).2).symm)

/-- Tables are split into short blocks for random access during reduction.
The low 56 bits of each entry give the relation. The rest encode witnesses
for the next step, with one 32-bit word per trial subset. -/
abbrev Table := List (List ℕ)

def code (z : ℕ) := z % 2^56

def fallback (t : Table) := (t.headD []).headD 0

def pick (t : Table) (i : ℕ) := ((t.getD (i / 48) []).getD (i % 48) (fallback t))

theorem pick_mem {t : Table} (hz : fallback t ∈ t.flatten) (i : ℕ) : pick t i ∈ t.flatten := by
  unfold pick
  simp only [List.getD_eq_getElem?_getD]
  cases h : t[i / 48]? with
  | none => simpa using hz
  | some row =>
    simp only [Option.getD_some]
    cases h' : row[i % 48]? with
    | none => exact hz
    | some a => exact List.mem_flatten.mpr ⟨row, List.mem_of_getElem? h, List.mem_of_getElem? h'⟩

def extEdge (n a x i j : ℕ) : Bool :=
  if i == n then false else if j == n then x.testBit i else edge a i j

def test (n a x : ℕ) (t : Table) (w : ℕ) : Bool :=
  if w < 64 then
    let i := w % 8
    let j := w / 8
    decide (i < n) && decide (j < n) && edge a i j && x.testBit j && !x.testBit i
  else
    let b := code (pick t ((w >>> 21) - 1))
    isoCheck (n+1) (extEdge n a x) (edge b) w

def rowCheck (n : ℕ) (t : Table) (z : ℕ) : Bool :=
  upto (2^n) fun x => test n (code z) x t ((z >>> (56+32*x)) % 2^32)

def Covers (n : ℕ) (t : Table) : Prop :=
  ∀ r : Fin n → Fin n → Prop, (∀ i j, r i j → i < j) →
    (∀ i j k, r i j → r j k → r i k) →
    ∃ z ∈ t.flatten, Nonempty (r ≃r rel n (code z))

private theorem mask_exists (n : ℕ) (f : Fin n → Bool) :
    ∃ x < 2^n, ∀ i : Fin n, x.testBit i.val = f i := by
  induction n with
  | zero => exact ⟨0, by decide, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨x,hx,H⟩ := ih (fun i => f i.succ)
    refine ⟨Nat.bit (f 0) x, Nat.bit_lt_two_pow_succ_iff.mpr hx, ?_⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact Nat.testBit_bit_zero _ _
    · exact (Nat.testBit_bit_succ _ _ _).trans (H j)

private def liftPerm {n : ℕ} (e : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) where
  toFun := Fin.lastCases (Fin.last n) (fun i => (e i).castSucc)
  invFun := Fin.lastCases (Fin.last n) (fun i => (e.symm i).castSucc)
  left_inv i := by induction i using Fin.lastCases <;> simp
  right_inv i := by induction i using Fin.lastCases <;> simp

theorem extend_cover {n : ℕ} {s t : Table} (hs : Covers n s) (hz : fallback t ∈ t.flatten)
    (hc : s.flatten.all (rowCheck n t) = true) : Covers (n+1) t := by
  classical
  intro r hu ht
  let q (i j : Fin n) := r i.castSucc j.castSucc
  obtain ⟨z,hz',⟨e⟩⟩ := hs q (fun i j h => by simpa using hu _ _ h)
    (fun _ _ _ h h' => ht _ _ _ h h')
  let f (i : Fin n) := r (e.symm i).castSucc (Fin.last n)
  obtain ⟨x,hx,hf⟩ := mask_exists n (fun i => decide (f i))
  have hfi (i : Fin n) : x.testBit i.val = true ↔ f i := by rw [hf, decide_eq_true_eq]
  have hdown (i j : Fin n) (hr : rel n (code z) i j) (hj : x.testBit j.val = true) :
      x.testBit i.val = true :=
    (hfi i).mpr (ht _ _ _ (e.symm.map_rel_iff.mpr hr) ((hfi j).mp hj))
  have hr := List.all_eq_true.mp hc z hz'
  unfold rowCheck at hr
  have hw := upto_sound hr ⟨x,hx⟩
  dsimp only at hw
  unfold test at hw
  split at hw
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
    obtain ⟨⟨⟨⟨hi,hj⟩,hed⟩,hm⟩,hn⟩ := hw
    have hbad := hdown ⟨_,hi⟩ ⟨_,hj⟩ hed hm
    simp only [hbad, Bool.not_true, Bool.false_eq_true] at hn
  · obtain ⟨g⟩ := isoCheck_sound hw
    refine ⟨_, pick_mem hz _, ⟨RelIso.trans ⟨liftPerm e.toEquiv, @fun i j => ?_⟩ g⟩⟩
    induction i using Fin.lastCases with
    | last =>
      have hn : ¬r (Fin.last n) j := fun h =>
        (not_lt_of_ge (Fin.le_last j)) (hu _ _ h)
      simp [liftPerm, extEdge, hn]
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        have he := hfi (e i)
        simp only [f, RelIso.symm_apply_apply] at he
        simpa [liftPerm, extEdge, ne_of_lt (e i).isLt] using he
      | cast j =>
        simpa [liftPerm, extEdge, ne_of_lt (e i).isLt, ne_of_lt (e j).isLt, rel, q] using
          (e.map_rel_iff (a := i) (b := j))

end DeckFour
