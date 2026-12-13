import Mathlib.Computability.RE
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Finset.Option
import Mathlib.InformationTheory.Coding.Kraft
import Mathlib.InformationTheory.Coding.KraftMcMillan
import Mathlib.Tactic.Positivity

/-!
# Binary descriptions, incompressibility and effective lower bounds

The counting results apply to every description machine. The computability
results use a fixed compiler prefix for each partial recursive decoder.
-/

namespace DDF.FrontierDiscovery.AlgorithmicInformationKolmogorovIncompressibility

open Finset
open scoped BigOperators

abbrev Word := List Bool
abbrev Machine := Word → Option Word

/-- A codeword can prefix another codeword only when the two coincide. -/
abbrev IsPrefixFree (S : Finset Word) := InformationTheory.IsPrefixFree (S : Set Word)

/-- The finite binary Kraft inequality, including the singleton empty codeword. -/
theorem kraft_inequality_prefix_free (S : Finset Word) (h : IsPrefixFree S) :
    ∑ w ∈ S, (2 : ℝ) ^ (-(w.length : ℤ)) ≤ 1 := by
  simpa [zpow_neg, inv_pow] using h.finsetSum_one_div_card_pow_length_le_one

/-- Unique decodability of concatenations suffices for the same dyadic bound. -/
theorem kraft_mcmillan (S : Finset Word)
    (h : InformationTheory.IsUniquelyDecodable (S : Set Word)) :
    ∑ w ∈ S, (2 : ℝ) ^ (-(w.length : ℤ)) ≤ 1 := by
  simpa [zpow_neg, inv_pow] using h.finsetSum_one_div_card_pow_length_le_one

/-- The infimum of successful program lengths. An empty fiber has value infinity. -/
noncomputable def K (U : Machine) (x : Word) : ℕ∞ :=
  ⨅ p : {p : Word // U p = some x}, (p.val.length : ℕ∞)

theorem K_le_length {U : Machine} {p x : Word} (h : U p = some x) :
    K U x ≤ p.length :=
  iInf_le (fun q : {q : Word // U q = some x} ↦ (q.val.length : ℕ∞)) ⟨p, h⟩

theorem le_K_iff {U : Machine} {x : Word} {k : ℕ} :
    (k : ℕ∞) ≤ K U x ↔ ∀ p, U p = some x → k ≤ p.length := by
  constructor
  · intro h p hp
    exact ENat.natCast_le_natCast.mp (h.trans (K_le_length hp))
  · intro h
    exact le_iInf fun p ↦ ENat.natCast_le_natCast.mpr (h p.val p.property)

theorem K_eq_top_iff {U : Machine} {x : Word} :
    K U x = ⊤ ↔ ¬ ∃ p, U p = some x := by
  rw [K, ENat.iInf_natCast_eq_top]
  simp [isEmpty_iff]

/-- The entire binary level of depth `n`, enumerated without repetition. -/
def wordsOfLength (n : ℕ) : Finset Word :=
  univ.map ⟨fun p : List.Vector Bool n ↦ p.val, Subtype.val_injective⟩

@[simp] theorem mem_wordsOfLength {x : Word} {n : ℕ} :
    x ∈ wordsOfLength n ↔ x.length = n := by
  constructor
  · intro h
    obtain ⟨p, _, rfl⟩ := mem_map.mp h
    exact p.property
  · intro h
    exact mem_map.mpr ⟨⟨x, h⟩, mem_univ _, rfl⟩

@[simp] theorem card_wordsOfLength (n : ℕ) : (wordsOfLength n).card = 2 ^ n := by
  simp [wordsOfLength]

/-- All programs strictly shorter than the cutoff. -/
def shortPrograms : ℕ → Finset Word
  | 0 => ∅
  | k + 1 => shortPrograms k ∪ wordsOfLength k

@[simp] theorem mem_shortPrograms {p : Word} {k : ℕ} :
    p ∈ shortPrograms k ↔ p.length < k := by
  induction k with
  | zero => simp [shortPrograms]
  | succ k ih => simp only [shortPrograms, mem_union, ih, mem_wordsOfLength]; omega

theorem card_shortPrograms (k : ℕ) : (shortPrograms k).card = 2 ^ k - 1 := by
  induction k with
  | zero => simp [shortPrograms]
  | succ k ih =>
    have hd : Disjoint (shortPrograms k) (wordsOfLength k) :=
      disjoint_left.mpr fun _ hp hq ↦ (mem_shortPrograms.mp hp).ne (mem_wordsOfLength.mp hq)
    rw [shortPrograms, card_union_of_disjoint hd, ih, card_wordsOfLength, pow_succ]
    have : 0 < 2 ^ k := Nat.two_pow_pos k
    omega

/-- Outputs left on level `n` after removing the range of all short programs. -/
def incompressibleWords (U : Machine) (n k : ℕ) : Finset Word :=
  wordsOfLength n \ ((shortPrograms k).image U).eraseNone

theorem mem_incompressibleWords {U : Machine} {x : Word} {n k : ℕ} :
    x ∈ incompressibleWords U n k ↔ x.length = n ∧ (k : ℕ∞) ≤ K U x := by
  simp [incompressibleWords, le_K_iff]
  grind

private theorem counting_budget (U : Machine) (n k : ℕ) :
    2 ^ n ≤ (incompressibleWords U n k).card + (2 ^ k - 1) := by
  have h := card_le_card_sdiff_add_card (s := wordsOfLength n)
    (t := ((shortPrograms k).image U).eraseNone)
  have hu := (card_eraseNone_le ((shortPrograms k).image U)).trans card_image_le
  rw [card_shortPrograms] at hu
  exact (card_wordsOfLength n ▸ h).trans (Nat.add_le_add_left hu _)

/-- At most one distinct output per program of length below `n - c`. -/
theorem exists_incompressible_string (U : Machine) (n c : ℕ) :
    2 ^ n - (2 ^ (n - c) - 1) ≤ (incompressibleWords U n (n - c)).card := by
  have := counting_budget U n (n - c)
  omega

theorem exists_incompressible_of_length (U : Machine) (n : ℕ) :
    ∃ x, x.length = n ∧ (n : ℕ∞) ≤ K U x := by
  have h := counting_budget U n n
  have hp : 0 < 2 ^ n := Nat.two_pow_pos n
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (incompressibleWords U n n).card by omega)
  exact ⟨x, mem_incompressibleWords.mp hx⟩

/-- For each level and saving, some machine attains the integer bound exactly. -/
theorem incompressible_count_sharp (n c : ℕ) :
    ∃ U : Machine, (incompressibleWords U n (n - c)).card = 2 ^ n - (2 ^ (n - c) - 1) := by
  let k := n - c
  have capacity : (shortPrograms k).card ≤ (wordsOfLength n).card := by
    rw [card_shortPrograms, card_wordsOfLength]
    exact (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le n c))
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥(shortPrograms k) ≤ Fintype.card ↥(wordsOfLength n) by simpa using capacity)
  let U : Machine := fun p ↦ if hp : p ∈ shortPrograms k then some (e ⟨p, hp⟩).val else none
  let outputs := (shortPrograms k).attach.map (e.trans (Function.Embedding.subtype _))
  have range_eq : ((shortPrograms k).image U).eraseNone = outputs := by
    ext x
    rw [mem_eraseNone, mem_image, mem_map]
    constructor
    · rintro ⟨p, hp, hpx⟩
      refine ⟨⟨p, hp⟩, mem_attach _ _, ?_⟩
      change (e ⟨p, hp⟩).val = x
      simpa only [U, dite_eq_left hp, Option.some.injEq] using hpx
    · rintro ⟨p, _, rfl⟩
      exact ⟨p.val, p.property, dite_eq_left p.property⟩
  have contained : outputs ⊆ wordsOfLength n := by
    intro x hx
    obtain ⟨p, _, rfl⟩ := mem_map.mp hx
    exact (e p).property
  refine ⟨U, ?_⟩
  change (wordsOfLength n \ ((shortPrograms k).image U).eraseNone).card = _
  rw [range_eq, card_sdiff_of_subset contained, card_wordsOfLength]
  simp [outputs, card_shortPrograms, k]

/-- The uniform fraction on the whole level, also valid for `c > n`. -/
theorem incompressible_fraction (U : Machine) (n c : ℕ) :
    1 - (2 : ℝ) ^ (-(c : ℤ)) ≤ (incompressibleWords U n (n - c)).card / (2 : ℝ) ^ n := by
  have budget := counting_budget U n (n - c)
  have pos : 0 < (2 : ℝ) ^ n := by positivity
  rw [le_div_iff₀ pos, zpow_neg, zpow_natCast, sub_mul, one_mul]
  by_cases hc : c ≤ n
  · have hr : (2 : ℝ) ^ n ≤ (incompressibleWords U n (n - c)).card + (2 : ℝ) ^ (n - c) := by
      have hs := budget.trans (Nat.add_le_add_left (Nat.sub_le (2 ^ (n - c)) 1) _)
      exact_mod_cast hs
    have he : (2 : ℝ) ^ n = 2 ^ c * 2 ^ (n - c) := by
      rw [← pow_add, Nat.add_sub_of_le hc]
    rwa [he, inv_mul_cancel_left₀ (ne_of_gt (by positivity)), ← he, sub_le_iff_le_add]
  · have hk : n - c = 0 := by omega
    rw [hk] at budget ⊢
    simp at budget
    have hr : (2 : ℝ) ^ n ≤ (incompressibleWords U n 0).card := by exact_mod_cast budget
    exact (sub_le_self _ (by positivity)).trans hr

/-! ## A universal partial recursive interpreter on binary words -/

open Encodable (encode decode)
open Denumerable (ofNat)
open Nat.Partrec (Code)

/-- Compiling a decoder costs a fixed binary header, independent of its input. -/
def IsUniversal (U : Machine) : Prop :=
  ∀ M : Word → Part Word, Partrec M → ∃ h : Word, ∀ p, Part.ofOption (U (h ++ p)) = M p

/-- A run of ones followed by a zero selects a partial recursive code.
The remaining bits are the input to that code. -/
def runUniversal (w : Word) : Part Word :=
  let code := ofNat Code (w.takeWhile id).length
  let data := (w.dropWhile id).tail
  (code.eval (encode data)).bind fun i ↦ Part.ofOption (decode (α := Word) i)

/-- The interpreter has a partial recursive execution semantics. -/
theorem runUniversal_partrec : Partrec runUniversal := by
  have codeIndex := (Computable.ofNat Code).comp
    (Computable.list_length.comp (Primrec.list_takeWhile (α := Bool) Primrec.id).to_comp)
  have data := Primrec.list_tail.comp (Primrec.list_dropWhile (α := Bool) Primrec.id)
  exact (Code.eval_part.comp codeIndex (Computable.encode.comp data.to_comp)).bind
    ((Computable.decode.comp Computable.snd).ofOption.to₂)

/-- The extensional option records precisely the result of a halting run. -/
noncomputable def universalMachine (w : Word) : Option Word := by
  classical
  exact (runUniversal w).toOption

theorem universalMachine_isUniversal : IsUniversal universalMachine := by
  intro M hM
  obtain ⟨e, he⟩ := Code.exists_code.mp hM
  refine ⟨List.replicate (encode e) true ++ [false], fun p ↦ ?_⟩
  have parse (j : ℕ) :
      ((List.replicate j true ++ false :: p).takeWhile id).length = j ∧
      ((List.replicate j true ++ false :: p).dropWhile id).tail = p := by
    induction j with
    | zero => simp
    | succ j _ => simp [List.replicate_succ]
  have run : e.eval (encode p) = (M p).map encode := by
    simpa using congrFun he (encode p)
  rw [universalMachine, Part.of_toOption]
  simp only [List.append_assoc, List.singleton_append, runUniversal, (parse _).1,
    (parse _).2, Denumerable.ofNat_encode, run]
  rcases Part.eq_none_or_eq_some (M p) with hp | ⟨x, hp⟩ <;> simp [hp]

/-- The identity decoder gives a finite description of every word. -/
theorem IsUniversal.K_ne_top {U : Machine} (hU : IsUniversal U) (x : Word) :
    K U x ≠ ⊤ := by
  obtain ⟨h, hh⟩ := hU Part.some Partrec.some
  have hx : U (h ++ x) = some x := Part.mem_ofOption.mp ((hh x).symm ▸ Part.mem_some x)
  exact fun ht ↦ (K_eq_top_iff.mp ht) ⟨_, hx⟩

private def enumerate (i : ℕ) : Word := (decode (α := Word) i).getD []

private theorem computable_enumerate : Computable enumerate :=
  Primrec.option_getD.to_comp.comp Computable.decode (Computable.const [])

/-- An effective, unbounded proposed lower bound allows effective selection
of a word above any given threshold, by least-index search. -/
private theorem berry_selection {f : Word → ℕ} (hf : Computable f)
    (hu : ∀ t, ∃ x, t < f x) :
    ∃ g : ℕ → Word, Computable g ∧ ∀ t, t < f (g t) := by
  have hits (t : ℕ) : ∃ i, t < f (enumerate i) := by
    obtain ⟨x, hx⟩ := hu t
    exact ⟨encode x, by simpa [enumerate] using hx⟩
  have test : ComputablePred (fun q : ℕ × ℕ ↦ q.1 < f (enumerate q.2)) :=
    (Primrec.nat_lt.decide.to_comp.comp Computable.fst
      (hf.comp (computable_enumerate.comp Computable.snd))).computablePred
  exact ⟨fun t ↦ enumerate (Nat.find (hits t)),
    computable_enumerate.comp (Computable.find test hits), fun t ↦ Nat.find_spec (hits t)⟩

/-- Berry diagonalization: a computable lower bound for universal complexity is bounded. -/
theorem computable_lower_bound_bounded {U : Machine} (hU : IsUniversal U)
    {f : Word → ℕ} (hf : Computable f) (hl : ∀ x, (f x : ℕ∞) ≤ K U x) :
    ∃ b : ℕ, ∀ x, f x ≤ b := by
  by_contra! hu
  obtain ⟨g, hg, high⟩ := berry_selection hf hu
  let M (p : Word) := g (p.length + p.length)
  have hm : Computable M :=
    hg.comp (Primrec.nat_add.to_comp.comp Computable.list_length Computable.list_length)
  obtain ⟨h, hh⟩ := hU (fun p ↦ Part.some (M p)) hm
  let p : Word := List.replicate h.length false
  have run : U (h ++ p) = some (M p) :=
    Part.mem_ofOption.mp ((hh p).symm ▸ Part.mem_some _)
  have upper := ENat.natCast_le_natCast.mp ((hl (M p)).trans (K_le_length run))
  have lower := high (p.length + p.length)
  change p.length + p.length < f (M p) at lower
  simp only [List.length_append, p, List.length_replicate] at upper lower
  omega

/-- No total computable natural-valued function agrees everywhere with universal complexity. -/
theorem kolmogorov_not_computable {U : Machine} (hU : IsUniversal U) :
    ¬ ∃ f : Word → ℕ, Computable f ∧ ∀ x, (f x : ℕ∞) = K U x := by
  rintro ⟨f, hf, he⟩
  obtain ⟨b, hb⟩ := computable_lower_bound_bounded hU hf (fun x ↦ (he x).le)
  obtain ⟨x, _, hx⟩ := exists_incompressible_of_length U (b + 1)
  rw [← he x] at hx
  exact (Nat.not_succ_le_self b) ((ENat.natCast_le_natCast.mp hx).trans (hb x))

/-- The natural-valued complexity of the explicit interpreter is uncomputable. -/
theorem universal_complexity_not_computable :
    ¬ Computable (fun x ↦ (K universalMachine x).toNat) := by
  intro h
  exact kolmogorov_not_computable universalMachine_isUniversal
    ⟨_, h, fun x ↦ ENat.natCast_toNat (universalMachine_isUniversal.K_ne_top x)⟩

end DDF.FrontierDiscovery.AlgorithmicInformationKolmogorovIncompressibility
