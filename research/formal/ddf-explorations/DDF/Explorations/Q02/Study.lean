import DDF.Reality.SilhouetteIdentifiability

/-!
# What would a recorder have heard at Pentecost?

Acts 2:1-13. What language would a recording device have captured? Could a
single public event give each listener a specific native language while all
public records remain consistent? Could there be no single determinate spoken
language prior to reception?

**My reading.** Put the device near one of the Galileans and I would first
expect to hear actual speech in a tongue the Spirit enabled that speaker to
use. Put it in the crowd and I would expect a local mixture, conceivably with
several recognizable languages. Acts supplies no name for the language of
that first voice. It promises nothing about what a stranger playing the
record tomorrow would understand. I would leave room for a more intimate
gift too. Imagine recognizing the turn of phrase you first heard at home,
then realizing that the Galilean beside your neighbor is praising the same
God. The sign can reach someone personally without requiring a different
past for each person.

**Why give the speakers priority?** The sound like wind fills the house
(v. 2). The appearances like fire are distributed to each (v. 3). The
Spirit gives utterance and they begin to speak in other tongues (v. 4).
The crowd hears *them speaking*, each in the dialect of birth (vv. 6-8).
The two distributions to "each" give no one-to-one matching of mouths
to ears. Neither one syllable in unison nor every speaker addressing every
person in every language is required. The list of origins includes visitors
and proselytes. It supplies no count of distinct acoustic codes. What the
witnesses recognize concerns God's mighty deeds (v. 11). They can still
wonder what the sign means (v. 12). The wine taunt (v. 13) does not report
a failed hearing test. Peter's subsequent address is a different question.

**Babel.** In Greek Genesis 11:7, confusion is ordered so each will fail to
hear the neighbor. In Acts 2:6 the crowd is bewildered (συνεχύθη) *because*
each hears. That echo suggests a reversal in access while the plurality of
mother tongues survives. The people at Babel seek a name for themselves.
Here people from many places recognize the works of God. A common object
of praise leaves room for distinct words, propositions and responses.
The model's single recoverable content is a stronger test case than that
textual minimum.

**Experiment.** Below, two isolated sources contribute two rational samples
each. A pickup adds them with known gains. This is a deliberately ideal
linear experiment, with no delay, clipping or unknown room response. Three
small signal vocabularies are fixed before looking at a source. Hearing uses
projection or sign change on the public samples. No listener receives the
source parameter. `public_experience` verifies the content of each rendering,
including a third form absent from both mouths in the two-language case.
`source_boundary` gives infinitely many alternatives in rational proportion.
At the endpoints two distinct conventional forms are really spoken. Inside,
each source can contribute real, content-sensitive sound while neither
isolated source need be a word in any of the three conventions. All give
the very same central recording, every native hearing and every later
report based on that hearing. Restricting the audience to the first two
profiles also gives a plain case of selecting already spoken forms.

This distinguishes three claims. No single tongue for the whole crowd is
easy. No ordinary native word on *any isolated voice* is coherent in this
model, but reads v. 4 more heavily as speech completed in address. I favor
the two genuinely speaking sources with room for gifted reception. An
ontologically indeterminate past does not follow. Every sample here is
determinate. A bare listener-side replacement of ordinary, unchanged speech
would leave the express gift to the speakers unexplained.

**What could distinguish the accounts?** Swapping listeners can rule out a
fixed seat assignment while leaving the two source accounts tied. A later
replay needs the listener's access to be reproducible from the stored data.
With one balanced reference pickup, a single additional pickup of unequal
gains is necessary and sufficient even to classify the presence of an
ordinary word over arbitrary source pairs. This is a use of DDF's
`Room` and `identifiable_iff_const_on_classes`. Exact inversion has a serious
limit. With any finite array and positive tolerance there are conventional
and nonconventional pairs within that tolerance even at fixed content.
Testing would need isolated tracks, calibrated gains, language judgments
fixed independently and a margin against error. No such data are given.

**Information cost.** Fix the candidate contents and target native
renderings independently. The exact simultaneous resources for one common
record and content-independent hearing profiles are the numbers of
distinct columns and rows of that table. DDF's factorization theorem gives
one joint reader when both bounds hold. For k distinguishable contents and
n recipients with faithful vocabularies, one common content costs k tape
states. Arbitrary independent contents cost k^n. Prior information correlated
with the particular content can change the bound. A group difference below
lets two hearers recover complementary parts from one symbol. A single
observed episode alone gives no counterfactual vocabulary size. None of
these existence results explains how someone learns a grammar, measures a
miracle, or places a bound on the Spirit.

Primary texts, Acts 2:1-13 in Greek and English and Genesis 11:1-9 in Greek
and English

* https://www.biblegateway.com/passage/?search=Acts+2%3A1-13&version=SBLGNT
* https://www.biblegateway.com/passage/?search=Acts+2%3A1-13&version=WEB
* https://biblehub.com/sepd/genesis/11.htm
* https://bible.usccb.org/bible/genesis/11

DDF source correspondence in `DDF.Sources.ScriptureExpJohnActs` includes
`SRC.SE7.ACTS.2.1-21` and the contested readings
`R.SE7.ACTS2.MULTILINGUAL_BABEL_REVERSAL` and
`R.SE7.ACTS2.XENOLALIA_VS_HEARING_MIRACLE`. The following proofs take
neither reading as a hypothesis.
-/

namespace DDF.Explorations.Q02

open DDF.Reality.SilhouetteIdentifiability
open DDF.Foundations.ModalAndOntology
open scoped Classical

/-! ## The sources, the record, access, and report -/

abbrev Wave := ℚ × ℚ
abbrev Scene := Wave × Wave
abbrev Pickup := ℚ × ℚ

def capture (g : Pickup) (s : Scene) : Wave :=
  (g.1 * s.1.1 + g.2 * s.2.1, g.1 * s.1.2 + g.2 * s.2.2)

def central : Pickup := (1, 1)

inductive Dialect where
  | first | second | third
  deriving DecidableEq

/-- A small public lexicon. Only positive arguments count as words. -/
def word : Dialect → ℚ → Wave
  | .first, m => (m, 0)
  | .second, m => (0, m)
  | .third, m => (m, -m)

def Conventional (w : Wave) : Prop := ∃ d m, 0 < m ∧ w = word d m

def HasWord (s : Scene) : Prop := Conventional s.1 ∨ Conventional s.2

/-- These operators know only the profile and their two input samples. -/
def hear : Dialect → Wave → Wave
  | .first, w => (w.1, 0)
  | .second, w => (0, w.2)
  | .third, w => (w.1, -w.2)

def content (w : Wave) : ℚ := max w.1 w.2

def sources (t m : ℚ) : Scene :=
  ((t * m, (1 - t) * m), ((1 - t) * m, t * m))

theorem central_tape (t m : ℚ) : capture central (sources t m) = (m, m) := by
  ext <;> simp [capture, central, sources] <;> ring

theorem lexical_test (a b : ℚ) (sum : 0 < a + b) :
    Conventional (a, b) ↔ a = 0 ∨ b = 0 := by
  constructor
  · rintro ⟨d, m, _, eq⟩
    cases d <;> simp [word] at eq
    · exact Or.inr eq.2
    · exact Or.inl eq.1
    · exfalso
      linarith [eq.1, eq.2]
  · rintro (rfl | rfl)
    · exact ⟨.second, b, by simpa using sum, rfl⟩
    · exact ⟨.first, a, by simpa using sum, rfl⟩

theorem source_boundary (t m : ℚ) (hm : 0 < m) :
    HasWord (sources t m) ↔ t = 0 ∨ t = 1 := by
  have pos : 0 < t * m + (1 - t) * m := by linarith
  have rev : 0 < (1 - t) * m + t * m := by linarith
  change Conventional (_, _) ∨ Conventional (_, _) ↔ _
  rw [lexical_test _ _ pos, lexical_test _ _ rev]
  simp only [mul_eq_zero, hm.ne', or_false, sub_eq_zero, eq_comm (a := (1 : ℚ))]
  tauto

theorem public_experience (t m : ℚ) (hm : 0 < m) :
    ¬ Conventional (capture central (sources t m)) ∧
    ∀ d, hear d (capture central (sources t m)) = word d m ∧
      content (hear d (capture central (sources t m))) = m := by
  rw [central_tape, lexical_test m m (by linarith)]
  refine ⟨fun h => hm.ne' (h.elim id id), ?_⟩
  intro d
  cases d <;> simp [hear, word, content, hm.le,
    show -m ≤ m by linarith]

/-- The two endpoint speakers use distinct conventional words. The third
rendering is truly absent from both isolated streams. -/
theorem hybrid (m : ℚ) (hm : 0 < m) :
    sources 1 m = (word .first m, word .second m) ∧
    hear .third (capture central (sources 1 m)) = word .third m ∧
    word .third m ≠ (sources 1 m).1 ∧ word .third m ≠ (sources 1 m).2 := by
  rw [central_tape]
  simp [sources, word, hear, hm.ne']

/-- Isolate either endpoint speaker and the third hearing fails. It needs
both samples. Even the interior alternatives retain the payload per source. -/
theorem contributions (t m : ℚ) (hm : 0 < m) :
    hear .third (word .first m) ≠ word .third m ∧
    hear .third (word .second m) ≠ word .third m ∧
    (sources t m).1.1 + (sources t m).1.2 = m ∧
    (sources t m).2.1 + (sources t m).2.2 = m := by
  simp [hear, word, sources, hm.ne', Ne.symm hm.ne']
  constructor <;> ring

/-- Even an arbitrary witness-specific reporting rule, possibly mocking or
unfaithful, has the same inputs for every blend with the same content. -/
def dossier {I R : Type} (profile : I → Dialect) (say : I → Wave → R) (s : Scene) :
    Wave × (I → R) :=
  (capture central s, fun i => say i (hear (profile i) (capture central s)))

theorem same_dossier {I R : Type} (profile : I → Dialect) (say : I → Wave → R)
    (t u m : ℚ) :
    dossier profile say (sources t m) = dossier profile say (sources u m) := by
  simp only [dossier, central_tape]

theorem distinct_words (m : ℚ) (hm : 0 < m) :
    Function.Injective (fun d => word d m) := by
  intro d e h
  cases d <;> cases e <;> simp_all [word, hm.ne', Ne.symm hm.ne']

/-- A fixed output at each seat fits both seatings exactly when the
permutation preserves profiles. A personal decoder can simply move. -/
theorem seating_iff {I : Type} (p : I → Dialect) (σ : Equiv.Perm I)
    (m : ℚ) (hm : 0 < m) :
    (∃ fixed : I → Wave, ∀ i, fixed i = word (p i) m ∧ fixed i = word (p (σ i)) m) ↔
      ∀ i, p i = p (σ i) := by
  constructor
  · rintro ⟨fixed, h⟩ i
    exact distinct_words m hm ((h i).1.symm.trans (h i).2)
  · intro h
    exact ⟨fun i => word (p i) m, fun i => ⟨rfl, congrArg (fun d => word d m) (h i)⟩⟩

theorem swap_excludes_fixed_seats {I : Type} [DecidableEq I] (p : I → Dialect)
    (i j : I) (diff : p i ≠ p j) (m : ℚ) (hm : 0 < m) :
    ¬ ∃ fixed : I → Wave, ∀ k, fixed k = word (p k) m ∧
      fixed k = word (p (Equiv.swap i j k)) m := by
  rw [seating_iff p (Equiv.swap i j) m hm]
  intro h
  exact diff (by simpa using h i)

/-! ## What a recording can settle -/

/-- Even with the profile supplied, exact replay for all source pairs needs
the relevant acoustic information to have survived recording. -/
theorem replay_iff (d : Dialect) (g : Pickup) :
    (∃ play : Wave → Wave, ∀ s, play (capture central s) = hear d (capture g s)) ↔
      g.1 = g.2 := by
  constructor
  · rintro ⟨play, correct⟩
    have h := (correct (sources 1 1)).symm.trans
      ((congrArg play ((central_tape 1 1).trans (central_tape 0 1).symm)).trans
        (correct (sources 0 1)))
    cases d <;> simp [hear, capture, sources] at h
    · exact h
    · exact h.symm
    · exact h.1
  · intro eq
    refine ⟨fun w => hear d (g.1 * w.1, g.1 * w.2), fun s => ?_⟩
    apply congrArg (hear d)
    ext <;> simp [capture, central, eq, mul_add]

def room : Room Scene Pickup where
  Obs := fun _ => Wave
  read := capture

/-- The balanced reference is always stored alongside the extra pickups. -/
def Recoverable {T : Type} (A : Set Pickup) (feature : Scene → T) : Prop :=
  ∃ f : (∀ g : (insert central A : Set Pickup), room.Obs g.val) → T,
    ∀ s, f (room.jointRead (insert central A) s) = feature s

private theorem single_sample {a b x y u v : ℚ}
    (diff : a ≠ b) (sum : x + y = u + v) (other : a*x + b*y = a*u + b*v) :
    x = u ∧ y = v := by
  have prod : (a - b) * (x - u) = 0 := by linear_combination other - b * sum
  have hx := sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left (sub_ne_zero.mpr diff))
  exact ⟨hx, by linarith⟩

theorem recover_pair {A : Set Pickup} (test : ∃ g ∈ A, g.1 ≠ g.2)
    (s t : Scene) (same : room.equiv (insert central A) s t) : s = t := by
  obtain ⟨g, hg, diff⟩ := test
  have ref := same central (Set.mem_insert central A)
  have extra := same g (Set.mem_insert_of_mem central hg)
  change capture central s = capture central t at ref
  change capture g s = capture g t at extra
  simp only [capture, central, one_mul, Prod.mk.injEq] at ref extra
  obtain ⟨a, b⟩ := single_sample diff ref.1 extra.1
  obtain ⟨c, d⟩ := single_sample diff ref.2 extra.2
  exact Prod.ext (Prod.ext a c) (Prod.ext b d)

theorem balanced_twins {A : Set Pickup} (blind : ¬ ∃ g ∈ A, g.1 ≠ g.2)
    (t u m : ℚ) : room.equiv (insert central A) (sources t m) (sources u m) := by
  intro g hg
  have eq : g.1 = g.2 := by
    rcases Set.mem_insert_iff.mp hg with rfl | h
    · rfl
    · exact by_contra fun ne => blind ⟨g, h, ne⟩
  change capture g (sources t m) = capture g (sources u m)
  ext <;> simp only [capture, sources, eq] <;> ring

/-- The exact price of even this coarse lexical decision is full source
separation in the two-source experiment. The set A can be infinite. -/
theorem array_threshold (A : Set Pickup) :
    (Recoverable A HasWord ↔ ∃ g ∈ A, g.1 ≠ g.2) ∧
    (Recoverable A (fun s => s) ↔ ∃ g ∈ A, g.1 ≠ g.2) := by
  have yes : HasWord (sources 1 1) := (source_boundary 1 1 (by norm_num)).mpr (Or.inr rfl)
  have no : ¬ HasWord (sources (1/2) 1) := by
    rw [source_boundary _ _ (by norm_num)]
    norm_num
  have sep : HasWord (sources 1 1) ≠ HasWord (sources (1/2) 1) := fun e => no (e ▸ yes)
  have criterion (T : Type) [Nonempty T] (f : Scene → T)
      (diff : f (sources 1 1) ≠ f (sources (1/2) 1)) :
      Recoverable A f ↔ ∃ g ∈ A, g.1 ≠ g.2 := by
    unfold Recoverable
    rw [identifiable_iff_const_on_classes]
    constructor
    · intro ok
      by_contra blind
      exact diff (ok _ _ (balanced_twins blind 1 (1/2) 1))
    · intro test s t same
      exact congrArg f (recover_pair test s t same)
  exact ⟨criterion Prop HasWord sep, criterion Scene id (fun e => sep (congrArg HasWord e))⟩

def Within (ε : ℚ) (x y : Wave) : Prop := |x.1 - y.1| ≤ ε ∧ |x.2 - y.2| ≤ ε

/-- Keep content and all the central reports fixed. Whatever finite array is
installed, the exact record of the conventional case is also an admissible
noisy record of a case with no conventional source. -/
theorem no_noise_margin (A : Finset Pickup) (m ε : ℚ) (hm : 0 < m) (he : 0 < ε) :
    ∃ t : ℚ, 0 < t ∧ t < 1 ∧ HasWord (sources 1 m) ∧ ¬ HasWord (sources t m) ∧
      ∀ g ∈ A, Within ε (capture g (sources 1 m)) (capture g (sources t m)) := by
  let scale : Pickup → ℚ := fun g => |(g.1 - g.2) * m|
  let B := (∑ g ∈ A, scale g) + 1
  have nonneg (g) (_ : g ∈ A) : 0 ≤ scale g := abs_nonneg _
  have hB : 0 < B := add_pos_of_nonneg_of_pos (Finset.sum_nonneg nonneg) zero_lt_one
  let δ := min (1/2 : ℚ) (ε / B)
  have hd : 0 < δ := lt_min (by norm_num) (div_pos he hB)
  have small : δ ≤ 1/2 := min_le_left _ _
  have total : δ * B ≤ ε := (le_div_iff₀ hB).mp (min_le_right _ _)
  have inside : 0 < 1 - δ := by linarith
  have below : 1 - δ < 1 := by linarith
  refine ⟨1 - δ, inside, below, (source_boundary 1 m hm).mpr (Or.inr rfl), ?_, ?_⟩
  · rw [source_boundary _ _ hm]
    exact not_or.mpr ⟨inside.ne', below.ne⟩
  intro g hg
  have part : scale g ≤ B :=
    (Finset.single_le_sum nonneg hg).trans (le_add_of_nonneg_right zero_le_one)
  have est : δ * scale g ≤ ε := (mul_le_mul_of_nonneg_left part hd.le).trans total
  have first : (capture g (sources 1 m)).1 - (capture g (sources (1 - δ) m)).1 =
      δ * ((g.1 - g.2) * m) := by
    simp only [capture, sources]
    ring
  have second : (capture g (sources 1 m)).2 - (capture g (sources (1 - δ) m)).2 =
      -(δ * ((g.1 - g.2) * m)) := by
    simp only [capture, sources]
    ring
  rw [Within, first, second, abs_neg, abs_mul, abs_of_pos hd]
  exact ⟨est, est⟩

/-! ## How many distinctions must the room and the listeners carry?

Here a target is an independently specified linguistic task. The sender
has the message alone. The hearer's profile is fixed across messages.
One decoder uses exactly the pair of inputs. It gets no hidden index or
unrecorded answer. Word can encode an entire utterance or a list of answers
to semantic tests. The existence proof imposes no efficiency bound.
-/

def Serves {I S W : Type} (target : I → S → W) (H T : Type) : Prop :=
  ∃ (profile : I → H) (record : S → T) (read : H × T → W),
    ∀ i s, read (profile i, record s) = target i s

private theorem count_codes {X Y : Type} (f : X → Y) [Fintype (Set.range f)]
    (Z : Type) [Fintype Z] :
    (∃ code : X → Z, ∀ x y, code x = code y → f x = f y) ↔
      Fintype.card (Set.range f) ≤ Fintype.card Z := by
  constructor
  · rintro ⟨code, separate⟩
    let rep : Set.range f → X := fun y => Classical.choose y.property
    have back (y : Set.range f) : f (rep y) = y.val := Classical.choose_spec y.property
    refine Fintype.card_le_of_injective (fun y => code (rep y)) ?_
    intro x y eq
    exact Subtype.ext ((back x).symm.trans ((separate _ _ eq).trans (back y)))
  · intro size
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le size
    exact ⟨fun x => e ⟨f x, x, rfl⟩, fun _ _ h => congrArg Subtype.val (e.injective h)⟩

/-- Both minima are attainable together. The first counts distinct
listener behaviors across contents. The second counts distinct patterns
of required hearings across listeners. -/
theorem profile_and_tape {I S W : Type} [Fintype I] [Fintype S] [Nonempty W]
    (target : I → S → W) (H T : Type) [Fintype H] [Fintype T] :
    Serves target H T ↔
      Fintype.card (Set.range target) ≤ Fintype.card H ∧
      Fintype.card (Set.range (fun s i => target i s)) ≤ Fintype.card T := by
  rw [← count_codes target H, ← count_codes (fun s i => target i s) T]
  constructor
  · rintro ⟨p, r, read, correct⟩
    refine ⟨⟨p, ?_⟩, ⟨r, ?_⟩⟩
    · intro i j same
      funext s
      rw [← correct, ← correct, same]
    · intro s t same
      funext i
      rw [← correct, ← correct, same]
  · rintro ⟨⟨p, rows⟩, ⟨r, cols⟩⟩
    let obs : I × S → H × T := fun x => (p x.1, r x.2)
    let goal : I × S → W := fun x => target x.1 x.2
    have compatible : ∀ x y, obs x = obs y → goal x = goal y := by
      rintro ⟨i,s⟩ ⟨j,t⟩ eq
      have hrow := rows i j (congrArg Prod.fst eq)
      have hcol := cols s t (congrArg Prod.snd eq)
      exact (congrFun hrow s).trans (congrFun hcol j)
    obtain ⟨read, correct⟩ := (factors_through_fun_iff obs goal).mpr compatible
    exact ⟨p, r, read, fun i s => correct (i,s)⟩

private theorem tape_size {I S W : Type} [Fintype I] [Fintype S] [Nonempty W]
    (task : I → S → W) (T : Type) [Fintype T]
    (sep : Function.Injective (fun s i => task i s)) :
    Serves task I T ↔ Fintype.card S ≤ Fintype.card T := by
  rw [profile_and_tape, Set.card_range_of_injective sep,
    and_iff_right (Fintype.card_range_le task)]

/-- A single underlying proclamation and a tuple of independently variable
proclamations put sharply different demands on the common recording. -/
theorem shared_vs_independent {I S W : Type} [Fintype I] [Fintype S] [Nonempty W]
    (native : I → S → W) (faithful : ∀ i, Function.Injective (native i))
    (listener : I) (T : Type) [Fintype T] :
    (Serves native I T ↔ Fintype.card S ≤ Fintype.card T) ∧
    (Serves (fun i (x : I → S) => native i (x i)) I T ↔
      Fintype.card S ^ Fintype.card I ≤ Fintype.card T) := by
  constructor
  · apply tape_size
    intro x y eq
    exact faithful listener (congrFun eq listener)
  · rw [← Fintype.card_fun]
    apply tape_size
    intro x y eq
    funext i
    exact faithful i (congrFun eq i)

/-- Break the fixed-profile hypothesis. Each listener already knows one
coordinate and needs the other. No prior is supplied to the recorder. -/
def Complementary (G T : Type) : Prop :=
  ∃ (record : G × G → T) (left right : G → T → G),
    ∀ x y, left x (record (x,y)) = y ∧ right y (record (x,y)) = x

/-- One shared difference attains the exact lower bound, including for a
noncommutative group. Neither listener starts with the sought coordinate. -/
theorem prior_information (G T : Type) [Group G] [Fintype G] [Fintype T] :
    Complementary G T ↔ Fintype.card G ≤ Fintype.card T := by
  constructor
  · rintro ⟨record, left, _, hit⟩
    refine Fintype.card_le_of_injective (fun y => record (1, y)) ?_
    intro x y eq
    exact (hit 1 x).1.symm.trans ((congrArg (left 1) eq).trans (hit 1 y).1)
  · intro size
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le size
    refine ⟨fun p => e (p.1⁻¹ * p.2), fun x t => x * Function.invFun e t,
      fun y t => y * (Function.invFun e t)⁻¹, ?_⟩
    intro x y
    simp [Function.leftInverse_invFun e.injective (x⁻¹ * y)]

#print axioms source_boundary
#print axioms public_experience
#print axioms hybrid
#print axioms contributions
#print axioms same_dossier
#print axioms swap_excludes_fixed_seats
#print axioms replay_iff
#print axioms array_threshold
#print axioms no_noise_margin
#print axioms profile_and_tape
#print axioms shared_vs_independent
#print axioms prior_information

end DDF.Explorations.Q02
