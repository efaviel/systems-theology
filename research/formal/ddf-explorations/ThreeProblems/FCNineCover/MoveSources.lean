import FCNineCover.MoveSieve
import FCNineCover.Sources

/-! # Provenance of packed positive and retained nine-point patterns -/

namespace ThreeProblems.FCNineCover.Moves

open ThreeProblems.FCExact.Catalogue ThreeProblems.FCExact
open ThreeProblems.FCSeedEight.Fast (bits)
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

def sourceRow (key : Nat) : Option (List Nat) :=
  let i := key/4
  if key%4=3 then keep13[i]? else if key%4=0 then Seven.positive[i]?
  else if key%4=1 then Eight.positive[i]? else FCBulk.supplement[i]?

def sourceVerified (p key : Nat) : Bool :=
  (sourceRow key).any fun r => decide (p=bits r) && r.all (fun a => decide (a<512)) &&
    if key%4=3 then decide r.Nodup && decide (r.length=13) else sourceOK r key

theorem sourceVerified_sound (red7 : ∀ r ∈ Seven.positive, ¬HasDeficientExtension (unpack 7 r))
    (red8 : ∀ r ∈ Eight.positive, ¬HasDeficientExtension (unpack 8 r))
    (supp : ∀ r ∈ FCBulk.supplement, ¬HasDeficientExtension (unpack 8 r))
    {p key : Nat} (h : sourceVerified p key) : Subject 9 13 keep13.toList p := by
  unfold sourceVerified at h
  cases row : sourceRow key with
  | none => simp [row] at h
  | some r =>
    rw [row] at h
    obtain ⟨ve,cond⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨value,small⟩ := Bool.and_eq_true_iff.mp ve
    have lim : ∀ a ∈ r, a < 2^9 :=
      fun a ha => of_decide_eq_true (List.all_eq_true.mp small a ha)
    refine ⟨r,by rw [of_decide_eq_true value]; exact realizes_bits lim,?_⟩
    by_cases keep : key%4=3
    · rw [ite_eq_left keep] at cond
      obtain ⟨nd,len⟩ := Bool.and_eq_true_iff.mp cond
      have loc : keep13[key/4]? = some r := by simpa only [sourceRow,keep,↓reduceIte] using row
      exact Or.inr ⟨by simpa using Array.mem_of_getElem? loc,
        (good_card ⟨of_decide_eq_true nd,lim⟩).trans (of_decide_eq_true len)⟩
    · rw [ite_eq_right keep] at cond
      exact Or.inl (source_sound red7 red8 supp cond)

def verifiedSubjects : List Nat → List Nat → Bool
  | [], [] => true
  | p::ps, k::ks => sourceVerified p k && verifiedSubjects ps ks
  | _, _ => false

theorem verifiedSubjects_sound (red7 : ∀ r ∈ Seven.positive, ¬HasDeficientExtension (unpack 7 r))
    (red8 : ∀ r ∈ Eight.positive, ¬HasDeficientExtension (unpack 8 r))
    (supp : ∀ r ∈ FCBulk.supplement, ¬HasDeficientExtension (unpack 8 r))
    {ps ks : List Nat} (h : verifiedSubjects ps ks) : ∀ p∈ps, Subject 9 13 keep13.toList p := by
  induction ps generalizing ks with
  | nil => simp
  | cons p ps ih =>
    cases ks with
    | nil => simp [verifiedSubjects] at h
    | cons k ks =>
      obtain ⟨this,rest⟩ := Bool.and_eq_true_iff.mp h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact sourceVerified_sound red7 red8 supp this
      · exact ih rest _ hx

end ThreeProblems.FCNineCover.Moves
