import FCNineCover.DegreeTwo
import FCNineCover.Sieve
import FCExact.EightData
import FCExact.SevenData
import FCBulk.Supplement

/-! # Positive premises of the degree-two seed slice -/

namespace ThreeProblems.FCNineCover

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open ThreeProblems.FCExact.Catalogue ThreeProblems.FCDual ThreeProblems.FCExact

def sourceOK (r : List Nat) (w : Nat) : Bool :=
  if w%4=0 then r.all (fun a => decide (a < 2^7)) && decide (Seven.positive[w/4]? = some r)
  else r.all (fun a => decide (a < 2^8)) &&
    if w%4=1 then decide (Eight.positive[w/4]? = some r)
    else decide (FCBulk.supplement[w/4]? = some r)

def allSources : List (List Nat) → List Nat → Bool
  | [],[] => true
  | r::rs,w::ws => sourceOK r w && allSources rs ws
  | _,_ => false

theorem allSources_at {rs : List (List Nat)} {ws : List Nat} (h : allSources rs ws)
    {r : List Nat} (hr : r∈rs) : ∃ w, sourceOK r w := by
  induction rs generalizing ws with
  | nil => simp at hr
  | cons v vs ih =>
    cases ws with
    | nil => simp [allSources] at h
    | cons w ts =>
      obtain ⟨hw,ht⟩ := Bool.and_eq_true_iff.mp h
      rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨w,hw⟩
      · exact ih ht hr

theorem source_sound (red7 : ∀ r ∈ Seven.positive, ¬HasDeficientExtension (unpack 7 r))
    (red8 : ∀ r ∈ Eight.positive, ¬HasDeficientExtension (unpack 8 r))
    (supp : ∀ r ∈ FCBulk.supplement, ¬HasDeficientExtension (unpack 8 r))
    {r : List Nat} {w : Nat} (h : sourceOK r w = true) : ¬HasDeficientExtension (unpack 9 r) := by
  unfold sourceOK at h
  split at h
  · obtain ⟨bnd,loc⟩ := Bool.and_eq_true_iff.mp h
    have hb : ∀ a∈r, a < 2^7 := by simpa using bnd
    exact padded_positive r (fun a ha => by have := hb a ha; omega)
      (padded_positive r hb (red7 r (Array.mem_of_getElem? (of_decide_eq_true loc))))
  · obtain ⟨bnd,loc⟩ := Bool.and_eq_true_iff.mp h
    have hb : ∀ a∈r, a < 2^8 := by simpa using bnd
    apply padded_positive r hb
    split at loc
    · exact red8 r (Array.mem_of_getElem? (of_decide_eq_true loc))
    · exact supp r (Array.mem_of_getElem? (of_decide_eq_true loc))

private def whereTwo : List Nat := [24,52,172,312,680,684,1040,1152,1192,1324,137,437,465,477,553,557,645,789,841,933,957,1017,1101,1253,1465,1617,1725,1921,2025,2185,2361,2393,2397,2429,2601,2613,2657,2921,2985,3017,3177,3205,3337,3501,3645,3649,3685,3705,3721,3741,3749,754,2282,2722,2726]

private theorem source_two : allSources usedTwo.toList whereTwo := by decide +kernel

theorem two_sources (red7 : ∀ r ∈ Seven.positive, ¬HasDeficientExtension (unpack 7 r))
    (red8 : ∀ r ∈ Eight.positive, ¬HasDeficientExtension (unpack 8 r))
    (supp : ∀ r ∈ FCBulk.supplement, ¬HasDeficientExtension (unpack 8 r)) :
    ∀ r ∈ usedTwo, ¬HasDeficientExtension (unpack 9 r) := by
  intro r hr
  obtain ⟨w,hw⟩ := allSources_at source_two (by simpa using hr : r ∈ usedTwo.toList)
  exact source_sound red7 red8 supp hw

theorem eleven_base_rows (red7 : ∀ r ∈ Seven.positive, ¬HasDeficientExtension (unpack 7 r))
    (red8 : ∀ r ∈ Eight.positive, ¬HasDeficientExtension (unpack 8 r))
    (supp : ∀ r ∈ FCBulk.supplement, ¬HasDeficientExtension (unpack 8 r)) :
    ∀ B ∈ Eight.keep11.toList, Augment13 B 2 keep13.toList := by
  intro B hb
  have pos := two_sources red7 red8 supp
  change B ∈ [[15,46,209,210,212,216,225,226,228,232,240],
    [201,202,204,209,210,212,225,226,228,232,240],
    [202,204,209,210,212,216,225,226,228,232,240]] at hb
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
  rcases hb with hb | hb | hb
  · simpa only [hb] using two_base0 pos
  · simpa only [hb] using two_base2 pos
  · simpa only [hb] using two_base1 pos

end ThreeProblems.FCNineCover
