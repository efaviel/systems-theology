import FCAnchors.DirectCover
import FCAnchors.ConeBatch00
import FCAnchors.ConeBatch01
import FCAnchors.ConeBatch02
import FCAnchors.ConeBatch03
import FCAnchors.ConeBatch04
import FCAnchors.ConeExceptions

/-! The complete nine-point source table and the two anchor classifications. -/

namespace ThreeProblems.FCAnchors

open ThreeProblems.FCDual
open ThreeProblems.FCNineCover
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def positiveList : List (List ℕ) → Prop
  | [] => True
  | f::fs => ¬HasDeficientExtension (maskFamily 9 f) ∧ positiveList fs

private theorem positive_mem {l : List (List ℕ)} (hl : positiveList l)
    (f : List ℕ) (hf : f ∈ l) : ¬HasDeficientExtension (maskFamily 9 f) := by
  induction l with
  | nil => simp at hf
  | cons g gs ih =>
    rcases List.mem_cons.mp hf with rfl | h
    · exact hl.1
    · exact ih hl.2 h

private theorem checked : positiveList directSources.toList :=
  ⟨ConeCertificate.source000,
    ConeCertificate.source001,
    ConeCertificate.source002,
    ConeCertificate.source003,
    ConeCertificate.source004,
    ConeCertificate.source005,
    ConeCertificate.source006,
    ConeCertificate.source007,
    ConeCertificate.source008,
    ConeCertificate.source009,
    ConeCertificate.source010,
    ConeCertificate.source011,
    ConeCertificate.source012,
    ConeCertificate.source013,
    ConeCertificate.source014,
    ConeCertificate.source015,
    ConeCertificate.source016,
    ConeCertificate.source017,
    ConeCertificate.source018,
    ConeCertificate.source019,
    ConeCertificate.source020,
    ConeCertificate.source021,
    ConeCertificate.source022,
    ConeCertificate.source023,
    ConeCertificate.source024,
    ConeCertificate.source025,
    ConeCertificate.source026,
    ConeCertificate.source027,
    ConeCertificate.source028,
    ConeCertificate.source029,
    ConeCertificate.source030,
    ConeCertificate.source031,
    ConeCertificate.source032,
    ConeCertificate.source033,
    ConeCertificate.source034,
    ConeCertificate.source035,
    ConeCertificate.source036,
    ConeCertificate.source037,
    ConeCertificate.source038,
    ConeCertificate.source039,
    ConeCertificate.source040,
    ConeCertificate.source041,
    ConeCertificate.source042,
    ConeCertificate.source043,
    ConeCertificate.source044,
    ConeCertificate.source045,
    ConeCertificate.source046,
    ConeCertificate.source047,
    ConeCertificate.source048,
    ConeCertificate.source049,
    ConeCertificate.source050,
    ConeCertificate.source051,
    ConeCertificate.source052,
    ConeCertificate.source053,
    ConeCertificate.source054,
    ConeCertificate.source055,
    ConeCertificate.source056,
    ConeCertificate.source057,
    ConeCertificate.source058,
    ConeCertificate.source059,
    ConeCertificate.source060,
    ConeCertificate.source061,
    ConeCertificate.source062,
    ConeCertificate.source063,
    ConeCertificate.source064,
    ConeCertificate.source065,
    ConeCertificate.source066,
    ConeCertificate.source067,
    ConeCertificate.source068,
    ConeCertificate.source069,
    ConeCertificate.source070,
    ConeCertificate.source071,
    ConeCertificate.source072,
    ConeCertificate.source073,
    ConeCertificate.source074,
    ConeCertificate.source075,
    ConeCertificate.source076,
    ConeCertificate.source077,
    ConeCertificate.source078,
    ConeCertificate.source079,
    ConeCertificate.source080,
    ConeCertificate.source081,
    ConeCertificate.source082,
    ConeCertificate.source083,
    ConeCertificate.source084,
    ConeCertificate.source085,
    ConeCertificate.source086,
    ConeCertificate.source087,
    ConeCertificate.source088,
    ConeCertificate.source089,
    ConeCertificate.source090,
    ConeCertificate.source091,
    ConeCertificate.source092,
    ConeCertificate.source093,
    ConeCertificate.source094,
    ConeCertificate.source095,
    ConeCertificate.source096,
    ConeCertificate.source097,
    ConeCertificate.source098,
    ConeCertificate.source099,
    ConeCertificate.source100,
    ConeCertificate.source101,
    ConeCertificate.source102,
    ConeCertificate.source103,
    ConeCertificate.source104,
    ConeCertificate.source105,
    ConeCertificate.source106,
    ConeCertificate.source107,
    ConeCertificate.source108,
    ConeCertificate.source109,
    ConeCertificate.source110,
    ConeCertificate.source111,
    ConeCertificate.source112, True.intro⟩

theorem all_direct_sources (f : List ℕ) (hf : f ∈ directSources) :
    ¬HasDeficientExtension (maskFamily 9 f) :=
  positive_mem checked _ (by simpa using hf)

theorem all_thirteen (row : List ℕ) (h : row ∈ keep13) :
    HasDeficientExtension (maskFamily 9 row) ↔ row ∈ deficient13Rows :=
  direct_thirteen all_direct_sources row h

theorem all_fourteen (row : List ℕ) (h : row ∈ keep14) :
    HasDeficientExtension (maskFamily 9 row) ↔ row ∈ deficient14Rows :=
  direct_fourteen all_direct_sources row h

theorem thirteen_class_sizes :
    (keep13.toList.filter (fun r => decide (r ∈ deficient13Rows))).length = 18 ∧
    (keep13.toList.filter (fun r => decide (r ∉ deficient13Rows))).length = 3785 := by decide +kernel

theorem fourteen_class_sizes :
    (keep14.toList.filter (fun r => decide (r ∈ deficient14Rows))).length = 4 ∧
    (keep14.toList.filter (fun r => decide (r ∉ deficient14Rows))).length = 239 := by decide +kernel

#print axioms all_direct_sources
#print axioms all_thirteen
#print axioms all_fourteen
#print axioms thirteen_class_sizes
#print axioms fourteen_class_sizes

end ThreeProblems.FCAnchors
