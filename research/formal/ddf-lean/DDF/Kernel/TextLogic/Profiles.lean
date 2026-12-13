import TextLogic.Overlay
import TextLogic.Reason.Prop

open TextLogic.Overlay
namespace TextLogic.OverlayCertificates.C0ecc31e0c502d416e338f67d2647dcc510b60fdcddcdf7c6344168a22d921cd1
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 5000

def p0 : Problem := ⟨0, [[]], []⟩
def profiles0 : List Bits := [[], [], [], [], [], [], [], [], []]
def answer0 : Option Results :=
  some ([[]],
   [],
   [],
   [],
   [(TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], [])])
theorem verified0 : solve p0 profiles0 = answer0 := by decide
theorem invariant0 : profileInvariant p0 profiles0 = true := by decide

def p1 : Problem := ⟨0, [[]], []⟩
def profiles1 : List Bits := [[], [], [], [], [], [], [], [], []]
def answer1 : Option Results :=
  some ([[]],
   [],
   [],
   [],
   [(TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], [])])
theorem verified1 : solve p1 profiles1 = answer1 := by decide
theorem invariant1 : profileInvariant p1 profiles1 = true := by decide

def p2 : Problem := ⟨2, [[0, 1]], []⟩
def profiles2 : List Bits := [[], [], [], [], [0, 1], [0, 1], [0, 1], [], []]
def answer2 : Option Results :=
  some ([[0, 1]],
   [[1], [0]],
   [0, 1],
   [([0, 1], 0, some [1]), ([0, 1], 1, some [0])],
   [(TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0, 1], []),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0, 1], []),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0, 1], []),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0, 1], []),
    (TextLogic.Overlay.ClaimClassification.minimalSupport, none, some [0, 1], [[1], [0]]),
    (TextLogic.Overlay.ClaimClassification.minimalSupport, none, some [0, 1], [[1], [0]]),
    (TextLogic.Overlay.ClaimClassification.minimalSupport, none, some [0, 1], [[1], [0]]),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0, 1], []),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0, 1], [])])
theorem verified2 : solve p2 profiles2 = answer2 := by decide
theorem invariant2 : profileInvariant p2 profiles2 = false := by decide

def p3 : Problem := ⟨0, [[]], []⟩
def profiles3 : List Bits := [[], [], [], [], [], [], [], [], []]
def answer3 : Option Results :=
  some ([[]],
   [],
   [],
   [],
   [(TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], [])])
theorem verified3 : solve p3 profiles3 = answer3 := by decide
theorem invariant3 : profileInvariant p3 profiles3 = true := by decide

def p4 : Problem := ⟨2, [[0, 1]], []⟩
def profiles4 : List Bits := [[], [], [0, 1], [0, 1], [], [0, 1], [], [], []]
def answer4 : Option Results :=
  some ([[0, 1]],
   [[1], [0]],
   [0, 1],
   [([0, 1], 0, some [1]), ([0, 1], 1, some [0])],
   [(TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0, 1], []),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0, 1], []),
    (TextLogic.Overlay.ClaimClassification.minimalSupport, none, some [0, 1], [[1], [0]]),
    (TextLogic.Overlay.ClaimClassification.minimalSupport, none, some [0, 1], [[1], [0]]),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0, 1], []),
    (TextLogic.Overlay.ClaimClassification.minimalSupport, none, some [0, 1], [[1], [0]]),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0, 1], []),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0, 1], []),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0, 1], [])])
theorem verified4 : solve p4 profiles4 = answer4 := by decide
theorem invariant4 : profileInvariant p4 profiles4 = false := by decide

def p5 : Problem := ⟨3, [[0, 1, 2]], []⟩
def profiles5 : List Bits := [[], [], [0, 1], [0, 1, 2], [], [0, 1], [], [], []]
def answer5 : Option Results :=
  some ([[0, 1, 2]],
   [[2], [1], [0]],
   [0, 1, 2],
   [([0, 1, 2], 0, some [1, 2]), ([0, 1, 2], 1, some [0, 2]), ([0, 1, 2], 2, some [0, 1])],
   [(TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0, 1, 2], []),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0, 1, 2], []),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [0, 1], some [0, 1, 2], []),
    (TextLogic.Overlay.ClaimClassification.minimalSupport, none, some [0, 1, 2], [[2], [1], [0]]),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0, 1, 2], []),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [0, 1], some [0, 1, 2], []),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0, 1, 2], []),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0, 1, 2], []),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0, 1, 2], [])])
theorem verified5 : solve p5 profiles5 = answer5 := by decide
theorem invariant5 : profileInvariant p5 profiles5 = false := by decide

def p6 : Problem := ⟨5, [[0, 1, 2], [3]], [(2, 4), (3, 4)]⟩
def profiles6 : List Bits := [[], [3], [0, 1, 2], [0, 1, 2], [3], [0, 1, 2, 3], [3], [3], [3]]
def answer6 : Option Results :=
  some ([[3], [0, 1, 2]],
   [[2, 3], [1, 3], [0, 3]],
   [],
   [([3], 3, some []), ([0, 1, 2], 0, some [1, 2]), ([0, 1, 2], 1, some [0, 2]), ([0, 1, 2], 2, some [0, 1])],
   [(TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [3], []),
    (TextLogic.Overlay.ClaimClassification.minimalSupport, none, some [3], [[3]]),
    (TextLogic.Overlay.ClaimClassification.minimalSupport, none, some [0, 1, 2], [[2], [1], [0]]),
    (TextLogic.Overlay.ClaimClassification.minimalSupport, none, some [0, 1, 2], [[2], [1], [0]]),
    (TextLogic.Overlay.ClaimClassification.minimalSupport, none, some [3], [[3]]),
    (TextLogic.Overlay.ClaimClassification.conditionallyEntailed, none, some [0, 1, 2, 3], [[2, 3], [1, 3], [0, 3]]),
    (TextLogic.Overlay.ClaimClassification.minimalSupport, none, some [3], [[3]]),
    (TextLogic.Overlay.ClaimClassification.minimalSupport, none, some [3], [[3]]),
    (TextLogic.Overlay.ClaimClassification.minimalSupport, none, some [3], [[3]])])
theorem verified6 : solve p6 profiles6 = answer6 := by decide
theorem invariant6 : profileInvariant p6 profiles6 = false := by decide

def p7 : Problem := ⟨2, [[0]], [(0, 1)]⟩
def profiles7 : List Bits := [[], [0], [], [], [1], [0], [0], [], []]
def answer7 : Option Results :=
  some ([[0]],
   [[0]],
   [0],
   [([0], 0, some [])],
   [(TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0], []),
    (TextLogic.Overlay.ClaimClassification.minimalSupport, none, some [0], [[0]]),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0], []),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0], []),
    (TextLogic.Overlay.ClaimClassification.refuted, some [1], none, []),
    (TextLogic.Overlay.ClaimClassification.minimalSupport, none, some [0], [[0]]),
    (TextLogic.Overlay.ClaimClassification.minimalSupport, none, some [0], [[0]]),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0], []),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0], [])])
theorem verified7 : solve p7 profiles7 = answer7 := by decide
theorem invariant7 : profileInvariant p7 profiles7 = false := by decide

def p8 : Problem := ⟨2, [[1]], [(0, 1)]⟩
def profiles8 : List Bits := [[], [0], [], [], [1], [0], [0], [], []]
def answer8 : Option Results :=
  some ([[1]],
   [[1]],
   [1],
   [([1], 1, some [])],
   [(TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [1], []),
    (TextLogic.Overlay.ClaimClassification.refuted, some [0], none, []),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [1], []),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [1], []),
    (TextLogic.Overlay.ClaimClassification.minimalSupport, none, some [1], [[1]]),
    (TextLogic.Overlay.ClaimClassification.refuted, some [0], none, []),
    (TextLogic.Overlay.ClaimClassification.refuted, some [0], none, []),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [1], []),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [1], [])])
theorem verified8 : solve p8 profiles8 = answer8 := by decide
theorem invariant8 : profileInvariant p8 profiles8 = false := by decide

def p9 : Problem := ⟨0, [[]], []⟩
def profiles9 : List Bits := [[], [], [], [], [], [], [], [], []]
def answer9 : Option Results :=
  some ([[]],
   [],
   [],
   [],
   [(TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], [])])
theorem verified9 : solve p9 profiles9 = answer9 := by decide
theorem invariant9 : profileInvariant p9 profiles9 = true := by decide

def p10 : Problem := ⟨2, [[0]], [(0, 1)]⟩
def profiles10 : List Bits := [[], [0], [], [], [], [1], [1], [1], []]
def answer10 : Option Results :=
  some ([[0]],
   [[0]],
   [0],
   [([0], 0, some [])],
   [(TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0], []),
    (TextLogic.Overlay.ClaimClassification.minimalSupport, none, some [0], [[0]]),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0], []),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0], []),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0], []),
    (TextLogic.Overlay.ClaimClassification.refuted, some [1], none, []),
    (TextLogic.Overlay.ClaimClassification.refuted, some [1], none, []),
    (TextLogic.Overlay.ClaimClassification.refuted, some [1], none, []),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0], [])])
theorem verified10 : solve p10 profiles10 = answer10 := by decide
theorem invariant10 : profileInvariant p10 profiles10 = false := by decide

def p11 : Problem := ⟨2, [[1]], [(0, 1)]⟩
def profiles11 : List Bits := [[], [0], [], [], [], [1], [1], [1], []]
def answer11 : Option Results :=
  some ([[1]],
   [[1]],
   [1],
   [([1], 1, some [])],
   [(TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [1], []),
    (TextLogic.Overlay.ClaimClassification.refuted, some [0], none, []),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [1], []),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [1], []),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [1], []),
    (TextLogic.Overlay.ClaimClassification.minimalSupport, none, some [1], [[1]]),
    (TextLogic.Overlay.ClaimClassification.minimalSupport, none, some [1], [[1]]),
    (TextLogic.Overlay.ClaimClassification.minimalSupport, none, some [1], [[1]]),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [1], [])])
theorem verified11 : solve p11 profiles11 = answer11 := by decide
theorem invariant11 : profileInvariant p11 profiles11 = false := by decide

def p12 : Problem := ⟨0, [[]], []⟩
def profiles12 : List Bits := [[], [], [], [], [], [], [], [], []]
def answer12 : Option Results :=
  some ([[]],
   [],
   [],
   [],
   [(TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], [])])
theorem verified12 : solve p12 profiles12 = answer12 := by decide
theorem invariant12 : profileInvariant p12 profiles12 = true := by decide

def p13 : Problem := ⟨1, [[0]], []⟩
def profiles13 : List Bits := [[], [], [], [], [], [0], [], [], [0]]
def answer13 : Option Results :=
  some ([[0]],
   [[0]],
   [0],
   [([0], 0, some [])],
   [(TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0], []),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0], []),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0], []),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0], []),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0], []),
    (TextLogic.Overlay.ClaimClassification.minimalSupport, none, some [0], [[0]]),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0], []),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0], []),
    (TextLogic.Overlay.ClaimClassification.minimalSupport, none, some [0], [[0]])])
theorem verified13 : solve p13 profiles13 = answer13 := by decide
theorem invariant13 : profileInvariant p13 profiles13 = false := by decide

def p14 : Problem := ⟨1, [[0]], []⟩
def profiles14 : List Bits := [[], [], [], [], [0], [0], [0], [], [0]]
def answer14 : Option Results :=
  some ([[0]],
   [[0]],
   [0],
   [([0], 0, some [])],
   [(TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0], []),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0], []),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0], []),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0], []),
    (TextLogic.Overlay.ClaimClassification.minimalSupport, none, some [0], [[0]]),
    (TextLogic.Overlay.ClaimClassification.minimalSupport, none, some [0], [[0]]),
    (TextLogic.Overlay.ClaimClassification.minimalSupport, none, some [0], [[0]]),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0], []),
    (TextLogic.Overlay.ClaimClassification.minimalSupport, none, some [0], [[0]])])
theorem verified14 : solve p14 profiles14 = answer14 := by decide
theorem invariant14 : profileInvariant p14 profiles14 = false := by decide

def p15 : Problem := ⟨1, [[0]], []⟩
def profiles15 : List Bits := [[], [], [], [], [0], [0], [0], [], [0]]
def answer15 : Option Results :=
  some ([[0]],
   [[0]],
   [0],
   [([0], 0, some [])],
   [(TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0], []),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0], []),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0], []),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0], []),
    (TextLogic.Overlay.ClaimClassification.minimalSupport, none, some [0], [[0]]),
    (TextLogic.Overlay.ClaimClassification.minimalSupport, none, some [0], [[0]]),
    (TextLogic.Overlay.ClaimClassification.minimalSupport, none, some [0], [[0]]),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0], []),
    (TextLogic.Overlay.ClaimClassification.minimalSupport, none, some [0], [[0]])])
theorem verified15 : solve p15 profiles15 = answer15 := by decide
theorem invariant15 : profileInvariant p15 profiles15 = false := by decide

def p16 : Problem := ⟨1, [[0]], []⟩
def profiles16 : List Bits := [[], [], [], [], [0], [0], [0], [], [0]]
def answer16 : Option Results :=
  some ([[0]],
   [[0]],
   [0],
   [([0], 0, some [])],
   [(TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0], []),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0], []),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0], []),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0], []),
    (TextLogic.Overlay.ClaimClassification.minimalSupport, none, some [0], [[0]]),
    (TextLogic.Overlay.ClaimClassification.minimalSupport, none, some [0], [[0]]),
    (TextLogic.Overlay.ClaimClassification.minimalSupport, none, some [0], [[0]]),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0], []),
    (TextLogic.Overlay.ClaimClassification.minimalSupport, none, some [0], [[0]])])
theorem verified16 : solve p16 profiles16 = answer16 := by decide
theorem invariant16 : profileInvariant p16 profiles16 = false := by decide

def p17 : Problem := ⟨1, [[0]], []⟩
def profiles17 : List Bits := [[], [], [], [], [0], [0], [0], [], [0]]
def answer17 : Option Results :=
  some ([[0]],
   [[0]],
   [0],
   [([0], 0, some [])],
   [(TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0], []),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0], []),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0], []),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0], []),
    (TextLogic.Overlay.ClaimClassification.minimalSupport, none, some [0], [[0]]),
    (TextLogic.Overlay.ClaimClassification.minimalSupport, none, some [0], [[0]]),
    (TextLogic.Overlay.ClaimClassification.minimalSupport, none, some [0], [[0]]),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0], []),
    (TextLogic.Overlay.ClaimClassification.minimalSupport, none, some [0], [[0]])])
theorem verified17 : solve p17 profiles17 = answer17 := by decide
theorem invariant17 : profileInvariant p17 profiles17 = false := by decide

def p18 : Problem := ⟨1, [[0]], []⟩
def profiles18 : List Bits := [[], [], [], [], [0], [0], [0], [], [0]]
def answer18 : Option Results :=
  some ([[0]],
   [[0]],
   [0],
   [([0], 0, some [])],
   [(TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0], []),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0], []),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0], []),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0], []),
    (TextLogic.Overlay.ClaimClassification.minimalSupport, none, some [0], [[0]]),
    (TextLogic.Overlay.ClaimClassification.minimalSupport, none, some [0], [[0]]),
    (TextLogic.Overlay.ClaimClassification.minimalSupport, none, some [0], [[0]]),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0], []),
    (TextLogic.Overlay.ClaimClassification.minimalSupport, none, some [0], [[0]])])
theorem verified18 : solve p18 profiles18 = answer18 := by decide
theorem invariant18 : profileInvariant p18 profiles18 = false := by decide

def p19 : Problem := ⟨1, [[0]], []⟩
def profiles19 : List Bits := [[], [], [], [], [], [0], [0], [], []]
def answer19 : Option Results :=
  some ([[0]],
   [[0]],
   [0],
   [([0], 0, some [])],
   [(TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0], []),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0], []),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0], []),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0], []),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0], []),
    (TextLogic.Overlay.ClaimClassification.minimalSupport, none, some [0], [[0]]),
    (TextLogic.Overlay.ClaimClassification.minimalSupport, none, some [0], [[0]]),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0], []),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0], [])])
theorem verified19 : solve p19 profiles19 = answer19 := by decide
theorem invariant19 : profileInvariant p19 profiles19 = false := by decide

def p20 : Problem := ⟨0, [[]], []⟩
def profiles20 : List Bits := [[], [], [], [], [], [], [], [], []]
def answer20 : Option Results :=
  some ([[]],
   [],
   [],
   [],
   [(TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], [])])
theorem verified20 : solve p20 profiles20 = answer20 := by decide
theorem invariant20 : profileInvariant p20 profiles20 = true := by decide

def p21 : Problem := ⟨0, [[]], []⟩
def profiles21 : List Bits := [[], [], [], [], [], [], [], [], []]
def answer21 : Option Results :=
  some ([[]],
   [],
   [],
   [],
   [(TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], [])])
theorem verified21 : solve p21 profiles21 = answer21 := by decide
theorem invariant21 : profileInvariant p21 profiles21 = true := by decide

def p22 : Problem := ⟨0, [[]], []⟩
def profiles22 : List Bits := [[], [], [], [], [], [], [], [], []]
def answer22 : Option Results :=
  some ([[]],
   [],
   [],
   [],
   [(TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], [])])
theorem verified22 : solve p22 profiles22 = answer22 := by decide
theorem invariant22 : profileInvariant p22 profiles22 = true := by decide

def p23 : Problem := ⟨0, [[]], []⟩
def profiles23 : List Bits := [[], [], [], [], [], [], [], [], []]
def answer23 : Option Results :=
  some ([[]],
   [],
   [],
   [],
   [(TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], [])])
theorem verified23 : solve p23 profiles23 = answer23 := by decide
theorem invariant23 : profileInvariant p23 profiles23 = true := by decide

def p24 : Problem := ⟨1, [[0]], []⟩
def profiles24 : List Bits := [[], [], [], [], [0], [0], [], [0], [0]]
def answer24 : Option Results :=
  some ([[0]],
   [[0]],
   [0],
   [([0], 0, some [])],
   [(TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0], []),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0], []),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0], []),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0], []),
    (TextLogic.Overlay.ClaimClassification.minimalSupport, none, some [0], [[0]]),
    (TextLogic.Overlay.ClaimClassification.minimalSupport, none, some [0], [[0]]),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0], []),
    (TextLogic.Overlay.ClaimClassification.minimalSupport, none, some [0], [[0]]),
    (TextLogic.Overlay.ClaimClassification.minimalSupport, none, some [0], [[0]])])
theorem verified24 : solve p24 profiles24 = answer24 := by decide
theorem invariant24 : profileInvariant p24 profiles24 = false := by decide

def p25 : Problem := ⟨2, [[0, 1]], []⟩
def profiles25 : List Bits := [[], [], [], [], [0, 1], [0, 1], [], [0, 1], [0]]
def answer25 : Option Results :=
  some ([[0, 1]],
   [[1], [0]],
   [0, 1],
   [([0, 1], 0, some [1]), ([0, 1], 1, some [0])],
   [(TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0, 1], []),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0, 1], []),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0, 1], []),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0, 1], []),
    (TextLogic.Overlay.ClaimClassification.minimalSupport, none, some [0, 1], [[1], [0]]),
    (TextLogic.Overlay.ClaimClassification.minimalSupport, none, some [0, 1], [[1], [0]]),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0, 1], []),
    (TextLogic.Overlay.ClaimClassification.minimalSupport, none, some [0, 1], [[1], [0]]),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [0], some [0, 1], [])])
theorem verified25 : solve p25 profiles25 = answer25 := by decide
theorem invariant25 : profileInvariant p25 profiles25 = false := by decide

def p26 : Problem := ⟨3, [[0, 1, 2]], []⟩
def profiles26 : List Bits := [[], [], [], [], [0, 1], [0, 1, 2], [], [0, 1, 2], [0]]
def answer26 : Option Results :=
  some ([[0, 1, 2]],
   [[2], [1], [0]],
   [0, 1, 2],
   [([0, 1, 2], 0, some [1, 2]), ([0, 1, 2], 1, some [0, 2]), ([0, 1, 2], 2, some [0, 1])],
   [(TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0, 1, 2], []),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0, 1, 2], []),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0, 1, 2], []),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0, 1, 2], []),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [0, 1], some [0, 1, 2], []),
    (TextLogic.Overlay.ClaimClassification.minimalSupport, none, some [0, 1, 2], [[2], [1], [0]]),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0, 1, 2], []),
    (TextLogic.Overlay.ClaimClassification.minimalSupport, none, some [0, 1, 2], [[2], [1], [0]]),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [0], some [0, 1, 2], [])])
theorem verified26 : solve p26 profiles26 = answer26 := by decide
theorem invariant26 : profileInvariant p26 profiles26 = false := by decide

def p27 : Problem := ⟨3, [[0]], [(0, 1), (0, 2), (1, 2)]⟩
def profiles27 : List Bits := [[], [], [], [], [1], [0], [], [], []]
def answer27 : Option Results :=
  some ([[0]],
   [[0]],
   [0],
   [([0], 0, some [])],
   [(TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0], []),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0], []),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0], []),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0], []),
    (TextLogic.Overlay.ClaimClassification.refuted, some [1], none, []),
    (TextLogic.Overlay.ClaimClassification.minimalSupport, none, some [0], [[0]]),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0], []),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0], []),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0], [])])
theorem verified27 : solve p27 profiles27 = answer27 := by decide
theorem invariant27 : profileInvariant p27 profiles27 = false := by decide

def p28 : Problem := ⟨3, [[1]], [(0, 1), (0, 2), (1, 2)]⟩
def profiles28 : List Bits := [[], [], [], [], [1], [0], [], [], []]
def answer28 : Option Results :=
  some ([[1]],
   [[1]],
   [1],
   [([1], 1, some [])],
   [(TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [1], []),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [1], []),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [1], []),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [1], []),
    (TextLogic.Overlay.ClaimClassification.minimalSupport, none, some [1], [[1]]),
    (TextLogic.Overlay.ClaimClassification.refuted, some [0], none, []),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [1], []),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [1], []),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [1], [])])
theorem verified28 : solve p28 profiles28 = answer28 := by decide
theorem invariant28 : profileInvariant p28 profiles28 = false := by decide

def p29 : Problem := ⟨3, [[2]], [(0, 1), (0, 2), (1, 2)]⟩
def profiles29 : List Bits := [[], [], [], [], [1], [0], [], [], []]
def answer29 : Option Results :=
  some ([[2]],
   [[2]],
   [2],
   [([2], 2, some [])],
   [(TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [2], []),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [2], []),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [2], []),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [2], []),
    (TextLogic.Overlay.ClaimClassification.refuted, some [1], none, []),
    (TextLogic.Overlay.ClaimClassification.refuted, some [0], none, []),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [2], []),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [2], []),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [2], [])])
theorem verified29 : solve p29 profiles29 = answer29 := by decide
theorem invariant29 : profileInvariant p29 profiles29 = false := by decide

def p30 : Problem := ⟨0, [[]], []⟩
def profiles30 : List Bits := [[], [], [], [], [], [], [], [], []]
def answer30 : Option Results :=
  some ([[]],
   [],
   [],
   [],
   [(TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], [])])
theorem verified30 : solve p30 profiles30 = answer30 := by decide
theorem invariant30 : profileInvariant p30 profiles30 = true := by decide

def p31 : Problem := ⟨0, [[]], []⟩
def profiles31 : List Bits := [[], [], [], [], [], [], [], [], []]
def answer31 : Option Results :=
  some ([[]],
   [],
   [],
   [],
   [(TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], [])])
theorem verified31 : solve p31 profiles31 = answer31 := by decide
theorem invariant31 : profileInvariant p31 profiles31 = true := by decide

def p32 : Problem := ⟨0, [[]], []⟩
def profiles32 : List Bits := [[], [], [], [], [], [], [], [], []]
def answer32 : Option Results :=
  some ([[]],
   [],
   [],
   [],
   [(TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], []),
    (TextLogic.Overlay.ClaimClassification.rawEntailed, none, some [], [])])
theorem verified32 : solve p32 profiles32 = answer32 := by decide
theorem invariant32 : profileInvariant p32 profiles32 = true := by decide

def p33 : Problem := ⟨1, [[0]], []⟩
def profiles33 : List Bits := [[], [], [], [], [], [], [], [], []]
def answer33 : Option Results :=
  some ([[0]],
   [[0]],
   [0],
   [([0], 0, some [])],
   [(TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0], []),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0], []),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0], []),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0], []),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0], []),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0], []),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0], []),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0], []),
    (TextLogic.Overlay.ClaimClassification.underdetermined, some [], some [0], [])])
theorem verified33 : solve p33 profiles33 = answer33 := by decide
theorem invariant33 : profileInvariant p33 profiles33 = false := by decide

end TextLogic.OverlayCertificates.C0ecc31e0c502d416e338f67d2647dcc510b60fdcddcdf7c6344168a22d921cd1
