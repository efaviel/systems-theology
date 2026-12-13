import FCBulk.ConeRadix
import FCProjection.ThreeInputExceptionsAll

/-! Exact nonnegative term decompositions of nine-point Poonen weights. -/

namespace ThreeProblems.FCAnchors.ConeCertificate

open ThreeProblems.FCDual
open ThreeProblems.FCBulk.ConeRadix
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

set_option maxRecDepth 65536
set_option maxHeartbeats 0

def family082 : List Nat := [51,394,404,408,420,424,449,452,456,464,480]

theorem source082 : ¬HasDeficientExtension (maskFamily 9 family082) :=
  exception082

#print axioms source082

def family086 : List Nat := [71,394,396,402,404,417,424,432,456,464,480]

theorem source086 : ¬HasDeficientExtension (maskFamily 9 family086) :=
  exception086

#print axioms source086

def family088 : List Nat := [387,396,404,424,432,450,452,456,464,480]

theorem source088 : ¬HasDeficientExtension (maskFamily 9 family088) :=
  exception088

#print axioms source088

def family091 : List Nat := [113,393,402,404,408,418,420,424,450,452,456]

theorem source091 : ¬HasDeficientExtension (maskFamily 9 family091) :=
  exception091

#print axioms source091

def family098 : List Nat := [394,396,401,408,417,418,420,432,449,450,452,464]

theorem source098 : ¬HasDeficientExtension (maskFamily 9 family098) :=
  exception098

#print axioms source098

def family105 : List Nat := [401,402,408,417,420,424,432,450,452,456,464,480]

theorem source105 : ¬HasDeficientExtension (maskFamily 9 family105) :=
  exception105

#print axioms source105

def family108 : List Nat := [401,402,404,408,417,418,420,424,449,450,452,456,464,480]

theorem source108 : ¬HasDeficientExtension (maskFamily 9 family108) :=
  exception108

#print axioms source108

def family111 : List Nat := [402,404,408,417,418,420,424,432,449,450,452,456,464]

theorem source111 : ¬HasDeficientExtension (maskFamily 9 family111) :=
  exception111

#print axioms source111

end ThreeProblems.FCAnchors.ConeCertificate
