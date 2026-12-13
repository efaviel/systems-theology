import Mathlib.Data.Fin.Basic

namespace FCPositive

structure PairSide where
  base : List ℕ
  marker : ℕ
  degree : ℕ
  extra : List ℕ
  deriving DecidableEq, Repr

namespace Paired

abbrev Point := Fin 8
structure SideOption where
  degree : ℕ
  bits : ℕ
  blocks : List ℕ
  deriving DecidableEq

structure Mark where
  degree : ℕ
  base : List ℕ
  marker : Fin 9
  count : ℕ
  core : List ℕ
  tail : List ℕ
  colors : Array ℕ
  stamp : ℕ
  options : List SideOption

def expand (y : Fin 9) (a : ℕ) : ℕ :=
  512 + (a % 2^y.val) + ((a >>> y.val) <<< (y.val+1))

def side (a : Mark) (o : SideOption) : PairSide :=
  ⟨a.base, a.marker.val, o.degree, o.blocks.map (expand a.marker)⟩

end Paired

end FCPositive
