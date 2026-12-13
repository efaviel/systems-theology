import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal.MedianScalar

/-!
# Exceptional triples requiring the second gap

The full finite certificate checks the complement of this explicit list.
The second gap estimate for its members is in KContinuum.MedianExtra.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum

def medianExceptions : List (ℕ × ℕ × ℕ) :=
  [(10, 4, 3), (10, 4, 4), (10, 4, 5), (10, 5, 3), (10, 5, 4),
   (10, 5, 5), (10, 6, 2), (10, 6, 3), (10, 8, 2), (11, 4, 5),
   (11, 4, 6), (11, 5, 5), (11, 5, 6), (11, 6, 2), (11, 6, 3),
   (11, 6, 4), (11, 8, 2), (12, 4, 5), (12, 4, 6), (12, 4, 7),
   (12, 5, 5), (12, 5, 6), (12, 5, 7), (12, 6, 3), (12, 6, 4),
   (12, 6, 5), (12, 8, 2), (13, 5, 6), (13, 5, 7), (13, 5, 8),
   (13, 6, 5), (14, 5, 7), (14, 5, 8), (14, 5, 9), (14, 6, 6),
   (15, 5, 8), (15, 5, 9), (15, 5, 10), (15, 5, 11), (15, 6, 7),
   (17, 6, 8), (18, 6, 9), (18, 6, 10), (18, 7, 9), (19, 7, 9),
   (19, 7, 10), (20, 7, 9), (20, 7, 10), (20, 7, 11), (21, 7, 10),
   (21, 7, 11), (21, 7, 12), (24, 8, 11), (27, 9, 13)]

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum
