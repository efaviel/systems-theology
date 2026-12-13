import FCSearch.SixData
import FCSearch.SevenData
import FCAnchors.FourteenCover
import FCAnchors.ThirteenCover

namespace ThreeProblems.FCSearch

theorem six_deletions : Six.bases = FCAnchors.deficient14Rows := by decide +kernel

theorem seven_deletions : Seven.bases = FCAnchors.deficient13Rows := by decide +kernel

end ThreeProblems.FCSearch
