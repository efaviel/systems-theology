import DeckLocal.EightAtSeventeenEvidence
namespace DeckLocal.EightAtSeventeen.Evidence
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
theorem sample110 : anchored 6493320 7 1745443 [16434824,16201857] = true := by decide +kernel
theorem cycle_anchor : anchored 21147840 6 213131 [16434824,11789904,14599361,11760665,9953986,16405018,9924747,14569555] = true := by decide +kernel
theorem interleaved2570 : anchored 40178898 6 218760 [16434824,16204993] = true := by decide +kernel
end DeckLocal.EightAtSeventeen.Evidence
