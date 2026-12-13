import FCSearch.SixData
import FCSearch.SevenData
import FCNineCover.Degrees
import FCNineCover.Facts
import FCNineCover.NineData
import FCExact.Consequences

/-! Successive cardinality layers on nine points, starting at the
eighteen deficient thirteen-block representatives. -/

namespace ThreeProblems.FCSearch.RootChain

open ThreeProblems.FCNineCover ThreeProblems.FCExact.Catalogue
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

set_option maxHeartbeats 0
set_option maxRecDepth 131072

private def gate {n : Nat} (cheap full : Invariant n) (admit : Nat → Bool) : Invariant n where
  value r := if admit (cheap.value r) then full.value r else 0
  agrees h₁ h₂ e := by rw [cheap.agrees h₁ h₂ e, full.agrees h₁ h₂ e]

def roots13 : Array (List Nat) := #[[29,30,417,418,420,424,432,449,450,452,456,464,480],
  [30,46,54,60,393,401,417,449,450,452,456,464,480],
  [30,89,417,418,420,424,432,449,450,452,456,464,480],
  [30,92,417,418,420,424,432,449,450,452,456,464,480],
  [30,401,417,418,420,424,432,449,450,452,456,464,480],
  [39,43,45,402,404,408,432,449,450,452,456,464,480],
  [51,53,54,394,396,408,424,449,450,452,456,464,480],
  [57,89,105,113,390,394,396,402,404,418,420,450,452],
  [57,89,105,120,389,390,394,402,404,418,420,450,452],
  [60,92,108,116,390,393,394,401,402,417,418,449,450],
  [78,86,90,92,393,401,417,418,420,424,432,449,480],
  [83,99,113,114,389,394,396,404,408,420,424,452,456],
  [89,105,113,120,390,394,396,402,404,418,420,450,452],
  [90,106,114,120,390,393,396,401,404,417,420,449,452],
  [99,101,102,393,394,396,401,402,404,424,432,456,464],
  [401,402,404,408,417,418,420,424,449,450,452,456,480],
  [402,404,408,417,418,420,424,449,450,452,456,464,480],
  [404,408,417,418,420,424,432,449,450,452,456,464,480]]

def roots14 : Array (List Nat) := #[[27,29,30,417,418,420,424,432,449,450,452,456,464,480],
  [30,46,54,58,389,393,401,417,449,450,452,456,464,480],
  [77,85,89,92,390,394,402,417,418,420,424,432,450,480],
  [92,108,116,120,389,390,393,394,401,402,417,418,449,450]]

def roots15 : Array (List Nat) := #[[71,75,77,78,401,402,404,408,417,418,420,424,432,464,480]]

def roots16 : Array (List Nat) := #[]

theorem thirteen_roots : roots13.toList = Seven.bases := by decide +kernel
theorem fourteen_roots : roots14.toList = Six.bases := by decide +kernel
theorem fifteen_in_five : ∀ a ∈ roots15.toList, a ∈ Five.bases := by
  have checked : roots15.toList.all Five.bases.contains := by decide +kernel
  simpa only [List.all_eq_true, List.contains_iff_mem] using checked

private def degreeKeys : Array Nat := #[70368946552832,70369954234368,70369985724416,70370961915904,2251799951048704,2251800958730240,2251800990220288,72057596188622848,72057629473603584,72057629474587648,2305843011362357248,73786976294906494976,73786976295946650624,73786976296986806272]
private def inv13 : Invariant 9 := gate (degreeInvariant 9) nineInvariant (tableAllows degreeKeys)
private def codes13 : Array Nat := #[18181467235352,18181613724116,18526359174930,18650106525302,18650254980272,18802296764476,18802589740082,18808489340534,18808635827376,19163969802986,19164116289828,19720635601426,19842110651674,19856148832724,20204855754752,20360431318732,20693613805568,21180356493312]

private theorem facts13 : ∀ a ∈ roots13.toList, Good 9 a ∧ tableAllows codes13 (inv13.value a) = true :=
  facts_of_check (by decide +kernel)

private theorem test13_0 : Checked 9 inv13.value (tableAllows codes13) roots14 fourBlocks
    (roots13.toList.drop 0 |>.take 1) :=
  checked_of_layer (ws := [(45438559685586380886219755176548686372059555259879347624419554785698791983708768981142005566784746705188737428520392346642255781564415,[2118012707537408,2118020760601088,2118021012259328])]) (by decide +kernel)

private theorem test13_1 : Checked 9 inv13.value (tableAllows codes13) roots14 fourBlocks
    (roots13.toList.drop 1 |>.take 1) :=
  checked_of_layer (ws := [(198433008525084520415953558394400618305835168271123046872063418428791497373756086745533989356633168630023507136788998687345229876441388100,[2118020996530689,2116848283877890])]) (by decide +kernel)

private theorem test13_2 : Checked 9 inv13.value (tableAllows codes13) roots14 fourBlocks
    (roots13.toList.drop 2 |>.take 1) :=
  checked_of_layer (ws := [(8738,[])]) (by decide +kernel)

private theorem test13_3 : Checked 9 inv13.value (tableAllows codes13) roots14 fourBlocks
    (roots13.toList.drop 3 |>.take 1) :=
  checked_of_layer (ws := [(8738,[])]) (by decide +kernel)

private theorem test13_4 : Checked 9 inv13.value (tableAllows codes13) roots14 fourBlocks
    (roots13.toList.drop 4 |>.take 1) :=
  checked_of_layer (ws := [(198426994006119532524089457065178244481089545049797383231717085462608500397022943623788804429651852433881302606655296818536373847288971266,[])]) (by decide +kernel)

private theorem test13_5 : Checked 9 inv13.value (tableAllows codes13) roots14 fourBlocks
    (roots13.toList.drop 5 |>.take 1) :=
  checked_of_layer (ws := [(681411304027131459889991069895004250956538775644360681513897061731849332606310553118304110044153342713214864005874541812688753451335695,[2118004118716929,2116977621467650,2117956301685248])]) (by decide +kernel)

private theorem test13_6 : Checked 9 inv13.value (tableAllows codes13) roots14 fourBlocks
    (roots13.toList.drop 6 |>.take 1) :=
  checked_of_layer (ws := [(166360181647248891574704851048585022206186224522548994510228774836877278468337537382398464366248374685843472657684214309738465198320,[2116860852044290,2116989701063170,2117948534686208])]) (by decide +kernel)

private theorem test13_7 : Checked 9 inv13.value (tableAllows codes13) roots14 fourBlocks
    (roots13.toList.drop 7 |>.take 1) :=
  checked_of_layer (ws := [(6764154810847886911082633231698438099491803774457110918838887525728164010174765459400445550581155889712061931097935145617849191144611270223346722161699,[2116848189506049,2116848283877889])]) (by decide +kernel)

private theorem test13_8 : Checked 9 inv13.value (tableAllows codes13) roots14 fourBlocks
    (roots13.toList.drop 8 |>.take 1) :=
  checked_of_layer (ws := [(6764154810847886953670189888934594776633531952070468068379568088561165397783526236489322286606548516100668814507724334344850863476071300195969664042020,[2116847921136129,2115676815753730])]) (by decide +kernel)

private theorem test13_9 : Checked 9 inv13.value (tableAllows codes13) roots14 fourBlocks
    (roots13.toList.drop 9 |>.take 1) :=
  checked_of_layer (ws := [(17483391281746513194438755756559660322034626984743509309391574018618479076790842875947066027249785903223966591394440606696288040949024018212560310649924,[2116848206217729,2116848284860931])]) (by decide +kernel)

private theorem test13_10 : Checked 9 inv13.value (tableAllows codes13) roots14 fourBlocks
    (roots13.toList.drop 10 |>.take 1) :=
  checked_of_layer (ws := [(3020127756635849420937526343032752221737959947207526782808570693263010815561156805965019621873928074368776640806108997805052914827332,[2118020979819010,2118021011276290])]) (by decide +kernel)

private theorem test13_11 : Checked 9 inv13.value (tableAllows codes13) roots14 fourBlocks
    (roots13.toList.drop 11 |>.take 1) :=
  checked_of_layer (ws := [(212278952032721698643340614558397997772340648935559359710617401983557494704092236262413384666286166138021217582169658553106663081949350689840825412,[2117947512324610,2117948516991490])]) (by decide +kernel)

private theorem test13_12 : Checked 9 inv13.value (tableAllows codes13) roots14 fourBlocks
    (roots13.toList.drop 12 |>.take 1) :=
  checked_of_layer (ws := [(12486997178395384330791950891241838965557466217243593658663526014017790717607560281170479186834986095708498781442735708460125854372404593566945536,[2117947716796930,2117947779711490])]) (by decide +kernel)

private theorem test13_13 : Checked 9 inv13.value (tableAllows codes13) roots14 fourBlocks
    (roots13.toList.drop 13 |>.take 1) :=
  checked_of_layer (ws := [(230360471675990911522636825948977498994688271385471416182663926277845732101864919089806952353363493613623497764704249091492518274152097096703410443332,[2118020996530691,2117947778728450])]) (by decide +kernel)

private theorem test13_14 : Checked 9 inv13.value (tableAllows codes13) roots14 fourBlocks
    (roots13.toList.drop 14 |>.take 1) :=
  checked_of_layer (ws := [(2791060701295130459709403422289937411917982825039301351480922364853654866355448025572573634740852092136239207097634794055423509015368302592,[2116976565682691,2118007357833731,2115693676855808])]) (by decide +kernel)

private theorem test13_15 : Checked 9 inv13.value (tableAllows codes13) roots14 fourBlocks
    (roots13.toList.drop 15 |>.take 1) :=
  checked_of_layer (ws := [(1636696084385208514015792110924057251286914643719471035941403615759275661371689319291876552860876617703501029195057946360222288176564630228614015614976,[])]) (by decide +kernel)

private theorem test13_16 : Checked 9 inv13.value (tableAllows codes13) roots14 fourBlocks
    (roots13.toList.drop 16 |>.take 1) :=
  checked_of_layer (ws := [(585327853502441547139165224916599464219936136333582193969087630751743009978573749470442828100184087423781755014690313630170321316676420899962880,[])]) (by decide +kernel)

private theorem test13_17 : Checked 9 inv13.value (tableAllows codes13) roots14 fourBlocks
    (roots13.toList.drop 17 |>.take 1) :=
  checked_of_layer (ws := [(1550399258200924286660181016175656400617959392312046105971227408051439025928287290886508568610063936163874438215709958066751137778761746,[])]) (by decide +kernel)

theorem step14 (base : Covers 9 13 roots13.toList) : Covers 9 14 roots14.toList :=
  advance inv13 (tableAllows codes13) base facts13 four_complete
    ((((test13_0.join test13_1).join (test13_2.join test13_3)).join ((test13_4.join test13_5).join (test13_6.join (test13_7.join test13_8)))).join (((test13_9.join test13_10).join (test13_11.join test13_12)).join ((test13_13.join test13_14).join (test13_15.join (test13_16.join test13_17)))))

private def inv14 : Invariant 9 := degreeInvariant 9
private def codes14 : Array Nat := #[2251801088753664,2251802096435200,72057596255666176]

private theorem facts14 : ∀ a ∈ roots14.toList, Good 9 a ∧ tableAllows codes14 (inv14.value a) = true :=
  facts_of_check (by decide +kernel)

private theorem test14_0 : Checked 9 inv14.value (tableAllows codes14) roots15 fourBlocks
    (roots14.toList.drop 0 |>.take 1) :=
  checked_of_layer (ws := [(255,[2116849291493888,2116861371089408])]) (by decide +kernel)

private theorem test14_1 : Checked 9 inv14.value (tableAllows codes14) roots15 fourBlocks
    (roots14.toList.drop 1 |>.take 1) :=
  checked_of_layer (ws := [(403222678808973341375856428622152984213859558944997193771398254760935728954615987615277811520890161960500562010447723942650293822663425024594194,[2116774906823168])]) (by decide +kernel)

private theorem test14_2 : Checked 9 inv14.value (tableAllows codes14) roots15 fourBlocks
    (roots14.toList.drop 2 |>.take 1) :=
  checked_of_layer (ws := [(12486994201309396386410143072304871880593069379590439875536768938594518205576674417647803596020823912808543036749281250218187605655434188040454145,[2118016435225088])]) (by decide +kernel)

private theorem test14_3 : Checked 9 inv14.value (tableAllows codes14) roots15 fourBlocks
    (roots14.toList.drop 3 |>.take 1) :=
  checked_of_layer (ws := [(3273390607896141870013230312106321625090561651719590322935978425279855121842787403705251751817717716119974183752649487116323574356893443024884641054994,[2117874417402368])]) (by decide +kernel)

theorem step15 (base : Covers 9 14 roots14.toList) : Covers 9 15 roots15.toList :=
  advance inv14 (tableAllows codes14) base facts14 four_complete
    ((test14_0.join test14_1).join (test14_2.join test14_3))

private def inv15 : Invariant 9 := degreeInvariant 9
private def codes15 : Array Nat := #[72057597393371136]

private theorem facts15 : ∀ a ∈ roots15.toList, Good 9 a ∧ tableAllows codes15 (inv15.value a) = true :=
  facts_of_check (by decide +kernel)

private theorem test15_0 : Checked 9 inv15.value (tableAllows codes15) roots16 fourBlocks
    (roots15.toList.drop 0 |>.take 1) :=
  checked_of_layer (ws := [(4,[])]) (by decide +kernel)

theorem step16 (base : Covers 9 15 roots15.toList) : Covers 9 16 roots16.toList :=
  advance inv15 (tableAllows codes15) base facts15 four_complete
    test15_0

theorem cap (base : Covers 9 15 roots15.toList) : fcFour 9 ≤ 16 :=
  empty_covers_upper (step16 base)

#print axioms step14
#print axioms step15
#print axioms cap
end ThreeProblems.FCSearch.RootChain
