import FCNineCover.Facts
import FCNineCover.NineData
import FCNineCover.Data15
import FCNineCover.Degrees

/-! # Kernel replay of the 16-block row on nine points -/

namespace ThreeProblems.FCNineCover

open ThreeProblems.FCExact.Catalogue

set_option maxRecDepth 131072
set_option maxHeartbeats 4000000

def keep16 : Array (List Nat) := #[]

private def codes : Array Nat := #[2251837495312384,2251838502993920,2251869741121536,2251870748803072,72057597393371136,72057631654543360,72057662892670976,72057663900352512,2361183241435967651840,75557863725915403452416]

private def inv := degreeInvariant 9

private theorem facts : ∀ A ∈ keep15.toList, Good 9 A ∧ tableAllows codes (inv.value A) = true :=
  facts_of_check (by decide +kernel)

private theorem chunk0 : Checked 9 inv.value (tableAllows codes) keep16 fourBlocks (keep15.toList.drop 0 |>.take 1) :=
  checked_of_layer (ws := [(1574926549533817019340777862522454941061126848597980493588349581713860402431797996040147531790025287945563845576540720638426222892309016827200,[])]) (by decide +kernel)

private theorem chunk1 : Checked 9 inv.value (tableAllows codes) keep16 fourBlocks (keep15.toList.drop 1 |>.take 1) :=
  checked_of_layer (ws := [(0,[])]) (by decide +kernel)

private theorem chunk2 : Checked 9 inv.value (tableAllows codes) keep16 fourBlocks (keep15.toList.drop 2 |>.take 1) :=
  checked_of_layer (ws := [(8706,[])]) (by decide +kernel)

private theorem chunk3 : Checked 9 inv.value (tableAllows codes) keep16 fourBlocks (keep15.toList.drop 3 |>.take 1) :=
  checked_of_layer (ws := [(815770440467274828092390129497064054096802929193007253349942251400189798440969567936474256275316322579495987519752730027068993187739712443653,[])]) (by decide +kernel)

private theorem chunk4 : Checked 9 inv.value (tableAllows codes) keep16 fourBlocks (keep15.toList.drop 4 |>.take 1) :=
  checked_of_layer (ws := [(5954353706624798007090449105045483505645436590876869384801024035274686246841354256811429447088283998734087020723949951280073446512864002133,[])]) (by decide +kernel)

private theorem chunk5 : Checked 9 inv.value (tableAllows codes) keep16 fourBlocks (keep15.toList.drop 5 |>.take 1) :=
  checked_of_layer (ws := [(802,[])]) (by decide +kernel)

private theorem chunk6 : Checked 9 inv.value (tableAllows codes) keep16 fourBlocks (keep15.toList.drop 6 |>.take 1) :=
  checked_of_layer (ws := [(546,[])]) (by decide +kernel)

private theorem chunk7 : Checked 9 inv.value (tableAllows codes) keep16 fourBlocks (keep15.toList.drop 7 |>.take 1) :=
  checked_of_layer (ws := [(782012784425663289096062686652954393763757917634174226347369315379641455447617889462533799543025635827098101108337549994907369899420124006339909,[])]) (by decide +kernel)

private theorem chunk8 : Checked 9 inv.value (tableAllows codes) keep16 fourBlocks (keep15.toList.drop 8 |>.take 1) :=
  checked_of_layer (ws := [(51381011,[])]) (by decide +kernel)

private theorem chunk9 : Checked 9 inv.value (tableAllows codes) keep16 fourBlocks (keep15.toList.drop 9 |>.take 1) :=
  checked_of_layer (ws := [(6191632273576450798252032183727560851460,[])]) (by decide +kernel)

private theorem chunk10 : Checked 9 inv.value (tableAllows codes) keep16 fourBlocks (keep15.toList.drop 10 |>.take 1) :=
  checked_of_layer (ws := [(911550576692457308213573052466484760154976305556876457891897156953551981019959301435845048279189555927191221138188178595674793384625967417388258644,[])]) (by decide +kernel)

private theorem chunk11 : Checked 9 inv.value (tableAllows codes) keep16 fourBlocks (keep15.toList.drop 11 |>.take 1) :=
  checked_of_layer (ws := [(12486994201445722972023081823012607690900385095289780105738808948058758106937433601894464903999415559408221288070140486978467439876789253867311173,[])]) (by decide +kernel)

private theorem chunk12 : Checked 9 inv.value (tableAllows codes) keep16 fourBlocks (keep15.toList.drop 12 |>.take 1) :=
  checked_of_layer (ws := [(861602599899751868218135160217927489327308111882471606091976763409523508577794628707101523512910548304515152161664630975111108558653444662312899141,[])]) (by decide +kernel)

private theorem chunk13 : Checked 9 inv.value (tableAllows codes) keep16 fourBlocks (keep15.toList.drop 13 |>.take 1) :=
  checked_of_layer (ws := [(68738351395,[])]) (by decide +kernel)

private theorem verified : Checked 9 inv.value (tableAllows codes) keep16 fourBlocks keep15.toList := by
  exact (((chunk0.join (chunk1.join chunk2)).join ((chunk3.join chunk4).join (chunk5.join chunk6))).join ((chunk7.join (chunk8.join chunk9)).join ((chunk10.join chunk11).join (chunk12.join chunk13))))

theorem covers16 (base : Covers 9 15 keep15.toList) : Covers 9 16 keep16.toList :=
  advance inv _ base facts four_complete verified

#print axioms covers16

end ThreeProblems.FCNineCover
