import FCSearch.Colors
import FCSearch.FiveData
import FCPositive.PairTypes

namespace ThreeProblems.FCSearch.PairSubject

structure Entry where
  marker : Nat
  partnerDegree : Nat
  ids : List Nat
  tree : Colors.Tree

structure Batch where
  degree : Nat
  anchor : Hyper.Record
  entries : Array Entry

end ThreeProblems.FCSearch.PairSubject

namespace ThreeProblems.FCSearch.PairAssembly

open ThreeProblems.FCSearch.PairSubject ThreeProblems.FCSearch.Augment

def subject (q : Batch) (e : Entry) : FCPositive.PairSide :=
  ⟨q.anchor.anchor.base,e.marker,e.partnerDegree,e.ids.map (vertex Five.pool)⟩

def subjects (batches : List Batch) : List FCPositive.PairSide :=
  batches.flatMap (fun q => q.entries.toList.map (subject q))

end ThreeProblems.FCSearch.PairAssembly
