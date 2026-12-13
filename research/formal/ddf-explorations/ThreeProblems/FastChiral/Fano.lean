import FastChiral.Profiles

namespace FastChiral.Fano

def missing : List (Nat × Nat) := [(1,2),(2,5),(3,4),(4,1)]

def examples (x y : Fin 14) : Prop :=
  x.val<7 ∧ 7≤y.val ∧
    ((List.range 3).countP ((x.val+1) &&& (y.val-6)).testBit)%2=0 ∧
    (x.val+1,y.val-6)∉missing

instance : DecidableRel examples := fun x y => by unfold examples; infer_instance

#eval (List.range 7).map (fun k => (k+3,profiles examples (k+3)))

end FastChiral.Fano
