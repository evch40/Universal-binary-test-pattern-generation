import Main

open Cover

#print axioms Cover.coverage
#print axioms Cover.bias
#print axioms Cover.generated
#print axioms Cover.result

def main (args : List String) : IO Unit := do
  let some m := (args.headD "64").toNat? | throw (IO.userError "expected a natural number")
  IO.println (String.ofList ((generate m).map (fun b => if b then '1' else '0')))
