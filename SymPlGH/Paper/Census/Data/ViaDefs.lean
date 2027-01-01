module

public import SymPlGH.Paper.Census.AssemblyInterfaces

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

/-- A loop or a pendant edge. -/
def isLoopOrPendant : Op → Bool
  | .loop _ => true
  | .pendant _ => true
  | _ => false

/-- The certificate `x.2` is a loop or a pendant edge into the representative `x.1`. -/
def viaOk (steps : List StepCert) (x : ℕ × ℕ) : Bool :=
  match steps[x.2]? with
  | some c => c.dst == x.1 && isLoopOrPendant c.op
  | none => false

end SymPlGH.Paper.Census
