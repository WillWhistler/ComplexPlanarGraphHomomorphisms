module

public import SymPlGH.Problem.AnnularFanContraction
public import SymPlGH.Problem.Ising.IsingBinaryRigidity
public import SymPlGH.Problem.Ising.IsingFanStateValue
/-!
# The untied fan test on ordered planar hosts

The edge tables belong to the all-ones component up to a
scalar. The annular contraction provides the binary test from
the supplied ordered host and cofacial closure of the frame.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.IsingProbes.AnnularFan

open PlanarHom PlanarHom.MultiGraph SymPlGH
open PlanarHom.Boolean (Cube)
open scoped Classical Matrix

variable {K : Type} [Field K] [NeZero (2 : K)] {d n : ℕ}

def identityCoefficients (enabled : Prop) (b : Bool) : K :=
  if enabled then (2 : K)⁻¹ else if b then 0 else 1

/-- The coefficients of an edge of the fan at a coordinate. -/
def edgeCoefficients (p : FanProbes K d n) (e : Edge n d) (i : Fin d) : Bool → K :=
  match e with
  | .arm j => (p i).2 j
  | .spoke _ _ | .rail _ _ _ => identityCoefficients (WireOn (p i).1 i e)

variable {V E : Type} [Fintype V] [Fintype E]

end SymPlGH.IsingProbes.AnnularFan
