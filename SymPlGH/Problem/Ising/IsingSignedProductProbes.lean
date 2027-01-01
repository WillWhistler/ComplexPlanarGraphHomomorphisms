module

public import SymPlGH.Problem.Ising.IsingBooleanSliceProbes

/-!
# Signed product probes on an Ising coordinate

A two-entry Hadamard transform converts the two recorded slices
into the unsigned contraction and the contraction with a leg sign.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.IsingProbes

open SymPlGH
open scoped BigOperators

variable {K : Type*} [Field K] {n : ℕ}

/-- The two rows pair with the product weight and the same weight
times the sign of the selected leg. -/
def signedWeight (probe : Fin n × LegWeights K n) (s : Bool) (x : Fin n → Bool) : K :=
  sliceWeight probe false x + (if s then -1 else 1) * sliceWeight probe true x

end SymPlGH.IsingProbes
