module

public import SymPlGH.Core.Finite.FiniteTableProbes

/-!
# Boolean coordinate probes for Kronecker rigidity

Products of leg weights and one selected bit distinguish any
independent pair of functions on a Boolean cube.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.IsingProbes

open SymPlGH
open scoped Classical BigOperators

variable {K : Type*} [Field K]

/-- Boolean weights on `n` legs. -/
abbrev LegWeights (K : Type*) (n : ℕ) := Fin n → Bool → K

/-- Apply a weight on each leg and retain only the bit at the named leg. -/
def sliceWeight {n : ℕ} (probe : Fin n × LegWeights K n) (b : Bool) (x : Fin n → Bool) : K :=
  (if x probe.1 = b then 1 else 0) * ∏ i, probe.2 i (x i)

end SymPlGH.IsingProbes
