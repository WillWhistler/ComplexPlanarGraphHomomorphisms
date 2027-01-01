module

public import SymPlGH.Core.Finite.FiniteTupleKronecker
public import SymPlGH.Problem.Ising.IsingSignedProductProbes

/-!
# Factorization from the two-terminal fan tables

In the character basis, a fan sends one selected bit to its first
terminal and the parity of the remaining bits to its second.
Summing over the second terminal and transforming the first gives
the product of the signed one-leg probes.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.IsingProbes

open SymPlGH
open scoped Classical BigOperators

variable {K : Type*} [Field K] {e n : ℕ}

/-- Fan probes: for each edge a leg and leg weights. -/
abbrev FanProbes (K : Type*) (e n : ℕ) := Fin e → Fin n × LegWeights K n

/-- The two terminal currents read by a fan in each coordinate. -/
def fanTerminalBits (probe : FanProbes K e n) (current : Fin e → Fin n → Bool) :
    Fin e → Bool × Bool :=
  fun i => (current i (probe i).1,
    decide ((∑ j ∈ Finset.univ.erase (probe i).1, if current i j then (1 : ℕ) else 0) % 2 = 1))

end SymPlGH.IsingProbes
