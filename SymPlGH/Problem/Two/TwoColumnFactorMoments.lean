module

public import SymPlGH.Problem.Two.TwoColumnFactorRowClasses
public import SymPlGH.Problem.Binary.BinaryPowerSignature

/-!
# Binary power signatures grouped by GH twin classes

For a rank-two factorization, each factor row is the canonical twin
amplitude times its class representative's row. Consequently the
degree-`n` binary power signature is the sum over twin classes with
coefficient `twinMoment M 1 c n`. The equality holds at every arity,
including zero, and uses the twin quotient that allows zero rows.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.GHStatement

variable {K : Type} [Field K] {q : ℕ}

/-- A Boolean word has at most as many ones as its length. -/
theorem binaryOneCount_le_arity {n : ℕ} (x : Fin n → Fin 2) :
    binaryOneCount x ≤ n := by
  classical
  unfold binaryOneCount
  simpa using (Finset.card_filter_le (s := (Finset.univ : Finset (Fin n)))
    (p := fun j => x j = 1))

end SymPlGH.GHStatement
