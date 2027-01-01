module

public import SymPlGH.Statement.LinearFactorCoefficientHeight
public import SymPlGH.Statement.CoordinateVariableProductSize
public import Mathlib.Tactic

/-!
# Binary size of linear-factor polynomial coefficients

Every prefix coefficient of `∏ (X - C x)` has polynomial bit length in
the encoded input-node list. This bound controls the intermediate state
of a costed polynomial-coefficient fold for arbitrary-node
Lagrange interpolation.
-/

@[expose] public section

namespace SymPlGH.Statement

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- Both factors in the polynomial coefficient height invariant fit one
linear budget in the input node size. -/
theorem Presentation.linearFactor_sizes_le {d : ℕ}
    (P : Presentation d) (x : P.K) :
    Nat.size (P.linearFactorDenominator x) ≤
        (P.variableProductFactorCost + 1) *
          (P.bitEncoding.size x + 1) ∧
      Nat.size (P.linearFactorNumerator x) ≤
        (P.variableProductFactorCost + 1) *
          (P.bitEncoding.size x + 1) := by
  let K := P.variableProductFactorCost
  let S := P.bitEncoding.size x
  let M := P.dimension * P.dimension *
    commonNumeratorBound (P.coordinateValues x) *
    commonNumeratorBound P.structureValues
  have hfactor := P.variableProductFactor_size_le x
  change Nat.size (P.linearFactorDenominator x) +
      Nat.size M ≤ K * (S + 1) at hfactor
  have hadd := natBitEncoding_size_add_le
    (P.linearFactorDenominator x) M
  simp only [natBitEncoding_size_eq_natSize] at hadd
  change Nat.size (P.linearFactorNumerator x) ≤
    Nat.size (P.linearFactorDenominator x) + Nat.size M + 1
    at hadd
  constructor <;> nlinarith

end SymPlGH.Statement
