module

public import SymPlGH.Bridge.PfaffianAccumulatorHistory
public import SymPlGH.Complexity.PolynomialBound

/-!
# Polynomial encoded size of every successful-pivot accumulator

The history contains at most one factor per original vertex pair, plus
the initial scalar. Each signed pivot factor has one uniform polynomial
bound in the original matrix word. The fixed-field variable-product
theorem is linear in the total factor-list word, so this gives one
polynomial bound in the original physical state word.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- The polynomial bound on the size of every successful-pivot accumulator. -/
noncomputable def pfaffianAccumulatorHistoryPolynomial
    {d : ℕ} (P : Presentation d) : Polynomial ℕ :=
  Polynomial.C P.variableProductCost *
    (1 + (Polynomial.X + 1) *
      (Polynomial.X +
        signedSchurPivotSizePolynomial P + 1))

/-- The accumulator of a Pfaffian history is bounded by a uniform polynomial. -/
theorem PfaffianAccumulatorHistory.accumulator_size_le_uniformPolynomial
    {d : ℕ} (P : Presentation d)
    {N k m : ℕ}
    {original : Matrix (Fin (2 * N))
      (Fin (2 * N)) P.K}
    {initial : P.K}
    {current : Matrix (Fin (2 * m))
      (Fin (2 * m)) P.K}
    {accumulator : P.K}
    (history : PfaffianAccumulatorHistory P N k m
      original initial current accumulator) :
    P.bitEncoding.size accumulator ≤
      (pfaffianAccumulatorHistoryPolynomial P).eval
        ((prodBitEncoding
          (presentationNumericMatrixEncoding P)
          P.bitEncoding).size
            (presentationMatrixRows original,
              initial)) := by
  let Wm := (presentationNumericMatrixEncoding P).size
    (presentationMatrixRows original)
  let W := (prodBitEncoding
    (presentationNumericMatrixEncoding P)
    P.bitEncoding).size
      (presentationMatrixRows original, initial)
  let Q := signedSchurPivotSizePolynomial P
  have hmatrix : Wm ≤ W := by
    simp only [W, Wm, prodBitEncoding_size]
    omega
  have hinitial : P.bitEncoding.size initial ≤ W := by
    simp only [W, prodBitEncoding_size]
    omega
  have hrows : 2 * N ≤ Wm := by
    have h := length_le_listBitEncodingSize
      (listBitEncoding P.bitEncoding)
      (presentationMatrixRows original)
    simpa only [Wm,
      presentationNumericMatrixEncoding,
      presentationMatrixRows,
      List.length_ofFn] using h
  have hcount : history.factors.length ≤ W + 1 := by
    have hk := history.profile.pivots_le_original_halfSize
    have hlen := history.length_le
    omega
  have hfactorBound :
      pfaffianHistoryFactorBound P original initial ≤
        W + Q.eval W := by
    unfold pfaffianHistoryFactorBound
    exact Nat.add_le_add hinitial
      ((polynomial_eval_mono Q) hmatrix)
  have hfactor (factor : P.K)
      (hf : factor ∈ history.factors) :
      P.bitEncoding.size factor ≤
        W + Q.eval W :=
    (history.factor_size factor hf).trans
      hfactorBound
  have hproduct := boundedVariableFieldProduct_size_le
    P history.factors (W + 1)
      (W + Q.eval W) hcount hfactor
  rw [history.accumulator_eq]
  calc
    P.bitEncoding.size history.factors.prod ≤
        P.variableProductCost *
          (1 + (W + 1) *
            (W + Q.eval W + 1)) := hproduct
    _ = (pfaffianAccumulatorHistoryPolynomial P).eval W := by
      simp [pfaffianAccumulatorHistoryPolynomial, Q]

end SymPlGH.Bridge
