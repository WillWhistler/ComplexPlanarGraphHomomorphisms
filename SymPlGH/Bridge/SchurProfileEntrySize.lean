module

public import SymPlGH.Bridge.UniformFiniteMinorQuotientSize
public import SymPlGH.Algorithm.Pfaffian.SchurPrefixProfileMinor

/-!
# Uniform bit-size bound for every successful Pfaffian Schur state

An adaptive profile presents every current entry as an original
selected-minor quotient. The polynomial here depends only on the fixed
number-field presentation, regardless of the matrix dimension, number
of successful pivots, or the pivot sequence.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Algorithm.Pfaffian

/-- Every entry of every successful Schur state is bounded in bit size by a uniform polynomial in
    the original input size. -/
theorem PfaffianSchurProfile.current_entry_size_le_uniformPolynomial
    {d : ℕ} (P : Presentation d)
    {N k m : ℕ}
    {original : Matrix (Fin (2 * N))
      (Fin (2 * N)) P.K}
    {current : Matrix (Fin (2 * m))
      (Fin (2 * m)) P.K}
    (profile : PfaffianSchurProfile N k m
      original current)
    (row column : Fin (2 * m)) :
    P.bitEncoding.size (current row column) ≤
      (uniformMinorQuotientPolynomial P).eval
        ((presentationDeterminantMatrixEncoding
          P (2 * N)).size original) := by
  have hcard :
      Fintype.card (PfaffianPrefixIndex k) +
        2 * m = 2 * N := by
    have h := Fintype.card_congr profile.order
    simpa only [Fintype.card_sum,
      Fintype.card_fin] using h
  have hm : 0 < m := by
    have hrow := row.isLt
    omega
  have hfirst :
      Fintype.card (Sum (PfaffianPrefixIndex k)
        Unit) ≤ 2 * N := by
    simp only [Fintype.card_sum,
      Fintype.card_unit]
    omega
  have hsecond :
      Fintype.card (PfaffianPrefixIndex k) ≤
        2 * N := by omega
  rw [profile.current_entry_eq_originalMinors
    row column]
  exact selectedFiniteMinorQuotient_size_le_uniformPolynomial
    P (2 * N) hfirst hsecond original
    (profile.order ∘ borderedRowSelector row)
    (profile.order ∘ borderedColumnSelector column)
    (profile.order ∘ Sum.inl)
    (profile.order ∘ Sum.inl)

/-- The same bound in the physical nested-row encoding used by the
standard TM2 Pfaffian fold. -/
theorem PfaffianSchurProfile.current_entry_size_le_physicalRows
    {d : ℕ} (P : Presentation d)
    {N k m : ℕ}
    {original : Matrix (Fin (2 * N))
      (Fin (2 * N)) P.K}
    {current : Matrix (Fin (2 * m))
      (Fin (2 * m)) P.K}
    (profile : PfaffianSchurProfile N k m
      original current)
    (row column : Fin (2 * m)) :
    P.bitEncoding.size (current row column) ≤
      (uniformMinorQuotientPolynomial P).eval
        ((presentationNumericMatrixEncoding P).size
          (presentationMatrixRows original)) := by
  rw [← presentationDeterminantMatrixEncoding_size_eq_rows]
  exact PfaffianSchurProfile.current_entry_size_le_uniformPolynomial
    P profile row column

end SymPlGH.Bridge
