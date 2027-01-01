module

public import SymPlGH.Algorithm.Pfaffian.SchurComplementMinor
public import SymPlGH.Bridge.UniformFiniteMinorQuotientSize

/-!
# Original-minor size of a row-pivot Schur state

Ordinary Gaussian row elimination chooses a row and a column at each
successful pivot. Their orders are independent, unlike the paired
row/column order of skew Pfaffian elimination. A profile records the
exact invariant needed for the compact feature-basis builder: the
current residual is the Schur complement of an invertible selected
prefix in one original square matrix.

Every current entry is then a quotient of two minors of that original
matrix, and its encoded fixed-presentation size has a uniform
polynomial bound. The profile is an explicit hypothesis here; this
module does not infer a repeated-elimination bit
bound merely from one-step arithmetic costs.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Algorithm.Pfaffian
open scoped Matrix

/-- A selected invertible row/column prefix of the original matrix,
with its current Gaussian residual. Row and column orders may differ. -/
structure RowPivotSchurProfile
    {K : Type*} [Field K]
    {n : ℕ} {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    (original : Matrix (Fin n) (Fin n) K)
    (current : Matrix κ κ K) where
  rowOrder : Sum ι κ ≃ Fin n
  columnOrder : Sum ι κ ≃ Fin n
  prefixInvertible : Invertible
    ((original.submatrix rowOrder columnOrder).toBlocks₁₁)
  current_eq :
    let O := original.submatrix rowOrder columnOrder
    letI : Invertible O.toBlocks₁₁ := prefixInvertible
    current = O.toBlocks₂₂ -
      O.toBlocks₂₁ * ⅟O.toBlocks₁₁ * O.toBlocks₁₂

/-- A residual entry is a bordered selected minor divided by the
selected pivot-prefix minor of the original matrix. -/
theorem RowPivotSchurProfile.current_entry_eq_originalMinors
    {K : Type*} [Field K]
    {n : ℕ} {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    {original : Matrix (Fin n) (Fin n) K}
    {current : Matrix κ κ K}
    (profile : RowPivotSchurProfile (ι := ι) original current)
    (row column : κ) :
    current row column =
      (original.submatrix
        (profile.rowOrder ∘ borderedRowSelector row)
        (profile.columnOrder ∘ borderedColumnSelector column)).det /
      (original.submatrix
        (profile.rowOrder ∘ Sum.inl)
        (profile.columnOrder ∘ Sum.inl)).det := by
  let O := original.submatrix
    profile.rowOrder profile.columnOrder
  let A := O.toBlocks₁₁
  let B := O.toBlocks₁₂
  let C := O.toBlocks₂₁
  let D := O.toBlocks₂₂
  letI : Invertible A := profile.prefixInvertible
  have hcurrent : current = D - C * ⅟A * B :=
    profile.current_eq
  have hblocks : Matrix.fromBlocks A B C D = O :=
    Matrix.fromBlocks_toBlocks O
  rw [congrArg (fun M : Matrix κ κ K => M row column) hcurrent]
  rw [schurComplementEntry_eq_twoSubmatrixDets_div
    A B C D row column]
  rw [hblocks]
  simp only [O, Matrix.submatrix_submatrix]

/-- Every entry of a supplied ordinary Gaussian Schur profile has
one size bound in the *original* matrix word, independent of the
number or order of successful row pivots. -/
theorem RowPivotSchurProfile.current_entry_size_le_uniformPolynomial
    {d : ℕ} (P : Presentation d)
    {n : ℕ} {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    {original : Matrix (Fin n) (Fin n) P.K}
    {current : Matrix κ κ P.K}
    (profile : RowPivotSchurProfile (ι := ι) original current)
    (row column : κ) :
    P.bitEncoding.size (current row column) ≤
      (uniformMinorQuotientPolynomial P).eval
        ((presentationDeterminantMatrixEncoding P n).size
          original) := by
  have hcard : Fintype.card ι + Fintype.card κ = n := by
    have h := Fintype.card_congr profile.rowOrder
    simpa only [Fintype.card_sum, Fintype.card_fin] using h
  have hκ : 0 < Fintype.card κ :=
    Fintype.card_pos_iff.mpr ⟨row⟩
  have hfirst :
      Fintype.card (Sum ι Unit) ≤ n := by
    simp only [Fintype.card_sum, Fintype.card_unit]
    omega
  have hsecond : Fintype.card ι ≤ n := by omega
  rw [profile.current_entry_eq_originalMinors row column]
  exact selectedFiniteMinorQuotient_size_le_uniformPolynomial
    P n hfirst hsecond original
    (profile.rowOrder ∘ borderedRowSelector row)
    (profile.columnOrder ∘ borderedColumnSelector column)
    (profile.rowOrder ∘ Sum.inl)
    (profile.columnOrder ∘ Sum.inl)

end SymPlGH.Bridge
