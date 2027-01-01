module

public import SymPlGH.Bridge.RowPivotSchurProfileSize
public import SymPlGH.Algorithm.Pfaffian.SchurComplementReindex

/-!
# One successful ordinary row pivot extends a Schur profile

The next selected row and column can be independently permuted into
the first residual position. A nonzero current pivot makes the
extended original prefix invertible. Schur associativity then
identifies the next physical residual with the Schur complement of
that extended prefix. This is the algebraic preservation step for
the original-minor bit-height invariant.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Problem
open scoped Matrix

variable {K : Type*} [Field K]
  {n : ℕ} {ι κ μ : Type*}
  [Fintype ι] [DecidableEq ι]
  [Fintype κ] [Fintype μ]
  {original : Matrix (Fin n) (Fin n) K}
  {current : Matrix κ κ K}

/-- Move one chosen residual row into the newly eliminated prefix,
then map back to the fixed original row index. -/
def RowPivotSchurProfile.nextRowOrder
    (profile : RowPivotSchurProfile (ι := ι) original current)
    (rowSplit : Sum Unit μ ≃ κ) :
    Sum (Sum ι Unit) μ ≃ Fin n :=
  (Equiv.sumAssoc ι Unit μ).trans
    ((Equiv.sumCongr (Equiv.refl ι) rowSplit).trans
      profile.rowOrder)

/-- The independent column permutation for the next selected pivot. -/
def RowPivotSchurProfile.nextColumnOrder
    (profile : RowPivotSchurProfile (ι := ι) original current)
    (columnSplit : Sum Unit μ ≃ κ) :
    Sum (Sum ι Unit) μ ≃ Fin n :=
  (Equiv.sumAssoc ι Unit μ).trans
    ((Equiv.sumCongr (Equiv.refl ι) columnSplit).trans
      profile.columnOrder)

omit [Fintype μ] in
theorem RowPivotSchurProfile.nextOriginal_eq_split
    (profile : RowPivotSchurProfile (ι := ι) original current)
    (rowSplit columnSplit : Sum Unit μ ≃ κ) :
    let O := original.submatrix
      profile.rowOrder profile.columnOrder
    let A := O.toBlocks₁₁
    let B := O.toBlocks₁₂
    let C := O.toBlocks₂₁
    let D := O.toBlocks₂₂
    let B₀ := B.submatrix id (columnSplit ∘ Sum.inl)
    let B₁ := B.submatrix id (columnSplit ∘ Sum.inr)
    let C₀ := C.submatrix (rowSplit ∘ Sum.inl) id
    let C₁ := C.submatrix (rowSplit ∘ Sum.inr) id
    let E := D.submatrix (rowSplit ∘ Sum.inl)
      (columnSplit ∘ Sum.inl)
    let F := D.submatrix (rowSplit ∘ Sum.inl)
      (columnSplit ∘ Sum.inr)
    let H := D.submatrix (rowSplit ∘ Sum.inr)
      (columnSplit ∘ Sum.inl)
    let J := D.submatrix (rowSplit ∘ Sum.inr)
      (columnSplit ∘ Sum.inr)
    original.submatrix
        (profile.nextRowOrder rowSplit)
        (profile.nextColumnOrder columnSplit) =
      Matrix.fromBlocks
        (Matrix.fromBlocks A B₀ C₀ E)
        (Matrix.fromRows B₁ F)
        (Matrix.fromCols C₁ H)
        J := by
  dsimp only
  ext x y
  cases x with
  | inl x =>
    cases x with
    | inl x =>
      cases y with
      | inl y => cases y <;> rfl
      | inr y => rfl
    | inr x =>
      cases y with
      | inl y => cases y <;> rfl
      | inr y => rfl
  | inr x =>
    cases y with
    | inl y => cases y <;> rfl
    | inr y => rfl

/-- The empty selected prefix is invertible and its Schur residual
is the original matrix. This is the induction base for a fixed
original candidate-feature matrix. -/
noncomputable def RowPivotSchurProfile.initial
    {K : Type*} [Field K] (n : ℕ)
    (original : Matrix (Fin n) (Fin n) K) :
    RowPivotSchurProfile (ι := Fin 0)
      original original := by
  let order : Sum (Fin 0) (Fin n) ≃ Fin n :=
    Equiv.emptySum _ _
  let O := original.submatrix order order
  have hA : O.toBlocks₁₁ =
      (1 : Matrix (Fin 0) (Fin 0) K) := by
    ext i
    exact isEmptyElim i
  let hInv : Invertible O.toBlocks₁₁ := by
    rw [hA]
    exact invertibleOne
  refine ⟨order, order, hInv, ?_⟩
  letI : Invertible O.toBlocks₁₁ := hInv
  have hC : O.toBlocks₂₁ = 0 := by
    ext i j
    exact isEmptyElim j
  have hD : O.toBlocks₂₂ = original := by
    ext i j
    rfl
  change original = O.toBlocks₂₂ -
    O.toBlocks₂₁ * ⅟O.toBlocks₁₁ * O.toBlocks₁₂
  rw [hC, hD]
  simp

/-- A nonzero selected residual pivot extends the original selected
row/column prefix and preserves the Schur-complement invariant after
one complete ordinary Gaussian clear. The pivot row and pivot column
may be chosen by different residual permutations. -/
noncomputable def RowPivotSchurProfile.step
    (profile : RowPivotSchurProfile (ι := ι) original current)
    (rowSplit columnSplit : Sum Unit μ ≃ κ)
    (hpivot : current (rowSplit (Sum.inl ()))
        (columnSplit (Sum.inl ())) ≠ 0) :
    let pivot := current.submatrix
      (rowSplit ∘ Sum.inl) (columnSplit ∘ Sum.inl)
    Σ hPivot : Invertible pivot,
      letI : Invertible pivot := hPivot
      RowPivotSchurProfile (ι := Sum ι Unit) original
        ((current.submatrix
            (rowSplit ∘ Sum.inr)
            (columnSplit ∘ Sum.inr)) -
          (current.submatrix
            (rowSplit ∘ Sum.inr)
            (columnSplit ∘ Sum.inl)) *
            ⅟pivot *
              (current.submatrix
                (rowSplit ∘ Sum.inl)
                (columnSplit ∘ Sum.inr))) := by
  let O := original.submatrix
    profile.rowOrder profile.columnOrder
  let A := O.toBlocks₁₁
  let B := O.toBlocks₁₂
  let C := O.toBlocks₂₁
  let D := O.toBlocks₂₂
  letI : Invertible A := profile.prefixInvertible
  have hcurrent : current = D - C * ⅟A * B :=
    profile.current_eq
  let B₀ := B.submatrix id (columnSplit ∘ Sum.inl)
  let B₁ := B.submatrix id (columnSplit ∘ Sum.inr)
  let C₀ := C.submatrix (rowSplit ∘ Sum.inl) id
  let C₁ := C.submatrix (rowSplit ∘ Sum.inr) id
  let E := D.submatrix (rowSplit ∘ Sum.inl)
    (columnSplit ∘ Sum.inl)
  let F := D.submatrix (rowSplit ∘ Sum.inl)
    (columnSplit ∘ Sum.inr)
  let H := D.submatrix (rowSplit ∘ Sum.inr)
    (columnSplit ∘ Sum.inl)
  let J := D.submatrix (rowSplit ∘ Sum.inr)
    (columnSplit ∘ Sum.inr)
  let S₀₀ := current.submatrix
    (rowSplit ∘ Sum.inl) (columnSplit ∘ Sum.inl)
  let S₀₁ := current.submatrix
    (rowSplit ∘ Sum.inl) (columnSplit ∘ Sum.inr)
  let S₁₀ := current.submatrix
    (rowSplit ∘ Sum.inr) (columnSplit ∘ Sum.inl)
  let S₁₁ := current.submatrix
    (rowSplit ∘ Sum.inr) (columnSplit ∘ Sum.inr)
  have hS₀₀ : S₀₀ = E - C₀ * ⅟A * B₀ := by
    dsimp only [S₀₀]
    rw [hcurrent]
    exact schurComplement_submatrix_residual
      A B C D (rowSplit ∘ Sum.inl)
        (columnSplit ∘ Sum.inl)
  have hS₀₁ : S₀₁ = F - C₀ * ⅟A * B₁ := by
    dsimp only [S₀₁]
    rw [hcurrent]
    exact schurComplement_submatrix_residual
      A B C D (rowSplit ∘ Sum.inl)
        (columnSplit ∘ Sum.inr)
  have hS₁₀ : S₁₀ = H - C₁ * ⅟A * B₀ := by
    dsimp only [S₁₀]
    rw [hcurrent]
    exact schurComplement_submatrix_residual
      A B C D (rowSplit ∘ Sum.inr)
        (columnSplit ∘ Sum.inl)
  have hS₁₁ : S₁₁ = J - C₁ * ⅟A * B₁ := by
    dsimp only [S₁₁]
    rw [hcurrent]
    exact schurComplement_submatrix_residual
      A B C D (rowSplit ∘ Sum.inr)
        (columnSplit ∘ Sum.inr)
  have hS₀₀nz : S₀₀ () () ≠ 0 := by
    simpa only [S₀₀, Matrix.submatrix_apply,
      Function.comp_apply] using hpivot
  have hdet : S₀₀.det ≠ 0 := by
    rwa [Matrix.det_unique]
  let hPivot : Invertible S₀₀ :=
    Matrix.invertibleOfIsUnitDet S₀₀
      (isUnit_iff_ne_zero.mpr hdet)
  refine ⟨hPivot, ?_⟩
  letI : Invertible S₀₀ := hPivot
  letI : Invertible (E - C₀ * ⅟A * B₀) :=
    hS₀₀ ▸ hPivot
  let combined := Matrix.fromBlocks A B₀ C₀ E
  let hCombined : Invertible combined :=
    Matrix.fromBlocks₁₁Invertible A B₀ C₀ E
  let nextO := original.submatrix
    (profile.nextRowOrder rowSplit)
    (profile.nextColumnOrder columnSplit)
  have hnextO : nextO =
      Matrix.fromBlocks combined
        (Matrix.fromRows B₁ F)
        (Matrix.fromCols C₁ H) J :=
    profile.nextOriginal_eq_split rowSplit columnSplit
  have hnext : S₁₁ - S₁₀ * ⅟S₀₀ * S₀₁ =
      J - (Matrix.fromCols C₁ H) * ⅟combined *
        (Matrix.fromRows B₁ F) := by
    rw [hS₁₁, hS₁₀, hS₀₁]
    have hinverse : ⅟S₀₀ = ⅟(E - C₀ * ⅟A * B₀) := by
      simp only [Matrix.invOf_eq_nonsing_inv, hS₀₀]
    rw [hinverse]
    exact schurComplement_twoStage A B₀ B₁ C₀ E F
      C₁ H J
  let hnextInv : Invertible nextO.toBlocks₁₁ := by
    rw [hnextO]
    exact hCombined
  refine {
    rowOrder := profile.nextRowOrder rowSplit
    columnOrder := profile.nextColumnOrder columnSplit
    prefixInvertible := hnextInv
    current_eq := ?_
  }
  · letI : Invertible nextO.toBlocks₁₁ := hnextInv
    change S₁₁ - S₁₀ * ⅟S₀₀ * S₀₁ =
      nextO.toBlocks₂₂ -
        nextO.toBlocks₂₁ * ⅟nextO.toBlocks₁₁ *
          nextO.toBlocks₁₂
    simp only [Matrix.invOf_eq_nonsing_inv] at hnext ⊢
    rw [hnextO]
    simpa only [Matrix.toBlocks_fromBlocks₁₁,
      Matrix.toBlocks_fromBlocks₁₂,
      Matrix.toBlocks_fromBlocks₂₁,
      Matrix.toBlocks_fromBlocks₂₂] using hnext

end SymPlGH.Bridge
