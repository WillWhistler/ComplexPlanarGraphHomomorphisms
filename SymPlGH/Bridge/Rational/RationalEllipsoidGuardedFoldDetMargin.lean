module

public import SymPlGH.Bridge.Rational.RationalEllipsoidGuardedFoldInvariant
public import SymPlGH.Core.Matrix.MatrixDeterminantMargin

/-!
# Determinant margin of finite guarded cut sequences

The preserved quadratic margin gives a determinant lower bound at
every typed physical output of the guarded cut fold.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core
open Matrix
open scoped Classical BigOperators

/-- Every finite sequence of nonzero guarded cuts retains the
determinant lower bound supplied by its quadratic margin. -/
theorem rationalEllipsoidGuardedTypedFold_det_ge_margin_pow
    {n : ℕ}
    (state : RationalEllipsoidTypedState n)
    (completed : List Unit)
    (normals : List (Fin n → ℚ))
    (hn : 2 ≤ n)
    (hshape :
      Matrix.PosDef
        (fun row column : Fin n =>
          (state.2 row column : ℝ)))
    (hmargin : ∀ vector : Fin n → ℝ,
      (1 / (6 : ℝ) ^ completed.length) *
          (∑ index : Fin n,
            vector index ^ 2) ≤
        star vector ⬝ᵥ
          ((fun row column : Fin n =>
            (state.2 row column : ℝ)) *ᵥ vector))
    (hnormals : ∀ normal ∈ normals,
      ∃ index : Fin n, normal index ≠ 0) :
    let result :=
      rationalEllipsoidGuardedTypedFold
        state completed normals
    (1 / (6 : ℝ) ^
        (completed.length + normals.length)) ^ n ≤
      Matrix.det
        (fun row column : Fin n =>
          (result.2 row column : ℝ)) := by
  dsimp only
  let result :=
    rationalEllipsoidGuardedTypedFold
      state completed normals
  have hfold :=
    rationalEllipsoidGuardedTypedFold_shape_invariant
      state completed normals hn hshape
      hmargin hnormals
  change
    Matrix.PosDef
        (fun row column : Fin n =>
          (result.2 row column : ℝ)) ∧
      ∀ vector : Fin n → ℝ,
        (1 / (6 : ℝ) ^
            (completed.length + normals.length)) *
            (∑ index : Fin n,
              vector index ^ 2) ≤
          star vector ⬝ᵥ
            ((fun row column : Fin n =>
              (result.2 row column : ℝ)) *ᵥ
              vector) at hfold
  exact matrix_det_ge_margin_pow
    (fun row column : Fin n =>
      (result.2 row column : ℝ))
    hfold.1
    (1 / (6 : ℝ) ^
      (completed.length + normals.length))
    (by positivity) hfold.2

/-- Starting from the identity shape, `k` physical guarded cuts
leave determinant at least `(6⁻ᵏ)^n`. -/
theorem rationalEllipsoidGuardedTypedFold_identity_det_ge
    (n : ℕ)
    (normals : List (Fin n → ℚ))
    (hn : 2 ≤ n)
    (hnormals : ∀ normal ∈ normals,
      ∃ index : Fin n, normal index ≠ 0) :
    let initial : RationalEllipsoidTypedState n :=
      (fun _ => 0, 1)
    let result :=
      rationalEllipsoidGuardedTypedFold
        initial [] normals
    (1 / (6 : ℝ) ^ normals.length) ^ n ≤
      Matrix.det
        (fun row column : Fin n =>
          (result.2 row column : ℝ)) := by
  have hfold :=
    rationalEllipsoidGuardedTypedFold_identity_shape
      n normals hn hnormals
  dsimp only at hfold ⊢
  exact matrix_det_ge_margin_pow
    (fun row column : Fin n =>
      ((rationalEllipsoidGuardedTypedFold
        (fun _ => 0, 1) [] normals).2
          row column : ℝ))
    hfold.1
    (1 / (6 : ℝ) ^ normals.length)
    (by positivity) hfold.2

end SymPlGH.Bridge
