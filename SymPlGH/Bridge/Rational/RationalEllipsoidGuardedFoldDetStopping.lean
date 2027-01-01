module

public import SymPlGH.Bridge.Rational.RationalEllipsoidGuardedFoldDetContraction
public import SymPlGH.Core.EllipsoidDeterminantStoppingRate

/-!
# Dyadic determinant threshold after physical guarded cuts

The printed determinant contraction gives a direct integer cut-count
threshold: `8nt` nonzero guarded cuts leave determinant at most
`2⁻ᵗ`. The threshold can be compared directly with a lower bound
on the determinant of any containing ellipsoid.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core
open Matrix

/-- After at least `8nt` supplied nonzero guarded cuts from the
identity state, the printed determinant is at most `2⁻ᵗ`. -/
theorem rationalEllipsoidGuardedTypedFold_identity_det_le_two_pow
    (n t : ℕ)
    (normals : List (Fin n → ℚ))
    (hn : 2 ≤ n)
    (hnormals : ∀ normal ∈ normals,
      ∃ index : Fin n, normal index ≠ 0)
    (hcuts : (8 * n) * t ≤ normals.length) :
    let initial : RationalEllipsoidTypedState n :=
      (fun _ => 0, 1)
    let result :=
      rationalEllipsoidGuardedTypedFold
        initial [] normals
    Matrix.det
        (fun row column : Fin n =>
          (result.2 row column : ℝ)) ≤
      (1 / 2 : ℝ) ^ t := by
  exact
    (rationalEllipsoidGuardedTypedFold_identity_det_le
      n normals hn hnormals).trans
    (ellipsoid_det_contraction_le_two_pow
      n t normals.length hn hcuts)

/-- A strict determinant lower bound above `2⁻ᵗ` rules out that
many nonzero guarded cuts. -/
theorem rationalEllipsoidGuardedTypedFold_identity_length_lt_of_det_gt
    (n t : ℕ)
    (normals : List (Fin n → ℚ))
    (hn : 2 ≤ n)
    (hnormals : ∀ normal ∈ normals,
      ∃ index : Fin n, normal index ≠ 0)
    (hdet :
      (1 / 2 : ℝ) ^ t <
        Matrix.det
          (fun row column : Fin n =>
            ((rationalEllipsoidGuardedTypedFold
              (fun _ => 0, (1 : Matrix (Fin n) (Fin n) ℚ))
              [] normals).2 row column : ℝ))) :
    normals.length < (8 * n) * t := by
  by_contra hlarge
  have hcuts :
      (8 * n) * t ≤ normals.length := by
    omega
  have hupper :=
    rationalEllipsoidGuardedTypedFold_identity_det_le_two_pow
      n t normals hn hnormals hcuts
  exact (not_lt_of_ge hupper) hdet

end SymPlGH.Bridge
