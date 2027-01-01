module

public import SymPlGH.Bridge.FixedPairingVocabulary

/-!
# The algebraic inverse of an actual weighted swap

A full-support weighted swap is a monomial matrix. Its inverse is another
weighted swap with the reversed reciprocal weight. The actual-gadget
inverse still requires finite planar type and uses projective torsion.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

variable {F : Type} [Field F] {d : ℕ}

/-- A full-support weighted swap has the explicit inverse obtained by
reciprocating its weight after reversing the two input colours. -/
theorem weightedSwapMatrix_mul_inverse
    (weight : Domain d → Domain d → F)
    (hweight : ∀ x y, weight x y ≠ 0) :
    weightedSwapMatrix weight *
        weightedSwapMatrix
          (fun x y => (weight y x)⁻¹) =
      (1 : Matrix (Fin 2 → Domain d)
        (Fin 2 → Domain d) F) := by
  classical
  ext output input
  simp [Matrix.mul_apply, weightedSwapMatrix,
    Function.comp_def,
    Fin.rev_rev, Matrix.one_apply]
  simp [hweight]

/-- The weighted swap matrix with nonzero weights is invertible with explicit inverse. -/
theorem weightedSwapMatrix_inverse_mul
    (weight : Domain d → Domain d → F)
    (hweight : ∀ x y, weight x y ≠ 0) :
    weightedSwapMatrix
        (fun x y => (weight y x)⁻¹) *
      weightedSwapMatrix weight =
        (1 : Matrix (Fin 2 → Domain d)
          (Fin 2 → Domain d) F) := by
  let inverseWeight : Domain d → Domain d → F :=
    fun x y => (weight y x)⁻¹
  have hinverse : ∀ x y, inverseWeight x y ≠ 0 := by
    intro x y
    exact inv_ne_zero (hweight y x)
  simpa only [inverseWeight, inv_inv] using
    weightedSwapMatrix_mul_inverse inverseWeight hinverse

end SymPlGH.Bridge
