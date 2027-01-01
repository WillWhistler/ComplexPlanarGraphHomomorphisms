module

public import SymPlGH.Core.Boolean.BooleanModFourQuadraticSplit
public import Mathlib.Tactic.Ring

/-!
# A diagonal pivot for a full mod-four Boolean phase

The polar form of an odd unary mod-four phase has a nonzero diagonal.
A one-variable pivot removes that diagonal vector's couplings to the
remaining variables. The updated unary phase and polar coefficients
are exact, so this split can be repeated on the full polar matrix.
-/

@[expose] public section

namespace SymPlGH.Core

open LinearMap (BilinForm)

variable {V : Type*} [AddCommGroup V]
variable [Module (ZMod 2) V]

/-- Residual vector after splitting a diagonal-one vector. -/
def diagonalPivotRemainder
    (C : BilinForm (ZMod 2) V)
    (u x : V) : V :=
  x + C x u • u

/-- The diagonal pivot is orthogonal to every residual vector. -/
theorem diagonalPivotRemainder_orthogonal_left
    (C : BilinForm (ZMod 2) V)
    (u x : V)
    (huu : C u u = 1)
    (hsym : C u x = C x u) :
    C u (diagonalPivotRemainder C u x) = 0 := by
  simp [diagonalPivotRemainder, hsym, huu]
  have htwo (a : ZMod 2) : a + a = 0 := by
    fin_cases a <;> decide
  exact htwo _

/-- The full polar matrix update for a diagonal pivot. -/
theorem diagonalPivotRemainder_pairing
    (C : BilinForm (ZMod 2) V)
    (u x y : V)
    (huu : C u u = 1)
    (hsymY : C u y = C y u) :
    C (diagonalPivotRemainder C u x)
      (diagonalPivotRemainder C u y) =
        C x y + C x u * C y u := by
  simp [diagonalPivotRemainder, huu, hsymY]
  have htwo (t : ZMod 2) : t + t = 0 := by
    fin_cases t <;> rfl
  rw [htwo]
  ring

/-- The exact unary phase on a residual vector after a diagonal
pivot. The even term is essential for odd pivot coefficients. -/
theorem BooleanModFourQuadratic.diagonal_remainder_unary
    {C : BilinForm (ZMod 2) V}
    (Q : BooleanModFourQuadratic C)
    (u x : V) :
    Q (diagonalPivotRemainder C u x) =
      Q x + z4OfF2 (C x u) * Q u +
        evenLift (C x u) := by
  rw [diagonalPivotRemainder,
    Q.polar, Q.map_smul]
  simp only [BilinForm.smul_right]
  have hsq (t : ZMod 2) : t * t = t := by
    fin_cases t <;> rfl
  rw [hsq]

end SymPlGH.Core
