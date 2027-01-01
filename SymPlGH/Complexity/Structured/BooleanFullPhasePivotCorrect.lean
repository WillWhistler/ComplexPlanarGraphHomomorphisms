module

public import SymPlGH.Core.Boolean.BooleanModFourQuadraticPivot
public import SymPlGH.Complexity.Structured.BooleanFullPhasePivot
public import Mathlib.Tactic.Ring

/-!
# Exact interpretation of the costed full-phase pivot coefficients

The machine inputs are physically framed Boolean and four-state lists.
These theorems state the representation hypotheses under which their
entries are the coefficients of an abstract mod-four quadratic phase.
Only surviving basis indices, distinct from both pivots, are covered.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Core
open LinearMap (BilinForm)

private theorem boolToZ4_eq_z4OfF2
    (bit : Bool) :
    boolToZ4 bit = z4OfF2 (boolToF2 bit) := by
  cases bit <;> rfl

/-- Reading index `i` of the phase list built from a function `Fin n → Fin 4` returns that
    function's value at `i`. -/
@[simp] theorem booleanPhaseGet_ofFn {n : ℕ}
    (phases : Fin n → Fin 4)
    (index : Fin n) :
    booleanPhaseGet (List.ofFn phases) index.val =
      phases index := by
  simp [booleanPhaseGet]

/-- On a full physical square table, the unary machine's semantic
output is the displayed local formula. -/
theorem booleanFullPivotUnary_ofFn {n : ℕ}
    (matrix : Fin n → Fin n → Bool)
    (phases : Fin n → Fin 4)
    (p r i : Fin n) :
    booleanFullPivotUnary
      (((p.val, r.val), booleanMatrixOfFn matrix),
        List.ofFn phases) i.val =
      pivotUnaryPhase
        (phases i) (phases p) (phases r)
        (matrix i r) (matrix i p) := by
  simp [booleanFullPivotUnary,
    booleanPhaseGet_ofFn,
    booleanMatrixGet_ofFn]

/-- The updated unary tag is exactly the abstract mod-four phase
of the residual basis vector. The polar hypotheses are the precise
conditions required by the coordinate change. -/
theorem booleanFullPivotUnary_sound
    {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V]
    {n : ℕ}
    (B C : BilinForm (ZMod 2) V)
    (Q : BooleanModFourQuadratic C)
    (basis : Fin n → V)
    (matrix : Fin n → Fin n → Bool)
    (phases : Fin n → Fin 4)
    (hMatrix : ∀ i j,
      boolToF2 (matrix i j) = B (basis i) (basis j))
    (hPhases : ∀ i,
      ((phases i).val : ZMod 4) = Q (basis i))
    (p r i : Fin n)
    (hCiP : C (basis i) (basis p) =
      B (basis i) (basis p))
    (hCiR : C (basis i) (basis r) =
      B (basis i) (basis r))
    (hCpR : C (basis p) (basis r) = 1) :
    ((booleanFullPivotUnary
      (((p.val, r.val), booleanMatrixOfFn matrix),
        List.ofFn phases) i.val).val : ZMod 4) =
      Q (alternatingPairRemainder B
        (basis p) (basis r) (basis i)) := by
  rw [booleanFullPivotUnary_ofFn,
    pivotUnaryPhase_cast]
  simp only [hPhases]
  rw [boolToZ4_eq_z4OfF2,
    boolToZ4_eq_z4OfF2]
  rw [hMatrix i r, hMatrix i p]
  rw [show
      2 * z4OfF2 (B (basis i) (basis r)) *
          z4OfF2 (B (basis i) (basis p)) =
        evenLift (B (basis i) (basis r) *
          B (basis i) (basis p)) by
      simp [evenLift, z4OfF2_mul, mul_assoc]]
  exact (Q.residual_unary B (basis p)
    (basis r) (basis i) hCiP hCiR hCpR).symm

end SymPlGH.Complexity.Structured
