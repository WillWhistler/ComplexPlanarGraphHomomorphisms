module

public import SymPlGH.Core.Boolean.BooleanAlternatingMatrixPivot
public import SymPlGH.Core.Boolean.BooleanOddPhaseXor
public import Mathlib.Tactic.Ring

/-!
# Full mod-four coefficients at one Boolean pivot

The old alternating matrix records the polarization of the Boolean
quadratic sign. An independent odd unary mod-four phase creates a
diagonal Boolean polar form. When pivot basis vectors are changed,
that diagonal form creates additional residual-residual and
pivot-residual pair coefficients. The exact formulas below preserve
those terms; an F₂-only matrix shrink may be used as an independent
block only when the relevant odd-pivot terms vanish.
-/

@[expose] public section

namespace SymPlGH.Core

open LinearMap (BilinForm)

/-- The parity of a four-state phase coefficient. -/
def oddPhaseBit (phase : Fin 4) : Bool :=
  decide (phase.val % 2 = 1)

/-- The odd bit of a phase is the phase modulo two. -/
@[simp] theorem boolToF2_oddPhaseBit
    (phase : Fin 4) :
    boolToF2 (oddPhaseBit phase) =
      (phase.val : ZMod 2) := by
  fin_cases phase <;> decide

/-- Convert an exact mod-four value back to its two-bit finite tag. -/
def phaseFin4 (phase : ZMod 4) : Fin 4 :=
  ⟨phase.val, ZMod.val_lt phase⟩

/-- Reading a mod-four phase as an element of `Fin 4` and casting back gives the phase. -/
@[simp] theorem phaseFin4_cast (phase : ZMod 4) :
    ((phaseFin4 phase).val : ZMod 4) = phase := by
  exact ZMod.natCast_zmod_val phase

/-- Total unary coefficient on a residual basis vector. The final
even term is the original alternating quadratic sign. The three
original unary tags can contain odd phases. -/
def pivotUnaryPhase
    (ai ap aq : Fin 4) (alpha beta : Bool) : Fin 4 :=
  phaseFin4
    ((ai.val : ZMod 4) +
      boolToZ4 alpha * (ap.val : ZMod 4) +
      boolToZ4 beta * (aq.val : ZMod 4) +
      2 * boolToZ4 alpha * boolToZ4 beta)

/-- In `ZMod 4`, the pivot unary phase is `ai + alpha * ap + beta * aq + 2 * alpha * beta`. -/
@[simp] theorem pivotUnaryPhase_cast
    (ai ap aq : Fin 4) (alpha beta : Bool) :
    ((pivotUnaryPhase ai ap aq alpha beta).val : ZMod 4) =
      (ai.val : ZMod 4) +
        boolToZ4 alpha * (ap.val : ZMod 4) +
        boolToZ4 beta * (aq.val : ZMod 4) +
        2 * boolToZ4 alpha * boolToZ4 beta := by
  simp [pivotUnaryPhase]

/-- Full residual-residual pair coefficient. The first three terms
are the alternating-form Schur update. The final two are contributed
by odd unary phases at the pivot coordinates. -/
def pivotFullPair
    (bij aiq ajp aip ajq oddp oddq : Bool) : Bool :=
  ((booleanPivotEntry bij aiq ajp aip ajq).xor
    (oddp && aiq && ajq)).xor
      (oddq && aip && ajp)

/-- In `ZMod 2`, the pivot full pair term is the sum of the products of its Boolean inputs given by
    the pivot formula. -/
@[simp] theorem boolToF2_pivotFullPair
    (bij aiq ajp aip ajq oddp oddq : Bool) :
    boolToF2
      (pivotFullPair bij aiq ajp aip ajq oddp oddq) =
      boolToF2 bij +
        boolToF2 aiq * boolToF2 ajp +
        boolToF2 aip * boolToF2 ajq +
        boolToF2 oddp *
          boolToF2 aiq * boolToF2 ajq +
        boolToF2 oddq *
          boolToF2 aip * boolToF2 ajp := by
  simp [pivotFullPair, boolToF2_pivotEntry,
    add_assoc, mul_assoc]

/-- Odd-pivot cross coefficients between the first pivot coordinate
and a residual coordinate. -/
def pivotFirstCross (oddp alpha : Bool) : Bool :=
  oddp && alpha

/-- Odd-pivot cross coefficients between the second pivot coordinate
and a residual coordinate. -/
def pivotSecondCross (oddq beta : Bool) : Bool :=
  oddq && beta

/-- In `ZMod 2`, the first pivot cross term is the product of `oddp` and `alpha`. -/
@[simp] theorem boolToF2_pivotFirstCross
    (oddp alpha : Bool) :
    boolToF2 (pivotFirstCross oddp alpha) =
      boolToF2 oddp * boolToF2 alpha := by
  simp [pivotFirstCross]

/-- In `ZMod 2`, the second pivot cross term is the product of `oddq` and `beta`. -/
@[simp] theorem boolToF2_pivotSecondCross
    (oddq beta : Bool) :
    boolToF2 (pivotSecondCross oddq beta) =
      boolToF2 oddq * boolToF2 beta := by
  simp [pivotSecondCross]

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

end SymPlGH.Core
