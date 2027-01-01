module

public import SymPlGH.Bridge.Gadget.GadgetFactorFoldInvariant
public import SymPlGH.Bridge.Gadget.GadgetSubstitutionUnitScalar
public import SymPlGH.Bridge.Gadget.GadgetSubstitutionZeroCircles

/-!
# Exact resources through the finite gadget fold

Unit-scalar and circle-free assumptions on the actual replacement
family pass through every guarded step, including idle steps. Thus the
finite fold's correction product is one and its final source code has
the same free-circle count as its initial host.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

variable {d : ℕ} (P : Presentation d)
variable (newLeft newRight : List (Statement.Signature P.K d))
variable (family : FixedPaletteSubstitution P newLeft newRight)

/-- The guarded step produces scalar one. -/
theorem guardedStepProgram_scalar_one
    (hunit : family.UnitScalar P newLeft newRight)
    (input : AnchoredHost P newLeft newRight) :
    ((guardedStepProgram P newLeft newRight family).run input).2 = 1 := by
  by_cases hpositive :
      0 < foreignVertexCount P.palette input.2.code
  · rw [guardedStepProgram_pos P newLeft newRight family input hpositive]
    change (input.2.replacement P newLeft newRight family
      (firstForeignVertex P.palette input.2.code hpositive)
      (firstForeignVertex_foreign P.palette input.2.code hpositive)).scalar = 1
    exact hunit _ _
      (input.2.plane.colorConsistent.1 _)
      (firstForeignVertex_foreign P.palette input.2.code hpositive)
  · have hzero : foreignVertexCount P.palette input.2.code = 0 :=
      Nat.eq_zero_of_not_pos hpositive
    rw [guardedStepProgram_zero P newLeft newRight family input hzero]

/-- The guarded step keeps the number of circles. -/
theorem guardedStepProgram_circles_eq
    (hzero : family.ZeroCircles P newLeft newRight)
    (input : AnchoredHost P newLeft newRight) :
    ((guardedStepProgram P newLeft newRight family).run input).1.code.shape.circles =
      input.2.code.shape.circles := by
  by_cases hpositive :
      0 < foreignVertexCount P.palette input.2.code
  · rw [guardedStepProgram_pos P newLeft newRight family input hpositive]
    change (input.2.replaceForeign P newLeft newRight family
      (firstForeignVertex P.palette input.2.code hpositive)
      (firstForeignVertex_foreign P.palette input.2.code hpositive)).code.shape.circles =
        input.2.code.shape.circles
    rw [input.2.replaceForeign_circles P newLeft newRight family]
    have hreplacement :
        (input.2.replacement P newLeft newRight family
          (firstForeignVertex P.palette input.2.code hpositive)
          (firstForeignVertex_foreign P.palette input.2.code hpositive)).gadget.shape.circles = 0 :=
      hzero _ _ (input.2.plane.colorConsistent.1 _)
        (firstForeignVertex_foreign P.palette input.2.code hpositive)
    rw [hreplacement, Nat.add_zero]
  · have hcount : foreignVertexCount P.palette input.2.code = 0 :=
      Nat.eq_zero_of_not_pos hpositive
    rw [guardedStepProgram_zero P newLeft newRight family input hcount]

/-- A guarded factor step keeps the product of the factors. -/
theorem guardedFactorStep_product_one
    (hunit : family.UnitScalar P newLeft newRight)
    (state : GuardedFactorState P newLeft newRight) :
    (state.step P newLeft newRight family).2.prod = state.2.prod := by
  change (((guardedStepProgram P newLeft newRight family).run state.1).2⁻¹
    :: state.2).prod = state.2.prod
  rw [guardedStepProgram_scalar_one P newLeft newRight family hunit]
  simp

/-- A guarded factor step keeps the number of circles. -/
theorem guardedFactorStep_circles_eq
    (hzero : family.ZeroCircles P newLeft newRight)
    (state : GuardedFactorState P newLeft newRight) :
    (state.step P newLeft newRight family).1.2.code.shape.circles =
      state.1.2.code.shape.circles :=
  guardedStepProgram_circles_eq P newLeft newRight family hzero state.1

/-- The guarded factor fold keeps the product of the factors. -/
theorem guardedFactorStateAfter_product_one
    (hunit : family.UnitScalar P newLeft newRight)
    (initial : GuardedFactorState P newLeft newRight)
    (markers : List Unit) :
    (guardedFactorStateAfter P newLeft newRight family
      initial markers).2.prod = initial.2.prod := by
  induction markers generalizing initial with
  | nil => rfl
  | cons marker rest ih =>
      rw [guardedFactorStateAfter_cons, ih]
      exact guardedFactorStep_product_one P newLeft newRight family hunit initial

/-- The guarded factor fold keeps the number of circles. -/
theorem guardedFactorStateAfter_circles_eq
    (hzero : family.ZeroCircles P newLeft newRight)
    (initial : GuardedFactorState P newLeft newRight)
    (markers : List Unit) :
    (guardedFactorStateAfter P newLeft newRight family
      initial markers).1.2.code.shape.circles =
        initial.1.2.code.shape.circles := by
  induction markers generalizing initial with
  | nil => rfl
  | cons marker rest ih =>
      rw [guardedFactorStateAfter_cons, ih]
      exact guardedFactorStep_circles_eq P newLeft newRight family hzero initial

/-- With unit scalars, the product of the fold factors is one. -/
theorem positiveFactorFoldOutput_product_one
    (hunit : family.UnitScalar P newLeft newRight)
    (input : PositiveClosedPaletteHost P newLeft newRight) :
    (positiveFactorFoldOutput P newLeft newRight family input).2.prod = 1 := by
  unfold positiveFactorFoldOutput
  rw [guardedFactorStateAfter_product_one P newLeft newRight family hunit]
  rfl

/-- With circle-free gadgets, the final host of the factor fold has as many circles as the input
    host. -/
theorem positiveFactorFoldFinal_circles_eq
    (hzero : family.ZeroCircles P newLeft newRight)
    (input : PositiveClosedPaletteHost P newLeft newRight) :
    (positiveFactorFoldFinal P newLeft newRight family input).code.shape.circles =
      input.val.code.shape.circles := by
  change (positiveFactorFoldOutput P newLeft newRight family
    input).1.2.code.shape.circles = _
  unfold positiveFactorFoldOutput
  exact guardedFactorStateAfter_circles_eq
    P newLeft newRight family hzero _ _

end SymPlGH.Bridge
