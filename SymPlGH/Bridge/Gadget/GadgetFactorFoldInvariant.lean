module

public import SymPlGH.Bridge.Gadget.GadgetFactorStepMachine
public import SymPlGH.Bridge.Gadget.GadgetForeignMarkerMachine

/-!
# Prefix invariants for the guarded factor-list fold

The threaded client is total, including idle calls. Every consumed unit
marker preserves the fixed anchor, reduces the current foreign count by
one until zero, and adds one inverse scalar or one idle factor to the
ordered list. These facts hold for every initial state and every prefix,
the quantification required by the threaded fold's size envelope.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity.TM2ThreadedListFold

variable {d : ℕ} (P : Presentation d)
variable (newLeft newRight : List (Statement.Signature P.K d))
variable (family : FixedPaletteSubstitution P newLeft newRight)

/-- The semantic state reached after consuming a displayed prefix of
unit driver markers. -/
noncomputable def guardedFactorStateAfter
    (initial : GuardedFactorState P newLeft newRight)
    (markers : List Unit) :
    GuardedFactorState P newLeft newRight :=
  stateAfter
    (guardedFactorStepProgram P newLeft newRight family).run
    initial markers

/-- The guarded factor fold over no markers is the initial state. -/
@[simp]
theorem guardedFactorStateAfter_nil
    (initial : GuardedFactorState P newLeft newRight) :
    guardedFactorStateAfter P newLeft newRight
      family initial [] = initial := rfl

/-- The guarded factor state after a marker list is one fold step applied to the head and then the
    rest. -/
@[simp]
theorem guardedFactorStateAfter_cons
    (initial : GuardedFactorState P newLeft newRight)
    (marker : Unit) (rest : List Unit) :
    guardedFactorStateAfter P newLeft newRight
      family initial (marker :: rest) =
    guardedFactorStateAfter P newLeft newRight family
      (initial.step P newLeft newRight family) rest := by
  rfl

/-- The initial positive anchor is physically retained in every prefix
state. -/
theorem guardedFactorStateAfter_anchor
    (initial : GuardedFactorState P newLeft newRight)
    (markers : List Unit) :
    (guardedFactorStateAfter P newLeft newRight
      family initial markers).1.1 = initial.1.1 := by
  induction markers generalizing initial with
  | nil => rfl
  | cons marker rest ih =>
      rw [guardedFactorStateAfter_cons]
      rw [ih]
      exact guardedFactorStep_anchor
        P newLeft newRight family initial

/-- The current host has exactly the original foreign count minus the
number of consumed markers. This remains valid after the count reaches
zero because the guarded step becomes idle. -/
theorem guardedFactorStateAfter_count
    (initial : GuardedFactorState P newLeft newRight)
    (markers : List Unit) :
    foreignVertexCount P.palette
        (guardedFactorStateAfter P newLeft newRight
          family initial markers).1.2.code =
      foreignVertexCount P.palette initial.1.2.code -
        markers.length := by
  induction markers generalizing initial with
  | nil => simp
  | cons marker rest ih =>
      rw [guardedFactorStateAfter_cons, ih]
      have hstep := guardedFactorStep_count
        P newLeft newRight family initial
      simp only [List.length_cons]
      omega

/-- A one-step correction factor cancels exactly the scalar multiplying
the closed diagram value. -/
theorem guardedFactorStep_product_value
    (state : GuardedFactorState P newLeft newRight) :
    (state.step P newLeft newRight family).2.prod *
        (state.step P newLeft newRight family).1.2.diagramValue =
      state.2.prod * state.1.2.diagramValue := by
  let output := (guardedStepProgram
    P newLeft newRight family).run state.1
  have hvalue := guardedStepProgram_value
    P newLeft newRight family state.1
  have hscalar := guardedStepProgram_scalar_ne_zero
    P newLeft newRight family state.1
  change output.2 ≠ 0 at hscalar
  change (output.2⁻¹ * state.2.prod) *
      output.1.diagramValue =
    state.2.prod * state.1.2.diagramValue
  rw [hvalue]
  calc
    (output.2⁻¹ * state.2.prod) *
        (output.2 * state.1.2.diagramValue) =
      (output.2⁻¹ * output.2) *
        (state.2.prod * state.1.2.diagramValue) := by
      ac_rfl
    _ = state.2.prod * state.1.2.diagramValue := by
      simp [hscalar]

/-- The product of the recorded correction factors times the current
diagram value is invariant after every displayed prefix. -/
theorem guardedFactorStateAfter_product_value
    (initial : GuardedFactorState P newLeft newRight)
    (markers : List Unit) :
    (guardedFactorStateAfter P newLeft newRight
      family initial markers).2.prod *
        (guardedFactorStateAfter P newLeft newRight
          family initial markers).1.2.diagramValue =
      initial.2.prod * initial.1.2.diagramValue := by
  induction markers generalizing initial with
  | nil => rfl
  | cons marker rest ih =>
      rw [guardedFactorStateAfter_cons]
      exact (ih _).trans
        (guardedFactorStep_product_value
          P newLeft newRight family initial)

/-- If the initial factors come from the fixed table or are idle ones,
all factors in every prefix state obey the same finite-vocabulary rule. -/
theorem guardedFactorStateAfter_factors_mem
    (initial : GuardedFactorState P newLeft newRight)
    (markers : List Unit)
    (hinitial : ∀ factor ∈ initial.2,
      factor = 1 ∨
        factor ∈ family.inverseScalarWeights
          P newLeft newRight) :
    ∀ factor ∈
      (guardedFactorStateAfter P newLeft newRight
        family initial markers).2,
      factor = 1 ∨
        factor ∈ family.inverseScalarWeights
          P newLeft newRight := by
  induction markers generalizing initial with
  | nil => simpa using hinitial
  | cons marker rest ih =>
      rw [guardedFactorStateAfter_cons]
      apply ih
      intro factor hmem
      change factor ∈
        ((guardedStepProgram P newLeft newRight family).run
          initial.1).2⁻¹ :: initial.2 at hmem
      rcases List.mem_cons.mp hmem with hhead | htail
      · subst factor
        exact guardedFactorStep_head_mem
          P newLeft newRight family initial
      · exact hinitial factor htail

/-- Start a positive instance with its own immutable anchor, no
correction factors, and exactly as many driver markers as foreign labels. -/
noncomputable def positiveFactorFoldOutput
    (input : PositiveClosedPaletteHost P newLeft newRight) :
    GuardedFactorState P newLeft newRight :=
  guardedFactorStateAfter P newLeft newRight family
    ((input, input.val), [])
    (List.replicate
      (foreignVertexCount P.palette input.val.code) ())

/-- The semantic fixed-length fold uses exactly the unit driver emitted
by the standard polynomial-time foreign-marker machine. -/
theorem positiveFactorFoldOutput_eq_foreignMarkerDriver
    (input : PositiveClosedPaletteHost P newLeft newRight) :
    positiveFactorFoldOutput P newLeft newRight
      family input =
    guardedFactorStateAfter P newLeft newRight family
      ((input, input.val), [])
      ((foreignMarkerProgram P.palette).run input.val.code) := by
  rw [foreignMarkerProgram_eq_replicate]
  rfl

/-- The fixed-length fold consumes every foreign label. -/
theorem positiveFactorFoldOutput_zero
    (input : PositiveClosedPaletteHost P newLeft newRight) :
    foreignVertexCount P.palette
        (positiveFactorFoldOutput P newLeft newRight
          family input).1.2.code = 0 := by
  unfold positiveFactorFoldOutput
  rw [guardedFactorStateAfter_count]
  simp

/-- Every recorded factor is an inverse fixed-table scalar or the idle
factor one. For this exact-length driver, the idle branch is unnecessary,
but the more general invariant is useful for the machine size proof. -/
theorem positiveFactorFoldOutput_factors_mem
    (input : PositiveClosedPaletteHost P newLeft newRight) :
    ∀ factor ∈
      (positiveFactorFoldOutput P newLeft newRight
        family input).2,
      factor = 1 ∨
        factor ∈ family.inverseScalarWeights
          P newLeft newRight := by
  unfold positiveFactorFoldOutput
  apply guardedFactorStateAfter_factors_mem
  simp

/-- The product of recorded factors recovers the original closed diagram
value from the final extended-palette diagram. -/
theorem positiveFactorFoldOutput_value
    (input : PositiveClosedPaletteHost P newLeft newRight) :
    (positiveFactorFoldOutput P newLeft newRight
      family input).2.prod *
        (positiveFactorFoldOutput P newLeft newRight
          family input).1.2.diagramValue =
      input.val.diagramValue := by
  unfold positiveFactorFoldOutput
  have h := guardedFactorStateAfter_product_value
    P newLeft newRight family
      ((input, input.val), [])
      (List.replicate
        (foreignVertexCount P.palette input.val.code) ())
  simpa using h

/-- The zero-foreign result reinterpreted over the original palette. -/
noncomputable def positiveFactorFoldFinal
    (input : PositiveClosedPaletteHost P newLeft newRight) :
    ClosedPalettePlaneCode P.palette :=
  ((positiveFactorFoldOutput P newLeft newRight
    family input).1.2).baseOfZeroForeign
      P newLeft newRight
      (positiveFactorFoldOutput_zero
        P newLeft newRight family input)

/-- The fixed-length fold's exact semantic substitution equation. -/
theorem positiveFactorFoldFinal_value
    (input : PositiveClosedPaletteHost P newLeft newRight) :
    input.val.diagramValue =
      (positiveFactorFoldOutput P newLeft newRight
        family input).2.prod *
          (positiveFactorFoldFinal P newLeft newRight
            family input).diagramValue := by
  rw [positiveFactorFoldFinal,
    ClosedPalettePlaneCode.baseOfZeroForeign_diagramValue]
  exact (positiveFactorFoldOutput_value
    P newLeft newRight family input).symm

/-- The finite vocabulary of factors appearing in the total guarded
client includes the fixed inverse scalars and the idle factor one. -/
noncomputable def guardedFactorVocabulary : Finset P.K :=
  by
    classical
    exact insert 1 (family.inverseScalarWeights P newLeft newRight)

end SymPlGH.Bridge
