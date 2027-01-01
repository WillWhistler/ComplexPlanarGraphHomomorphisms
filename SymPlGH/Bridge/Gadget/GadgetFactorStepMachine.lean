module

public import SymPlGH.Bridge.Gadget.GadgetGuardedStepMachine
public import SymPlGH.Bridge.Challenge.ChallengeValueMachine
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.ThreadedListFold

/-!
# A state update that records every inverse scalar

The threaded state keeps the original positive anchor, the current closed
planar host, and an ordered list of correction factors. One costed client
step applies guarded substitution, inverts its scalar with the fixed-field
program, and prepends that factor to the framed list. This module supplies
the client for a later bounded fold; the fold's uniform intermediate-state
size theorem is separate.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Encoding

variable {d : ℕ} (P : Presentation d)
variable (newLeft newRight : List (Statement.Signature P.K d))

noncomputable abbrev GadgetFactorStepMachine.closedEncoding :=
  closedPalettePlaneCodeBitEncoding
    (P.palette.extend newLeft newRight)
open GadgetFactorStepMachine

noncomputable abbrev GadgetFactorStepMachine.positiveEncoding :=
  positiveClosedPaletteHostBitEncoding P newLeft newRight

noncomputable abbrev GadgetFactorStepMachine.anchoredEncoding :=
  prodBitEncoding
    (positiveEncoding P newLeft newRight)
    (closedEncoding P newLeft newRight)

/-- Anchor, current host, and correction factors accumulated so far. -/
abbrev GuardedFactorState :=
  AnchoredHost P newLeft newRight × List P.K

noncomputable abbrev factorListEncoding :=
  listBitEncoding (valueBitEncoding P)

/-- The bit encoding of `GuardedFactorState P newLeft newRight`. -/
noncomputable def guardedFactorStateBitEncoding :
    BitEncoding (GuardedFactorState P newLeft newRight) :=
  prodBitEncoding
    (anchoredEncoding P newLeft newRight)
    (factorListEncoding P)

/-- Prepend one exact field factor to the existing framed factor list. -/
noncomputable def prependFactorProgram :
    Program (P.K × List P.K) (List P.K)
      (prodBitEncoding (valueBitEncoding P)
        (factorListEncoding P))
      (factorListEncoding P) :=
  (appendFramedList (valueBitEncoding P)).comp
    ((singletonFramedList (valueBitEncoding P)).mapFirst
      (factorListEncoding P))

@[simp]
theorem prependFactorProgram_run
    (factor : P.K) (rest : List P.K) :
    (prependFactorProgram P).run (factor, rest) =
      factor :: rest := by
  simp [prependFactorProgram]

noncomputable def rawFactorStepProgram
    (family : FixedPaletteSubstitution P newLeft newRight) :
    Program (GuardedFactorState P newLeft newRight × Unit)
      (GuardedFactorState P newLeft newRight)
      (prodBitEncoding
        (guardedFactorStateBitEncoding P newLeft newRight)
        unitBitEncoding)
      (guardedFactorStateBitEncoding P newLeft newRight) := by
  let state := projectFirst
    (guardedFactorStateBitEncoding P newLeft newRight)
    unitBitEncoding
  let anchored :=
    (projectFirst
      (anchoredEncoding P newLeft newRight)
      (factorListEncoding P)).comp state
  let factors :=
    (projectSecond
      (anchoredEncoding P newLeft newRight)
      (factorListEncoding P)).comp state
  let anchor :=
    (projectFirst
      (positiveEncoding P newLeft newRight)
      (closedEncoding P newLeft newRight)).comp anchored
  let output :=
    (guardedStepProgram P newLeft newRight family).comp
      anchored
  let next :=
    (projectFirst
      (closedEncoding P newLeft newRight)
      (valueBitEncoding P)).comp output
  let scalar :=
    (projectSecond
      (closedEncoding P newLeft newRight)
      (valueBitEncoding P)).comp output
  let inverse := (bitizedFieldInverseProgram P).comp scalar
  let newFactors := (prependFactorProgram P).comp
    (inverse.fanout factors)
  exact (anchor.fanout next).fanout newFactors

/-- The update is independent of the unit driver marker. -/
noncomputable def GuardedFactorState.step
    (family : FixedPaletteSubstitution P newLeft newRight)
    (state : GuardedFactorState P newLeft newRight) :
    GuardedFactorState P newLeft newRight :=
  let output := (guardedStepProgram
    P newLeft newRight family).run state.1
  ((state.1.1, output.1), output.2⁻¹ :: state.2)

/-- One standard polynomial-time TM2 state client records the inverse
scalar of the guarded replacement or the idle factor one. -/
noncomputable def guardedFactorStepProgram
    (family : FixedPaletteSubstitution P newLeft newRight) :
    Program (GuardedFactorState P newLeft newRight × Unit)
      (GuardedFactorState P newLeft newRight)
      (prodBitEncoding
        (guardedFactorStateBitEncoding P newLeft newRight)
        unitBitEncoding)
      (guardedFactorStateBitEncoding P newLeft newRight) :=
  (rawFactorStepProgram P newLeft newRight family).transport
    (fun input => input.1.step P newLeft newRight family)
    (by
      intro input
      simp [rawFactorStepProgram, GuardedFactorState.step,
        prependFactorProgram_run, Program.comp,
        projectFirst, projectSecond])

/-- The guarded factor step program performs one guarded factor step. -/
@[simp]
theorem guardedFactorStepProgram_run
    (family : FixedPaletteSubstitution P newLeft newRight)
    (state : GuardedFactorState P newLeft newRight)
    (marker : Unit) :
    (guardedFactorStepProgram
      P newLeft newRight family).run (state, marker) =
      state.step P newLeft newRight family := rfl

/-- Every client call records exactly one factor. -/
@[simp]
theorem guardedFactorStep_factors_length
    (family : FixedPaletteSubstitution P newLeft newRight)
    (state : GuardedFactorState P newLeft newRight) :
    (state.step P newLeft newRight family).2.length =
      state.2.length + 1 := rfl

/-- Each recorded inverse scalar belongs to the fixed finite table
vocabulary, with `1` included for idle calls. -/
theorem guardedFactorStep_head_mem
    (family : FixedPaletteSubstitution P newLeft newRight)
    (state : GuardedFactorState P newLeft newRight) :
    let factor :=
      ((guardedStepProgram P newLeft newRight family).run
        state.1).2⁻¹
    factor = 1 ∨
      factor ∈ family.inverseScalarWeights
        P newLeft newRight := by
  by_cases hpositive :
      0 < foreignVertexCount P.palette state.1.2.code
  · have hmem := certifiedFirstForeignStep_inverse_mem
      P newLeft newRight family
      (⟨state.1.2, hpositive⟩ :
        PositiveClosedPaletteHost P newLeft newRight)
    right
    rw [guardedStepProgram_pos P newLeft newRight
      family state.1 hpositive]
    exact hmem
  · have hzero : foreignVertexCount P.palette state.1.2.code = 0 :=
      Nat.eq_zero_of_not_pos hpositive
    left
    rw [guardedStepProgram_zero P newLeft newRight
      family state.1 hzero]
    simp

/-- A client call leaves the anchor untouched. -/
@[simp]
theorem guardedFactorStep_anchor
    (family : FixedPaletteSubstitution P newLeft newRight)
    (state : GuardedFactorState P newLeft newRight) :
    (state.step P newLeft newRight family).1.1 = state.1.1 :=
  rfl

/-- The state update decreases the current foreign count by one until
zero, matching the semantic termination measure. -/
theorem guardedFactorStep_count
    (family : FixedPaletteSubstitution P newLeft newRight)
    (state : GuardedFactorState P newLeft newRight) :
    foreignVertexCount P.palette
        (state.step P newLeft newRight family).1.2.code =
      foreignVertexCount P.palette state.1.2.code - 1 := by
  exact guardedStepProgram_count P newLeft newRight
    family state.1

end SymPlGH.Bridge
