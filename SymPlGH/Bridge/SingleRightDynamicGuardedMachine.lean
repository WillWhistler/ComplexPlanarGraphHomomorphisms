module

public import SymPlGH.Bridge.SingleRightDynamicHostState
public import SymPlGH.Bridge.Gadget.GadgetForeignPresenceMachine
public import SymPlGH.Diagram.CodeLabelledCorollaDependentMachine
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.Constant

/-!
# Costed guarded dynamic insertion

The program reads the physical host and gadget words. Its positive
branch uses the checked insertion machine, and its zero branch keeps
the state unchanged. A fixed structural fallback totalizes the eager
positive circuit without adding a signature to the source palette.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Encoding

abbrev SingleRightDynamicGuardedMachine.C := LabelledCode (fun _ => Bool × ℕ)
open SingleRightDynamicGuardedMachine
noncomputable abbrev SingleRightDynamicGuardedMachine.E := closedLabelledRawBackedBitEncoding
noncomputable abbrev PairE := prodBitEncoding E E

def fallbackShortHost
    {d : ℕ} (P : Presentation d) (width : ℕ) : C :=
  LabelledCode.corollaDependent width (true, P.palette.right.length)

def fallbackShortGadget (width : ℕ) : C :=
  LabelledCode.corollaDependent width (true, 0)

def fallbackPositiveShortInput
    {d : ℕ} (P : Presentation d) (width : ℕ) :
    SingleRightPositiveInsertionInput P width := by
  have hh : (fallbackShortHost P width).shape.WellFormed :=
    LabelledCode.corollaDependent_wellFormed
      (SignatureCode := fun _ => Bool × ℕ) width
      (true, P.palette.right.length)
  have hg : (fallbackShortGadget width).shape.WellFormed :=
    LabelledCode.corollaDependent_wellFormed
      (SignatureCode := fun _ => Bool × ℕ) width (true, 0)
  refine ⟨(fallbackShortHost P width, fallbackShortGadget width),
    hh, ?_, ?_, hg, rfl⟩
  · apply foreignVertexCount_pos_of_foreign
      P.palette (fallbackShortHost P width)
      (⟨0, by change 0 < 1; omega⟩ :
        Fin (fallbackShortHost P width).shape.vertexCount)
    simp [fallbackShortHost, IsForeignLabel, paletteSide,
      LabelledCode.corollaDependent]
  · intro vertex _
    rfl

noncomputable def rawForeignPresentPairProgram
    {d : ℕ} (P : Presentation d) (_width : ℕ) :
    Program (C × C) Bool PairE boolBitEncoding :=
  (foreignPresentProgram P.palette).comp (projectFirst E E)

noncomputable def rawChoosePositiveShortProgram
    {d : ℕ} (P : Presentation d) (width : ℕ) :
    Program (C × C) (C × C) PairE PairE :=
  (selectByBool PairE).comp
    ((rawForeignPresentPairProgram P width).fanout
      ((Program.identity PairE).fanout
        (constant PairE PairE (fallbackPositiveShortInput P width).val)))

theorem rawChoosePositiveShortProgram_run
    {d : ℕ} (P : Presentation d) (width : ℕ) (host gadget : C) :
    (rawChoosePositiveShortProgram P width).run (host, gadget) =
      if 0 < foreignVertexCount P.palette host
      then (host, gadget)
      else (fallbackPositiveShortInput P width).val := by
  simp [rawChoosePositiveShortProgram,
    rawForeignPresentPairProgram,
    foreignPresentProgram_run]

noncomputable def SingleRightDynamicState.choosePositive
    {d : ℕ} {P : Presentation d} {width : ℕ}
    (state : SingleRightDynamicState P width) :
    SingleRightPositiveInsertionInput P width :=
  if hpositive : 0 < foreignVertexCount P.palette state.val.1
  then state.toPositive hpositive
  else fallbackPositiveShortInput P width

noncomputable def choosePositiveShortProgram
    {d : ℕ} (P : Presentation d) (width : ℕ) :
    Program (SingleRightDynamicState P width)
      (SingleRightPositiveInsertionInput P width)
      (singleRightDynamicStateBitEncoding P width)
      (singleRightPositiveInsertionInputBitEncoding P width) where
  run := SingleRightDynamicState.choosePositive
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := Subtype.val)
      (function := SingleRightDynamicState.choosePositive)
      (raw := (rawChoosePositiveShortProgram P width).outputSize)
    · intro state; rfl
    · intro state
      rcases state with ⟨⟨host, gadget⟩, hproperty⟩
      by_cases hpositive : 0 < foreignVertexCount P.palette host
      · simp [rawChoosePositiveShortProgram_run,
          SingleRightDynamicState.choosePositive, hpositive]
        rfl
      · simp [rawChoosePositiveShortProgram_run,
          SingleRightDynamicState.choosePositive, hpositive]
        rfl
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := Subtype.val)
      (function := SingleRightDynamicState.choosePositive)
      (raw := (rawChoosePositiveShortProgram P width).polytime)
    · intro state; rfl
    · intro state
      rcases state with ⟨⟨host, gadget⟩, hproperty⟩
      by_cases hpositive : 0 < foreignVertexCount P.palette host
      · simp [rawChoosePositiveShortProgram_run,
          SingleRightDynamicState.choosePositive, hpositive]
        rfl
      · simp [rawChoosePositiveShortProgram_run,
          SingleRightDynamicState.choosePositive, hpositive]
        rfl

noncomputable def statePairProgram
    {d : ℕ} (P : Presentation d) (width : ℕ) :
    Program (SingleRightDynamicState P width) (C × C)
      (singleRightDynamicStateBitEncoding P width) PairE where
  run := Subtype.val
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := id) (function := Subtype.val)
      (raw := (Program.identity
        (singleRightDynamicStateBitEncoding P width)).outputSize)
    · intro _; rfl
    · intro _; rfl
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := id) (function := Subtype.val)
      (raw := (Program.identity
        (singleRightDynamicStateBitEncoding P width)).polytime)
    · intro _; rfl
    · intro _; rfl

noncomputable def statePresenceProgram
    {d : ℕ} (P : Presentation d) (width : ℕ) :
    Program (SingleRightDynamicState P width) Bool
      (singleRightDynamicStateBitEncoding P width) boolBitEncoding :=
  (rawForeignPresentPairProgram P width).comp (statePairProgram P width)

noncomputable def stateGadgetProgram
    {d : ℕ} (P : Presentation d) (width : ℕ) :
    Program (SingleRightDynamicState P width) C
      (singleRightDynamicStateBitEncoding P width) E :=
  (projectSecond E E).comp (statePairProgram P width)

noncomputable def rawGuardedShortStepProgram
    {d : ℕ} (P : Presentation d) (width : ℕ) :
    Program (SingleRightDynamicState P width) (C × C)
      (singleRightDynamicStateBitEncoding P width) PairE := by
  let inserted :=
    ((singleRightPositiveInsertionProgram P).comp
      (choosePositiveShortProgram P width)).fanout
        (stateGadgetProgram P width)
  let branch := inserted.fanout (statePairProgram P width)
  exact (selectByBool PairE).comp
    ((statePresenceProgram P width).fanout branch)

theorem rawGuardedShortStepProgram_run
    {d : ℕ} (P : Presentation d) (width : ℕ)
    (state : SingleRightDynamicState P width) :
    (rawGuardedShortStepProgram P width).run state = state.step.val := by
  by_cases hpositive : 0 <
      foreignVertexCount P.palette state.val.1
  · simp [rawGuardedShortStepProgram,
      statePresenceProgram, statePairProgram,
      stateGadgetProgram, choosePositiveShortProgram,
      rawForeignPresentPairProgram,
      foreignPresentProgram_run,
      SingleRightDynamicState.choosePositive, hpositive,
      SingleRightDynamicState.step]
  · simp [rawGuardedShortStepProgram,
      statePresenceProgram, statePairProgram,
      stateGadgetProgram, choosePositiveShortProgram,
      rawForeignPresentPairProgram,
      foreignPresentProgram_run,
      SingleRightDynamicState.choosePositive, hpositive,
      SingleRightDynamicState.step]

/-- One uniform TMwidth performs the guarded insertion on complete encoded
host and gadget words. The dynamic short signature is only a certificate. -/
noncomputable def singleRightDynamicGuardedStepProgram
    {d : ℕ} (P : Presentation d) (width : ℕ) :
    Program (SingleRightDynamicState P width) (SingleRightDynamicState P width)
      (singleRightDynamicStateBitEncoding P width)
      (singleRightDynamicStateBitEncoding P width) where
  run := SingleRightDynamicState.step
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := id)
      (function := SingleRightDynamicState.step)
      (raw := (rawGuardedShortStepProgram P width).outputSize)
    · intro _; rfl
    · intro state
      rw [rawGuardedShortStepProgram_run]
      rfl
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := id)
      (function := SingleRightDynamicState.step)
      (raw := (rawGuardedShortStepProgram P width).polytime)
    · intro _; rfl
    · intro state
      rw [rawGuardedShortStepProgram_run]
      rfl

/-- The guarded step program performs one step. -/
@[simp] theorem singleRightDynamicGuardedStepProgram_run
    {d : ℕ} (P : Presentation d) (width : ℕ)
    (state : SingleRightDynamicState P width) :
    (singleRightDynamicGuardedStepProgram P width).run state = state.step := rfl

end SymPlGH.Bridge
