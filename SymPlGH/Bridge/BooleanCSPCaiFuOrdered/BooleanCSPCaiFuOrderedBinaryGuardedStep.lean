module

public import SymPlGH.Bridge.BooleanCSPCaiFuOrdered.BooleanCSPCaiFuOrderedBinaryHostState
public import SymPlGH.Diagram.CodeLabelledCorollaDependentMachine
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.Constant

/-!
# One uniform guarded insertion of the fixed actual binary gadget

The source parity bound is erased from the encoded host.  The paid branch
test, first foreign index, fixed gadget insertion, and identity branch
are all standard TM2 programs on the same raw-backed code word.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev BooleanCSPCaiFuOrderedBinaryGuardedStep.Code := LabelledCode (fun _ => Bool × ℕ)
open BooleanCSPCaiFuOrderedBinaryGuardedStep
noncomputable abbrev BooleanCSPCaiFuOrderedBinaryGuardedStep.CodeBits := closedLabelledRawBackedBitEncoding
noncomputable abbrev BooleanCSPCaiFuOrderedBinaryGuardedStep.PairBits :=
  prodBitEncoding CodeBits natBitEncoding

def BooleanCSPCaiFuOrderedBinaryGuardedStep.fallbackActualSelected
    (P : Presentation 2) : CaiFuFixedBinaryActualSelectedInput := by
  let code : Code := LabelledCode.corollaDependent 2
    (true, P.palette.right.length)
  have hwell : code.shape.WellFormed :=
    LabelledCode.corollaDependent_wellFormed
      (SignatureCode := fun _ => Bool × ℕ) 2
      (true, P.palette.right.length)
  refine ⟨⟨code, hwell, ⟨0, by change 0 < 1; omega⟩⟩, ?_⟩
  rfl

noncomputable def BooleanCSPCaiFuOrderedBinaryGuardedStep.actualRawSelectedIndexProgram
    (P : Presentation 2) :
    Program Code (Code × ℕ) CodeBits PairBits :=
  (Program.identity CodeBits).fanout
    (caiFuActualFirstRightVertexProgram P)

noncomputable def binaryRawChooseSelectedProgram
    (P : Presentation 2) :
    Program Code (Code × ℕ) CodeBits PairBits :=
  (selectByBool PairBits).comp
    ((caiFuActualForeignPresentProgram P).fanout
      ((actualRawSelectedIndexProgram P).fanout
        (constant CodeBits PairBits
          ((fallbackActualSelected P).val.code,
            (fallbackActualSelected P).val.vertex.val))))

private theorem binaryRawChooseSelectedProgram_run
    (P : Presentation 2) (code : Code) :
    (binaryRawChooseSelectedProgram P).run code =
      if (caiFuActualForeignPresentProgram P).run code
      then (code, (caiFuActualFirstRightVertexProgram P).run code)
      else ((fallbackActualSelected P).val.code,
        (fallbackActualSelected P).val.vertex.val) := by
  rfl

noncomputable def CaiFuEQcBinaryHost.chooseSelected
    (P : Presentation 2) (table : (Fin 2 → Fin 2) → P.K)
    {small : ℕ} (state : CaiFuEQcBinaryHost P table small) :
    CaiFuFixedBinaryActualSelectedInput :=
  if hpresent : (caiFuActualForeignPresentProgram P).run state.val = true
  then (state.toPositive P table hpresent).firstSelected P table
  else fallbackActualSelected P

theorem binaryRawChooseSelectedProgram_encode
    (P : Presentation 2) (table : (Fin 2 → Fin 2) → P.K)
    {small : ℕ} (state : CaiFuEQcBinaryHost P table small) :
    PairBits.encode
      ((binaryRawChooseSelectedProgram P).run state.val) =
    caiFuFixedBinaryActualSelectedInputBitEncoding.encode
      (state.chooseSelected P table) := by
  rw [binaryRawChooseSelectedProgram_run]
  by_cases hpresent :
      (caiFuActualForeignPresentProgram P).run state.val = true
  · simp only [hpresent, ite_true, CaiFuEQcBinaryHost.chooseSelected]
    change PairBits.encode
        (state.val, (caiFuActualFirstRightVertexProgram P).run state.val) =
      PairBits.encode
        (((state.toPositive P table hpresent).firstSelected P table).val.code,
          ((state.toPositive P table hpresent).firstSelected P table).val.vertex.val)
    congr 1
    apply Prod.ext
    · exact ((CaiFuEQcBinaryPositiveHost.firstSelected_code P table _).trans
        (CaiFuEQcBinaryHost.toPositive_code P table state hpresent)).symm
    · rw [CaiFuEQcBinaryPositiveHost.firstSelected_vertex_val,
        CaiFuEQcBinaryHost.toPositive_code]
  · have hfalse : (caiFuActualForeignPresentProgram P).run state.val = false := by
      cases h : (caiFuActualForeignPresentProgram P).run state.val <;>
        simp_all
    simp only [hfalse, CaiFuEQcBinaryHost.chooseSelected]
    rfl

noncomputable def binaryChooseSelectedProgram
    (P : Presentation 2) (table : (Fin 2 → Fin 2) → P.K)
    (small : ℕ) :
    Program (CaiFuEQcBinaryHost P table small)
      CaiFuFixedBinaryActualSelectedInput
      (caiFuEQcBinaryHostBitEncoding P table small)
      caiFuFixedBinaryActualSelectedInputBitEncoding where
  run := CaiFuEQcBinaryHost.chooseSelected P table
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := Subtype.val)
      (function := CaiFuEQcBinaryHost.chooseSelected P table)
      (raw := (binaryRawChooseSelectedProgram P).outputSize)
    · intro _; rfl
    · intro state
      exact binaryRawChooseSelectedProgram_encode P table state
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := Subtype.val)
      (function := CaiFuEQcBinaryHost.chooseSelected P table)
      (raw := (binaryRawChooseSelectedProgram P).polytime)
    · intro _; rfl
    · intro state
      exact binaryRawChooseSelectedProgram_encode P table state

noncomputable def binaryHostCodeProgram
    (P : Presentation 2) (table : (Fin 2 → Fin 2) → P.K)
    (small : ℕ) :
    Program (CaiFuEQcBinaryHost P table small) Code
      (caiFuEQcBinaryHostBitEncoding P table small) CodeBits :=
  (Program.identity CodeBits).restrictInput
    (predicate := fun code : Code =>
      ∃ large : ℕ, small ≤ large ∧
        ∃ host : ClosedPalettePlaneCode
          ((caiFuBoundedEQcPresentation P large).palette.extend []
            [caiFuBinaryCoreSignature table]), host.code = code)

noncomputable def binaryHostPresentProgram
    (P : Presentation 2) (table : (Fin 2 → Fin 2) → P.K)
    (small : ℕ) :
    Program (CaiFuEQcBinaryHost P table small) Bool
      (caiFuEQcBinaryHostBitEncoding P table small) boolBitEncoding :=
  (caiFuActualForeignPresentProgram P).comp
    (binaryHostCodeProgram P table small)

noncomputable def binaryRawGuardedStepProgram
    (P : Presentation 2) (table : (Fin 2 → Fin 2) → P.K)
    {small : ℕ}
    (actual : PaletteFormalBoundary
      (caiFuBoundedEQcPalette P.palette.right small)
      (fun _ : Fin 2 => false)) :
    Program (CaiFuEQcBinaryHost P table small) Code
      (caiFuEQcBinaryHostBitEncoding P table small) CodeBits := by
  let inserted := actual.fixedBinaryActualInsertionProgram.comp
    (binaryChooseSelectedProgram P table small)
  exact (selectByBool CodeBits).comp
    ((binaryHostPresentProgram P table small).fanout
      (inserted.fanout (binaryHostCodeProgram P table small)))

theorem binaryRawGuardedStepProgram_run
    (P : Presentation 2) (table : (Fin 2 → Fin 2) → P.K)
    {small : ℕ}
    (actual : PaletteFormalBoundary
      (caiFuBoundedEQcPalette P.palette.right small)
      (fun _ : Fin 2 => false))
    (scalar : P.K) (hscalar : scalar ≠ 0)
    (htable : ∀ ports : Fin 2 → Fin 2,
      actual.sourceValue ports = scalar * table ports)
    (state : CaiFuEQcBinaryHost P table small) :
    (binaryRawGuardedStepProgram P table actual).run state =
      (state.step P table actual scalar hscalar htable).val := by
  rw [CaiFuEQcBinaryHost.step_code]
  by_cases hpresent :
      (caiFuActualForeignPresentProgram P).run state.val = true
  · change (selectByBool CodeBits).run
        ((caiFuActualForeignPresentProgram P).run state.val,
          (actual.fixedBinaryActualInsertionProgram.run
            (state.chooseSelected P table), state.val)) = _
    rw [selectByBool_run]
    simp only [hpresent, ite_true, CaiFuEQcBinaryHost.chooseSelected]
    rfl
  · change (selectByBool CodeBits).run
        ((caiFuActualForeignPresentProgram P).run state.val,
          (actual.fixedBinaryActualInsertionProgram.run
            (state.chooseSelected P table), state.val)) = _
    rw [selectByBool_run]
    have hfalse : (caiFuActualForeignPresentProgram P).run state.val = false := by
      cases h : (caiFuActualForeignPresentProgram P).run state.val <;>
        simp_all
    simp [hfalse]

/-- One standard TM2 performs the guarded physical insertion on a
source-bound-independent host encoding. -/
noncomputable def caiFuEQcBinaryGuardedStepProgram
    (P : Presentation 2) (table : (Fin 2 → Fin 2) → P.K)
    {small : ℕ}
    (actual : PaletteFormalBoundary
      (caiFuBoundedEQcPalette P.palette.right small)
      (fun _ : Fin 2 => false))
    (scalar : P.K) (hscalar : scalar ≠ 0)
    (htable : ∀ ports : Fin 2 → Fin 2,
      actual.sourceValue ports = scalar * table ports) :
    Program (CaiFuEQcBinaryHost P table small)
      (CaiFuEQcBinaryHost P table small)
      (caiFuEQcBinaryHostBitEncoding P table small)
      (caiFuEQcBinaryHostBitEncoding P table small) where
  run := CaiFuEQcBinaryHost.step P table actual scalar hscalar htable
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := id)
      (function := CaiFuEQcBinaryHost.step P table actual scalar hscalar htable)
      (raw := (binaryRawGuardedStepProgram P table actual).outputSize)
    · intro _; rfl
    · intro state
      change CodeBits.encode
          ((binaryRawGuardedStepProgram P table actual).run state) =
        CodeBits.encode
          (CaiFuEQcBinaryHost.step P table actual scalar hscalar htable state).val
      rw [binaryRawGuardedStepProgram_run
        P table actual scalar hscalar htable state]
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := id)
      (function := CaiFuEQcBinaryHost.step P table actual scalar hscalar htable)
      (raw := (binaryRawGuardedStepProgram P table actual).polytime)
    · intro _; rfl
    · intro state
      change CodeBits.encode
          ((binaryRawGuardedStepProgram P table actual).run state) =
        CodeBits.encode
          (CaiFuEQcBinaryHost.step P table actual scalar hscalar htable state).val
      rw [binaryRawGuardedStepProgram_run
        P table actual scalar hscalar htable state]

/-- The guarded step program performs one replacement step. -/
@[simp] theorem caiFuEQcBinaryGuardedStepProgram_run
    (P : Presentation 2) (table : (Fin 2 → Fin 2) → P.K)
    {small : ℕ}
    (actual : PaletteFormalBoundary
      (caiFuBoundedEQcPalette P.palette.right small)
      (fun _ : Fin 2 => false))
    (scalar : P.K) (hscalar : scalar ≠ 0)
    (htable : ∀ ports : Fin 2 → Fin 2,
      actual.sourceValue ports = scalar * table ports)
    (state : CaiFuEQcBinaryHost P table small) :
    (caiFuEQcBinaryGuardedStepProgram P table actual scalar hscalar htable).run
      state = state.step P table actual scalar hscalar htable := rfl

end SymPlGH.Bridge
