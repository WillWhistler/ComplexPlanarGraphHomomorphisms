module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuFixedActualHostState
public import SymPlGH.Diagram.CodeLabelledCorollaDependentMachine
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.Constant

/-!
# One uniform guarded insertion of the fixed actual ternary gadget

The source copy bound is erased from the encoded host.  The paid branch
test, first foreign index, fixed gadget insertion, and identity branch
are all standard TM2 programs on the same raw-backed code word.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev BooleanCSPCaiFuFixedActualGuardedStep.Code := LabelledCode (fun _ => Bool × ℕ)
open BooleanCSPCaiFuFixedActualGuardedStep
noncomputable abbrev BooleanCSPCaiFuFixedActualGuardedStep.CodeBits := closedLabelledRawBackedBitEncoding
noncomputable abbrev BooleanCSPCaiFuFixedActualGuardedStep.PairBits :=
  prodBitEncoding CodeBits natBitEncoding

def BooleanCSPCaiFuFixedActualGuardedStep.fallbackActualSelected
    (P : Presentation 2) : CaiFuFixedActualSelectedInput := by
  let code : Code := LabelledCode.corollaDependent 3
    (true, P.palette.right.length)
  have hwell : code.shape.WellFormed :=
    LabelledCode.corollaDependent_wellFormed
      (SignatureCode := fun _ => Bool × ℕ) 3
      (true, P.palette.right.length)
  refine ⟨⟨code, hwell, ⟨0, by change 0 < 1; omega⟩⟩, ?_⟩
  rfl

noncomputable def BooleanCSPCaiFuFixedActualGuardedStep.actualRawSelectedIndexProgram
    (P : Presentation 2) :
    Program Code (Code × ℕ) CodeBits PairBits :=
  (Program.identity CodeBits).fanout
    (caiFuActualFirstRightVertexProgram P)

noncomputable def actualRawChooseSelectedProgram
    (P : Presentation 2) :
    Program Code (Code × ℕ) CodeBits PairBits :=
  (selectByBool PairBits).comp
    ((caiFuActualForeignPresentProgram P).fanout
      ((actualRawSelectedIndexProgram P).fanout
        (constant CodeBits PairBits
          ((fallbackActualSelected P).val.code,
            (fallbackActualSelected P).val.vertex.val))))

private theorem actualRawChooseSelectedProgram_run
    (P : Presentation 2) (code : Code) :
    (actualRawChooseSelectedProgram P).run code =
      if (caiFuActualForeignPresentProgram P).run code
      then (code, (caiFuActualFirstRightVertexProgram P).run code)
      else ((fallbackActualSelected P).val.code,
        (fallbackActualSelected P).val.vertex.val) := by
  rfl

noncomputable def CaiFuActualHost.chooseSelected
    (P : Presentation 2) (table : (Fin 3 → Fin 2) → P.K)
    {small : ℕ} (state : CaiFuActualHost P table small) :
    CaiFuFixedActualSelectedInput :=
  if hpresent : (caiFuActualForeignPresentProgram P).run state.val = true
  then (state.toPositive P table hpresent).firstSelected P table
  else fallbackActualSelected P

theorem actualRawChooseSelectedProgram_encode
    (P : Presentation 2) (table : (Fin 3 → Fin 2) → P.K)
    {small : ℕ} (state : CaiFuActualHost P table small) :
    PairBits.encode
      ((actualRawChooseSelectedProgram P).run state.val) =
    caiFuFixedActualSelectedInputBitEncoding.encode
      (state.chooseSelected P table) := by
  rw [actualRawChooseSelectedProgram_run]
  by_cases hpresent :
      (caiFuActualForeignPresentProgram P).run state.val = true
  · simp only [hpresent, ite_true, CaiFuActualHost.chooseSelected]
    change PairBits.encode
        (state.val, (caiFuActualFirstRightVertexProgram P).run state.val) =
      PairBits.encode
        (((state.toPositive P table hpresent).firstSelected P table).val.code,
          ((state.toPositive P table hpresent).firstSelected P table).val.vertex.val)
    congr 1
    apply Prod.ext
    · exact ((CaiFuActualPositiveHost.firstSelected_code P table _).trans
        (CaiFuActualHost.toPositive_code P table state hpresent)).symm
    · rw [CaiFuActualPositiveHost.firstSelected_vertex_val,
        CaiFuActualHost.toPositive_code]
  · have hfalse : (caiFuActualForeignPresentProgram P).run state.val = false := by
      cases h : (caiFuActualForeignPresentProgram P).run state.val <;>
        simp_all
    simp only [hfalse, CaiFuActualHost.chooseSelected]
    rfl

noncomputable def actualChooseSelectedProgram
    (P : Presentation 2) (table : (Fin 3 → Fin 2) → P.K)
    (small : ℕ) :
    Program (CaiFuActualHost P table small)
      CaiFuFixedActualSelectedInput
      (caiFuActualHostBitEncoding P table small)
      caiFuFixedActualSelectedInputBitEncoding where
  run := CaiFuActualHost.chooseSelected P table
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := Subtype.val)
      (function := CaiFuActualHost.chooseSelected P table)
      (raw := (actualRawChooseSelectedProgram P).outputSize)
    · intro _; rfl
    · intro state
      exact actualRawChooseSelectedProgram_encode P table state
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := Subtype.val)
      (function := CaiFuActualHost.chooseSelected P table)
      (raw := (actualRawChooseSelectedProgram P).polytime)
    · intro _; rfl
    · intro state
      exact actualRawChooseSelectedProgram_encode P table state

noncomputable def actualHostCodeProgram
    (P : Presentation 2) (table : (Fin 3 → Fin 2) → P.K)
    (small : ℕ) :
    Program (CaiFuActualHost P table small) Code
      (caiFuActualHostBitEncoding P table small) CodeBits :=
  (Program.identity CodeBits).restrictInput
    (predicate := fun code : Code =>
      ∃ large : ℕ, small ≤ large ∧
        ∃ host : ClosedPalettePlaneCode
          ((caiFuBoundedCopyPresentation P large).palette.extend []
            [caiFuActualTernarySignature table]), host.code = code)

noncomputable def actualHostPresentProgram
    (P : Presentation 2) (table : (Fin 3 → Fin 2) → P.K)
    (small : ℕ) :
    Program (CaiFuActualHost P table small) Bool
      (caiFuActualHostBitEncoding P table small) boolBitEncoding :=
  (caiFuActualForeignPresentProgram P).comp
    (actualHostCodeProgram P table small)

noncomputable def actualRawGuardedStepProgram
    (P : Presentation 2) (table : (Fin 3 → Fin 2) → P.K)
    {small : ℕ}
    (actual : PaletteFormalBoundary
      (caiFuBoundedCopyPalette P.palette.right small)
      (fun _ : Fin 3 => false)) :
    Program (CaiFuActualHost P table small) Code
      (caiFuActualHostBitEncoding P table small) CodeBits := by
  let inserted := actual.fixedActualSelectedInsertionProgram.comp
    (actualChooseSelectedProgram P table small)
  exact (selectByBool CodeBits).comp
    ((actualHostPresentProgram P table small).fanout
      (inserted.fanout (actualHostCodeProgram P table small)))

theorem actualRawGuardedStepProgram_run
    (P : Presentation 2) (table : (Fin 3 → Fin 2) → P.K)
    {small : ℕ}
    (actual : PaletteFormalBoundary
      (caiFuBoundedCopyPalette P.palette.right small)
      (fun _ : Fin 3 => false))
    (scalar : P.K) (hscalar : scalar ≠ 0)
    (htable : ∀ ports : Fin 3 → Fin 2,
      actual.sourceValue ports = scalar * table ports)
    (state : CaiFuActualHost P table small) :
    (actualRawGuardedStepProgram P table actual).run state =
      (state.step P table actual scalar hscalar htable).val := by
  rw [CaiFuActualHost.step_code]
  by_cases hpresent :
      (caiFuActualForeignPresentProgram P).run state.val = true
  · change (selectByBool CodeBits).run
        ((caiFuActualForeignPresentProgram P).run state.val,
          (actual.fixedActualSelectedInsertionProgram.run
            (state.chooseSelected P table), state.val)) = _
    rw [selectByBool_run]
    simp only [hpresent, ite_true, CaiFuActualHost.chooseSelected]
    rfl
  · change (selectByBool CodeBits).run
        ((caiFuActualForeignPresentProgram P).run state.val,
          (actual.fixedActualSelectedInsertionProgram.run
            (state.chooseSelected P table), state.val)) = _
    rw [selectByBool_run]
    have hfalse : (caiFuActualForeignPresentProgram P).run state.val = false := by
      cases h : (caiFuActualForeignPresentProgram P).run state.val <;>
        simp_all
    simp [hfalse]

/-- One standard TM2 performs the guarded physical insertion on a
source-bound-independent host encoding. -/
noncomputable def caiFuActualGuardedStepProgram
    (P : Presentation 2) (table : (Fin 3 → Fin 2) → P.K)
    {small : ℕ}
    (actual : PaletteFormalBoundary
      (caiFuBoundedCopyPalette P.palette.right small)
      (fun _ : Fin 3 => false))
    (scalar : P.K) (hscalar : scalar ≠ 0)
    (htable : ∀ ports : Fin 3 → Fin 2,
      actual.sourceValue ports = scalar * table ports) :
    Program (CaiFuActualHost P table small)
      (CaiFuActualHost P table small)
      (caiFuActualHostBitEncoding P table small)
      (caiFuActualHostBitEncoding P table small) where
  run := CaiFuActualHost.step P table actual scalar hscalar htable
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := id)
      (function := CaiFuActualHost.step P table actual scalar hscalar htable)
      (raw := (actualRawGuardedStepProgram P table actual).outputSize)
    · intro _; rfl
    · intro state
      change CodeBits.encode
          ((actualRawGuardedStepProgram P table actual).run state) =
        CodeBits.encode
          (CaiFuActualHost.step P table actual scalar hscalar htable state).val
      rw [actualRawGuardedStepProgram_run
        P table actual scalar hscalar htable state]
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := id)
      (function := CaiFuActualHost.step P table actual scalar hscalar htable)
      (raw := (actualRawGuardedStepProgram P table actual).polytime)
    · intro _; rfl
    · intro state
      change CodeBits.encode
          ((actualRawGuardedStepProgram P table actual).run state) =
        CodeBits.encode
          (CaiFuActualHost.step P table actual scalar hscalar htable state).val
      rw [actualRawGuardedStepProgram_run
        P table actual scalar hscalar htable state]

/-- The guarded step program performs one replacement step on the host. -/
@[simp] theorem caiFuActualGuardedStepProgram_run
    (P : Presentation 2) (table : (Fin 3 → Fin 2) → P.K)
    {small : ℕ}
    (actual : PaletteFormalBoundary
      (caiFuBoundedCopyPalette P.palette.right small)
      (fun _ : Fin 3 => false))
    (scalar : P.K) (hscalar : scalar ≠ 0)
    (htable : ∀ ports : Fin 3 → Fin 2,
      actual.sourceValue ports = scalar * table ports)
    (state : CaiFuActualHost P table small) :
    (caiFuActualGuardedStepProgram P table actual scalar hscalar htable).run
      state = state.step P table actual scalar hscalar htable := rfl

end SymPlGH.Bridge
