module

public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedPhysicalPaidRows
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.FramedListAppend

/-!
# Costed free-circle padding for the mixed physical CSP code

Each copied free circle is an isolated variable in the OpenCSP
writer. The padding machine appends its zero-port numeric row after
the physical gadget rows. Unary occurrence count pays for all rows.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity.Structured

abbrev U_booleanCSPCaiFuMixedPhysicalCirclePaddingProgram := unaryNatBitEncoding
abbrev N_booleanCSPCaiFuMixedPhysicalCirclePaddingProgram := natBitEncoding
abbrev R_booleanCSPCaiFuMixedPhysicalCirclePaddingProgram := numericRowBitEncoding
abbrev Input_booleanCSPCaiFuMixedPhysicalCirclePaddingProgram := prodBitEncoding numericCodeBitEncoding U_booleanCSPCaiFuMixedPhysicalCirclePaddingProgram

/-- Append one isolated left row per fixed gadget free circle and
source occurrence. The source occurrence count is unary encoded. -/
noncomputable def PaletteFormalBoundary.physicalCirclePaddingProgram
    {F : Type} [Field F] {d n : ℕ}
    {palette : Palette F d}
    (actual : PaletteFormalBoundary palette (fun _ : Fin n => false)) :
    Program (NumericCode × ℕ) NumericCode Input_booleanCSPCaiFuMixedPhysicalCirclePaddingProgram
      numericCodeBitEncoding := by
  let raw : Program _ _ Input_booleanCSPCaiFuMixedPhysicalCirclePaddingProgram numericCodeBitEncoding :=
    projectFirst numericCodeBitEncoding U_booleanCSPCaiFuMixedPhysicalCirclePaddingProgram
  let occurrence : Program _ _ Input_booleanCSPCaiFuMixedPhysicalCirclePaddingProgram U_booleanCSPCaiFuMixedPhysicalCirclePaddingProgram :=
    projectSecond numericCodeBitEncoding U_booleanCSPCaiFuMixedPhysicalCirclePaddingProgram
  let circles : Program _ _ Input_booleanCSPCaiFuMixedPhysicalCirclePaddingProgram U_booleanCSPCaiFuMixedPhysicalCirclePaddingProgram :=
    constant Input_booleanCSPCaiFuMixedPhysicalCirclePaddingProgram U_booleanCSPCaiFuMixedPhysicalCirclePaddingProgram actual.gadget.shape.circles
  let total := mulUnary.comp (occurrence.fanout circles)
  let markers := unaryRange.comp total
  let emptyRow : Program ℕ (ℕ × List ℕ) N_booleanCSPCaiFuMixedPhysicalCirclePaddingProgram R_booleanCSPCaiFuMixedPhysicalCirclePaddingProgram :=
    constant N_booleanCSPCaiFuMixedPhysicalCirclePaddingProgram R_booleanCSPCaiFuMixedPhysicalCirclePaddingProgram (0, [])
  let extra := (mapFramedList emptyRow).comp markers
  let left := (numericSideProgram false).comp raw
  let right := (numericSideProgram true).comp raw
  let paddedLeft := (appendFramedList R_booleanCSPCaiFuMixedPhysicalCirclePaddingProgram).comp (left.fanout extra)
  exact ((numericCountProgram).comp raw).fanout
    (paddedLeft.fanout right)

/-- The circle padding program appends one empty row per circle of each occurrence. -/
@[simp] theorem PaletteFormalBoundary.physicalCirclePaddingProgram_run
    {F : Type} [Field F] {d n : ℕ}
    {palette : Palette F d}
    (actual : PaletteFormalBoundary palette (fun _ : Fin n => false))
    (raw : NumericCode) (occurrenceCount : ℕ) :
    actual.physicalCirclePaddingProgram.run (raw, occurrenceCount) =
      (raw.1,
        (raw.2.1 ++ List.replicate
            (occurrenceCount * actual.gadget.shape.circles) (0, []),
         raw.2.2)) := by
  simp [PaletteFormalBoundary.physicalCirclePaddingProgram,
    numericCountProgram, numericSideProgram]
  have hfun : (constant N_booleanCSPCaiFuMixedPhysicalCirclePaddingProgram R_booleanCSPCaiFuMixedPhysicalCirclePaddingProgram (0, [])).run =
      (fun _ : ℕ => (0, [])) := by
    funext value
    exact constant_run N_booleanCSPCaiFuMixedPhysicalCirclePaddingProgram R_booleanCSPCaiFuMixedPhysicalCirclePaddingProgram (0, []) value
  rw [hfun]
  simp

/-- The paid numeric padding agrees exactly with the typed physical
circle-padding operation, including zero free circles and zero source
occurrences. -/
theorem PaletteFormalBoundary.physicalCirclePaddingProgram_typed
    {F : Type} [Field F] {d n : ℕ}
    {palette : Palette F d}
    (actual : PaletteFormalBoundary palette (fun _ : Fin n => false))
    (source : RawInstance.CheckedInstance (fixedTableFamily n))
    (raw : RawCode) :
    actual.physicalCirclePaddingProgram.run
      (raw.toNumeric, source.val.constraints.length) =
        (actual.padCopiedCircles source raw).toNumeric := by
  simp [PaletteFormalBoundary.physicalCirclePaddingProgram_run,
    PaletteFormalBoundary.padCopiedCircles,
    appendIsolatedLeftRows, RawCode.toNumeric,
    List.map_append, List.map_replicate, Row.toNumeric]

end SymPlGH.Bridge
