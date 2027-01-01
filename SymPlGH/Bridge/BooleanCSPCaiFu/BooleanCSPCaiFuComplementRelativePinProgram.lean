module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuComplementRelativePins
public import SymPlGH.Problem.CSPWholeFreeVariableScalar
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FixedProgramList
public import SymPlGH.Complexity.Structured.UnaryArithmetic
public import SymPlGH.Complexity.Structured.OfPolytime

/-!
# Source-paid relative-pin CSP rows

The input keeps a checked source CSP code and two ordered numeric pin
site lists. A single fresh reference variable is added at the old
variable count. Every zero pin becomes equality to that reference and
every one pin becomes disequality. Original constraints and all their
repeated scope entries are copied byte-for-byte.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_booleanCSPCaiFuComplementRelativePinProgram := natBitEncoding
abbrev U_booleanCSPCaiFuComplementRelativePinProgram := unaryNatBitEncoding
abbrev BooleanCSPCaiFuComplementRelativePinProgram.LN := listBitEncoding N_booleanCSPCaiFuComplementRelativePinProgram
open BooleanCSPCaiFuComplementRelativePinProgram
abbrev C_booleanCSPCaiFuComplementRelativePinProgram := RawConstraint.bitEncoding
abbrev BooleanCSPCaiFuComplementRelativePinProgram.LC := listBitEncoding C_booleanCSPCaiFuComplementRelativePinProgram
abbrev BooleanCSPCaiFuComplementRelativePinProgram.Raw := RawInstance.complexityBitEncoding
abbrev BooleanCSPCaiFuComplementRelativePinProgram.Pins := prodBitEncoding LN LN
abbrev Input_booleanCSPCaiFuComplementRelativePinProgram := prodBitEncoding Raw Pins
abbrev BooleanCSPCaiFuComplementRelativePinProgram.Fields := prodBitEncoding U_booleanCSPCaiFuComplementRelativePinProgram LC

/-- The total physical source-to-relative-pin transformation. -/
def caiFuRelativePinRawCode (baseLabelCount : ℕ)
    (input : RawInstance × (List ℕ × List ℕ)) : RawInstance where
  variableCount := input.1.variableCount + 1
  constraints := input.1.constraints ++
    input.2.1.map (fun site =>
      { label := baseLabelCount,
        scope := [site, input.1.variableCount] }) ++
    input.2.2.map (fun site =>
      { label := baseLabelCount + 1,
        scope := [site, input.1.variableCount] })

/-- Print one binary row from a retained reference ID and an old site. -/
noncomputable def caiFuRelativePinRowProgram (label : ℕ) :
    Program (ℕ × ℕ) RawConstraint (prodBitEncoding U_booleanCSPCaiFuComplementRelativePinProgram N_booleanCSPCaiFuComplementRelativePinProgram) C_booleanCSPCaiFuComplementRelativePinProgram := by
  let reference : Program (ℕ × ℕ) ℕ (prodBitEncoding U_booleanCSPCaiFuComplementRelativePinProgram N_booleanCSPCaiFuComplementRelativePinProgram) U_booleanCSPCaiFuComplementRelativePinProgram :=
    projectFirst U_booleanCSPCaiFuComplementRelativePinProgram N_booleanCSPCaiFuComplementRelativePinProgram
  let site : Program (ℕ × ℕ) ℕ (prodBitEncoding U_booleanCSPCaiFuComplementRelativePinProgram N_booleanCSPCaiFuComplementRelativePinProgram) N_booleanCSPCaiFuComplementRelativePinProgram :=
    projectSecond U_booleanCSPCaiFuComplementRelativePinProgram N_booleanCSPCaiFuComplementRelativePinProgram
  let referenceBinary : Program (ℕ × ℕ) ℕ
      (prodBitEncoding U_booleanCSPCaiFuComplementRelativePinProgram N_booleanCSPCaiFuComplementRelativePinProgram) N_booleanCSPCaiFuComplementRelativePinProgram :=
    unaryToBinary.comp reference
  let scope := listFixedPrograms (prodBitEncoding U_booleanCSPCaiFuComplementRelativePinProgram N_booleanCSPCaiFuComplementRelativePinProgram) N_booleanCSPCaiFuComplementRelativePinProgram
    [site, referenceBinary]
  let fields := (constant (prodBitEncoding U_booleanCSPCaiFuComplementRelativePinProgram N_booleanCSPCaiFuComplementRelativePinProgram) N_booleanCSPCaiFuComplementRelativePinProgram label).fanout scope
  have hpoly : PolytimeComputable (prodBitEncoding U_booleanCSPCaiFuComplementRelativePinProgram N_booleanCSPCaiFuComplementRelativePinProgram) C_booleanCSPCaiFuComplementRelativePinProgram
      (fun pair : ℕ × ℕ =>
        ({ label := label, scope := [pair.2, pair.1] } :
          RawConstraint)) := by
    apply PolytimeComputable.transport_encoding
      (inputMap := id)
      (function := fun pair : ℕ × ℕ =>
        ({ label := label, scope := [pair.2, pair.1] } :
          RawConstraint))
      (raw := fields.polytime)
    · intro _; rfl
    · rintro ⟨referenceID, siteID⟩
      change (prodBitEncoding N_booleanCSPCaiFuComplementRelativePinProgram LN).encode
        (fields.run (referenceID, siteID)) =
        C_booleanCSPCaiFuComplementRelativePinProgram.encode
          ({ label := label,
             scope := [siteID, referenceID] } : RawConstraint)
      simp [fields, scope, site, referenceBinary, reference]
      rfl
  exact Program.ofPolytime _ _ _ hpoly

/-- The relative pin row program writes the constraint with the given label on the site and the
    reference. -/
@[simp] theorem caiFuRelativePinRowProgram_run (label reference site : ℕ) :
    (caiFuRelativePinRowProgram label).run (reference, site) =
      ({ label := label,
         scope := [site, reference] } : RawConstraint) := rfl

/-- Print the complete target's serialized numeric fields. -/
noncomputable def caiFuRelativePinFieldsProgram
    (baseLabelCount : ℕ) :
    Program (RawInstance × (List ℕ × List ℕ))
      (ℕ × List RawConstraint) Input_booleanCSPCaiFuComplementRelativePinProgram Fields := by
  let source := projectFirst Raw Pins
  let pinLists := projectSecond Raw Pins
  let zeroPins := (projectFirst LN LN).comp pinLists
  let onePins := (projectSecond LN LN).comp pinLists
  let oldCount := RawInstance.variableCountUnaryProgram.comp source
  let newCount := successorUnary.comp oldCount
  let oldRows := RawInstance.constraintsFrameProgram.comp source
  let zeroRows := (retainedWordRow
    (caiFuRelativePinRowProgram baseLabelCount)).comp
      (oldCount.fanout zeroPins)
  let oneRows := (retainedWordRow
    (caiFuRelativePinRowProgram (baseLabelCount + 1))).comp
      (oldCount.fanout onePins)
  let rows := (appendFramedList C_booleanCSPCaiFuComplementRelativePinProgram).comp
    (((appendFramedList C_booleanCSPCaiFuComplementRelativePinProgram).comp (oldRows.fanout zeroRows)).fanout
      oneRows)
  exact newCount.fanout rows

/-- The relative pin fields program returns the serialisation of the relative pin raw code. -/
@[simp] theorem caiFuRelativePinFieldsProgram_run
    (baseLabelCount : ℕ)
    (input : RawInstance × (List ℕ × List ℕ)) :
    (caiFuRelativePinFieldsProgram baseLabelCount).run input =
      (caiFuRelativePinRawCode baseLabelCount input).serialise := by
  rcases input with ⟨code, ⟨zeros, ones⟩⟩
  simp [caiFuRelativePinFieldsProgram, caiFuRelativePinRawCode,
    RawInstance.serialise]

/-- Standard-TM2 printer of the complete raw relative-pin code.
The old source code uses a unary variable-count field, so adding a
free reference and printing all selected rows has polynomial cost. -/
noncomputable def caiFuRelativePinRawProgram
    (baseLabelCount : ℕ) :
    Program (RawInstance × (List ℕ × List ℕ)) RawInstance
      Input_booleanCSPCaiFuComplementRelativePinProgram Raw := by
  have hpoly : PolytimeComputable Input_booleanCSPCaiFuComplementRelativePinProgram Raw
      (caiFuRelativePinRawCode baseLabelCount) := by
    apply PolytimeComputable.transport_encoding
      (inputMap := id)
      (function := caiFuRelativePinRawCode baseLabelCount)
      (raw := (caiFuRelativePinFieldsProgram baseLabelCount).polytime)
    · intro _; rfl
    · intro input
      change Fields.encode
          ((caiFuRelativePinFieldsProgram baseLabelCount).run input) =
        Fields.encode
          (caiFuRelativePinRawCode baseLabelCount input).serialise
      rw [caiFuRelativePinFieldsProgram_run]
  exact Program.ofPolytime _ _ _ hpoly

/-- The relative pin raw program computes the relative pin code. -/
@[simp] theorem caiFuRelativePinRawProgram_run (baseLabelCount : ℕ)
    (input : RawInstance × (List ℕ × List ℕ)) :
    (caiFuRelativePinRawProgram baseLabelCount).run input =
      caiFuRelativePinRawCode baseLabelCount input := rfl

end SymPlGH.Bridge
