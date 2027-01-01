module

public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedLanguagePhysicalPositiveInput
public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedLanguagePhysicalZeroInput
public import SymPlGH.Complexity.Structured.SumTwoWay
public import SymPlGH.Complexity.Structured.UnaryConversion
public import SymPlGH.Complexity.Structured.Natural

/-!
# One physical Boolean CSP to fixed-palette query compiler

The accepted source contains the numeric CSP and physical variable
rotation rows. The zero-variable test is run on the encoded unary
variable count. A source-paid tag routes to the corresponding
standard-TM2 compiler without invoking the other branch.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable (P : Presentation 2)
    (language : WeightedLanguage P.K 2)
    (resource : BooleanCSPFixedLanguageRightResource language P.palette)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K 2 arity))

abbrev BooleanCSPFixedLanguagePhysicalDispatch.PhysicalBits :=
  physicalBooleanCSPBaseIncidenceBitEncoding
open BooleanCSPFixedLanguagePhysicalDispatch
abbrev BooleanCSPFixedLanguagePhysicalDispatch.RowBits :=
  listBitEncoding (listBitEncoding natBitEncoding)

/-- The only encoded fields are the numeric CSP and variable rotation
rows. The checked-language, accepted-rotation and planar-map
predicates are erased. -/
abbrev FixedLanguagePhysicalPlanarSource :=
  { input : PhysicalBooleanCSPBaseIncidence //
    ∃ hwell : input.1.WellFormed language.toIndexedArityFamily,
      ∃ haccepted : physicalRawRotationValidityProgram.run input = true,
        (physicalRawAcceptedIncidenceMap language input.1 hwell
          input.2 haccepted).IsPlanar }

/-- The bit encoding of `FixedLanguagePhysicalPlanarSource P language`. -/
noncomputable def fixedLanguagePhysicalPlanarSourceBitEncoding :
    BitEncoding (FixedLanguagePhysicalPlanarSource P language) :=
  BitEncoding.restrict PhysicalBits
    (fun input =>
      ∃ hwell : input.1.WellFormed language.toIndexedArityFamily,
        ∃ haccepted : physicalRawRotationValidityProgram.run input = true,
          (physicalRawAcceptedIncidenceMap language input.1 hwell
            input.2 haccepted).IsPlanar)

/-- The numeric CSP of a physical planar source is well formed for the language. -/
theorem FixedLanguagePhysicalPlanarSource.wellFormed
    (input : FixedLanguagePhysicalPlanarSource P language) :
    input.val.1.WellFormed language.toIndexedArityFamily :=
  Classical.choose input.property

/-- The mathematical split keeps the source bytes unchanged in
either branch. Its tag is computed by a separate standard TM2. -/
noncomputable def FixedLanguagePhysicalPlanarSource.split
    (input : FixedLanguagePhysicalPlanarSource P language) :
    FixedLanguagePhysicalPositiveSource P language ⊕
      FixedLanguagePhysicalZeroSource P language := by
  let hwell := Classical.choose input.property
  let rest := Classical.choose_spec input.property
  let haccepted := Classical.choose rest
  let hplane := Classical.choose_spec rest
  by_cases hpositive : 0 < input.val.1.variableCount
  · exact .inl ⟨input.val, ⟨hwell, haccepted, hplane, hpositive⟩⟩
  · have hzero : input.val.1.variableCount = 0 :=
      Nat.eq_zero_of_not_pos hpositive
    exact .inr ⟨input.val, ⟨hwell, haccepted, hplane, hzero⟩⟩

noncomputable def physicalUnderlyingProgram :
    Program (FixedLanguagePhysicalPlanarSource P language)
      PhysicalBooleanCSPBaseIncidence
      (fixedLanguagePhysicalPlanarSourceBitEncoding P language)
      PhysicalBits := by
  let raw := Program.identity PhysicalBits
  exact {
    run := Subtype.val
    outputSize := PolynomialOutputSize.transport_encoding
      Subtype.val Subtype.val (by intro input; rfl)
      (by intro input; rfl) raw.outputSize
    polytime := PolytimeComputable.transport_encoding
      Subtype.val Subtype.val (by intro input; rfl)
      (by intro input; rfl) raw.polytime }

/-- Source-paid decision whether the variable count is positive. The
count is physically unary in the dimension-witnessed CSP encoding. -/
noncomputable def physicalVariablePositiveProgram :
    Program (FixedLanguagePhysicalPlanarSource P language) Bool
      (fixedLanguagePhysicalPlanarSourceBitEncoding P language)
      boolBitEncoding := by
  let underlying := physicalUnderlyingProgram P language
  let source := (projectFirst RawInstance.complexityBitEncoding
    RowBits).comp underlying
  let count := unaryToBinary.comp
    (RawInstance.variableCountUnaryProgram.comp source)
  let zero := constant
    (fixedLanguagePhysicalPlanarSourceBitEncoding P language)
    natBitEncoding 0
  exact lessThan.comp (zero.fanout count)

@[simp] theorem physicalVariablePositiveProgram_run
    (input : FixedLanguagePhysicalPlanarSource P language) :
    (physicalVariablePositiveProgram P language).run input =
      decide (0 < input.val.1.variableCount) := by
  change lessThan.run
    (0, unaryToBinary.run input.val.1.variableCount) = _
  rw [unaryToBinary_run, lessThan_run]

/-- The physical variable-count test prints a one-bit branch tag
followed by the unchanged source word and its erased branch proof. -/
noncomputable def fixedLanguagePhysicalSplitProgram :
    Program (FixedLanguagePhysicalPlanarSource P language)
      (FixedLanguagePhysicalPositiveSource P language ⊕
        FixedLanguagePhysicalZeroSource P language)
      (fixedLanguagePhysicalPlanarSourceBitEncoding P language)
      (sumBitEncoding
        (fixedLanguagePhysicalPositiveSourceBitEncoding P language)
        (fixedLanguagePhysicalZeroSourceBitEncoding P language)) := by
  let underlying := physicalUnderlyingProgram P language
  let positive := (sumInl PhysicalBits PhysicalBits).comp underlying
  let zero := (sumInr PhysicalBits PhysicalBits).comp underlying
  let raw := (selectByBool
    (sumBitEncoding PhysicalBits PhysicalBits)).comp
      ((physicalVariablePositiveProgram P language).fanout
        (positive.fanout zero))
  let function := FixedLanguagePhysicalPlanarSource.split P language
  have houtput : ∀ input,
      (sumBitEncoding PhysicalBits PhysicalBits).encode
        (raw.run input) =
      (sumBitEncoding
        (fixedLanguagePhysicalPositiveSourceBitEncoding P language)
        (fixedLanguagePhysicalZeroSourceBitEncoding P language)).encode
          (function input) := by
    intro input
    by_cases hpositive : 0 < input.val.1.variableCount
    · simp [function, FixedLanguagePhysicalPlanarSource.split,
        hpositive, raw]
      rfl
    · simp [function, FixedLanguagePhysicalPlanarSource.split,
        hpositive, raw]
      rfl
  exact {
    run := function
    outputSize := PolynomialOutputSize.transport_encoding
      id function (by intro input; rfl) houtput raw.outputSize
    polytime := PolytimeComputable.transport_encoding
      id function (by intro input; rfl) houtput raw.polytime }

/-- One standard-TM2 program covers both zero and positive variable
counts for a fixed weighted language and fixed copy resources. -/
noncomputable def fixedLanguagePhysicalOfficialQueryProgram :
    Program (FixedLanguagePhysicalPlanarSource P language)
      (PlaneInput P)
      (fixedLanguagePhysicalPlanarSourceBitEncoding P language)
      (planeInputBitEncoding P) :=
  (twoWaySumProgram
    (fixedLanguagePhysicalPositiveOfficialQueryProgram P language
      resource signatureEncoding)
    (fixedLanguagePhysicalZeroOfficialQueryProgram P language
      resource)).comp
    (fixedLanguagePhysicalSplitProgram P language)

/-- The one-program physical compiler preserves the weighted Boolean
CSP value for both positive and zero variable counts. -/
theorem fixedLanguagePhysicalOfficialQueryProgram_value
    (input : FixedLanguagePhysicalPlanarSource P language) :
    planarHolantTarget P
      ((fixedLanguagePhysicalOfficialQueryProgram P language resource
        signatureEncoding).run input) =
      (input.val.1.denoteWeighted language
        (input.wellFormed P language)).partitionFunction := by
  let hwell := input.wellFormed P language
  let rest := Classical.choose_spec input.property
  let haccepted := Classical.choose rest
  let hplane := Classical.choose_spec rest
  change planarHolantTarget P
    ((twoWaySumProgram
      (fixedLanguagePhysicalPositiveOfficialQueryProgram P language
        resource signatureEncoding)
      (fixedLanguagePhysicalZeroOfficialQueryProgram P language
        resource)).run (input.split P language)) = _
  by_cases hpositive : 0 < input.val.1.variableCount
  · let positive : FixedLanguagePhysicalPositiveSource P language :=
      ⟨input.val, ⟨hwell, haccepted, hplane, hpositive⟩⟩
    have hsplit : input.split P language = .inl positive := by
      simp [FixedLanguagePhysicalPlanarSource.split, hpositive, positive]
    rw [hsplit, twoWaySumProgram_run_inl]
    exact fixedLanguagePhysicalPositiveOfficialQueryProgram_value
      P language resource signatureEncoding positive
  · have hzero : input.val.1.variableCount = 0 :=
      Nat.eq_zero_of_not_pos hpositive
    let zero : FixedLanguagePhysicalZeroSource P language :=
      ⟨input.val, ⟨hwell, haccepted, hplane, hzero⟩⟩
    have hsplit : input.split P language = .inr zero := by
      simp [FixedLanguagePhysicalPlanarSource.split, hpositive, zero]
    rw [hsplit, twoWaySumProgram_run_inr]
    exact fixedLanguagePhysicalZeroOfficialQueryProgram_value
      P language resource zero

end SymPlGH.Bridge
