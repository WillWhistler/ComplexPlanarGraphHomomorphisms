module

public import SymPlGH.Problem.Nonplanar.NonplanarCSPSelectiveRaw
public import SymPlGH.Problem.Nonplanar.NonplanarCSPPowerMachine
public import SymPlGH.Problem.CSPMalTsevPaletteAdapterProgram
public import SymPlGH.Complexity.Structured.FramedListAppend

/-!
# Source-paid selective CSP query printer

The source code carries a framed constraint list. A fixed-label test
filters it, a unary exponent pays for repeated copies, and the printer
appends those copies to the original list while preserving the variable
count. The resulting public raw code has the exact selective-power
semantics proved in the preceding module.
-/

@[expose] public section

namespace SymPlGH.Problem.CSP

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- The structured source-paid writer on the two stored fields of a
raw CSP code. -/
noncomputable def repeatSelectedPowerFieldsProgram
    (chosen : ℕ) :
    Program ((ℕ × List RawConstraint) × ℕ)
      (ℕ × List RawConstraint)
      (prodBitEncoding rawPowerFieldsEncoding unaryNatBitEncoding)
      rawPowerFieldsEncoding := by
  let listEncoding := listBitEncoding RawConstraint.bitEncoding
  let sourceEncoding := prodBitEncoding rawPowerFieldsEncoding
    unaryNatBitEncoding
  let fields : Program ((ℕ × List RawConstraint) × ℕ)
      (ℕ × List RawConstraint) sourceEncoding rawPowerFieldsEncoding :=
    projectFirst rawPowerFieldsEncoding unaryNatBitEncoding
  let count : Program ((ℕ × List RawConstraint) × ℕ) ℕ
      sourceEncoding unaryNatBitEncoding :=
    (projectFirst unaryNatBitEncoding listEncoding).comp fields
  let original : Program ((ℕ × List RawConstraint) × ℕ)
      (List RawConstraint) sourceEncoding listEncoding :=
    (projectSecond unaryNatBitEncoding listEncoding).comp fields
  let listAndExponent : Program ((ℕ × List RawConstraint) × ℕ)
      (List RawConstraint × ℕ) sourceEncoding
      (prodBitEncoding listEncoding unaryNatBitEncoding) :=
    (projectSecond unaryNatBitEncoding listEncoding).mapFirst
      unaryNatBitEncoding
  let selectedAndExponent :=
    (rawConstraintLabelBlockProgram chosen).mapFirst
      unaryNatBitEncoding |>.comp listAndExponent
  let repeated :=
    (repeatFramedListByUnary RawConstraint.bitEncoding).comp
      selectedAndExponent
  let appended := (appendFramedList RawConstraint.bitEncoding).comp
    (original.fanout repeated)
  exact (count.fanout appended).transport
    (fun input =>
      (input.1.1, input.1.2 ++
        (List.replicate input.2
          (input.1.2.filter
            (fun item => item.label = chosen))).flatten))
    (by
      rintro ⟨⟨variableCount, constraints⟩, k⟩
      simp [count, appended, repeated, selectedAndExponent,
        listAndExponent, original, fields,
        rawConstraintLabelBlockProgram_run])

/-- The selective repetition program appends `k` copies of the constraints carrying the chosen
    label. -/
@[simp] theorem repeatSelectedPowerFieldsProgram_run
    (chosen : ℕ) (fields : ℕ × List RawConstraint) (k : ℕ) :
    (repeatSelectedPowerFieldsProgram chosen).run (fields, k) =
      (fields.1, fields.2 ++
        (List.replicate k
          (fields.2.filter
            (fun item => item.label = chosen))).flatten) :=
  rfl

/-- Reinterpret the physical field writer as a public raw-CSP code
writer with a unary repetition count. -/
noncomputable def RawInstance.repeatSelectedConstraintsProgram
    (chosen : ℕ) :
    Program (RawInstance × ℕ) RawInstance
      (prodBitEncoding RawInstance.complexityBitEncoding
        unaryNatBitEncoding)
      RawInstance.complexityBitEncoding where
  run input := input.1.repeatSelectedConstraints chosen input.2
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := fun input : RawInstance × ℕ =>
        (input.1.serialise, input.2))
      (function := fun input =>
        input.1.repeatSelectedConstraints chosen input.2)
      (raw := (repeatSelectedPowerFieldsProgram chosen).outputSize)
    · intro input
      rfl
    · intro input
      rfl
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun input : RawInstance × ℕ =>
        (input.1.serialise, input.2))
      (function := fun input =>
        input.1.repeatSelectedConstraints chosen input.2)
      (raw := (repeatSelectedPowerFieldsProgram chosen).polytime)
    · intro input
      rfl
    · intro input
      rfl

/-- Running `RawInstance.repeatSelectedConstraintsProgram` on `(code, k)` returns
    `code.repeatSelectedConstraints chosen k`. -/
@[simp] theorem RawInstance.repeatSelectedConstraintsProgram_run
    (chosen : ℕ) (code : RawInstance) (k : ℕ) :
    (RawInstance.repeatSelectedConstraintsProgram chosen).run
        (code, k) =
      code.repeatSelectedConstraints chosen k :=
  rfl

/-- Convert a bounded binary index to unary and print the selected
query. The unary bound pays for the number of copies. -/
noncomputable def RawInstance.repeatSelectedConstraintsBoundedProgram
    (chosen : ℕ) :
    Program (RawInstance × (ℕ × ℕ)) RawInstance
      (prodBitEncoding RawInstance.complexityBitEncoding
        (prodBitEncoding natBitEncoding unaryNatBitEncoding))
      RawInstance.complexityBitEncoding := by
  let inputEncoding := prodBitEncoding RawInstance.complexityBitEncoding
    (prodBitEncoding natBitEncoding unaryNatBitEncoding)
  let code : Program (RawInstance × (ℕ × ℕ)) RawInstance
      inputEncoding RawInstance.complexityBitEncoding :=
    projectFirst RawInstance.complexityBitEncoding
      (prodBitEncoding natBitEncoding unaryNatBitEncoding)
  let exponent : Program (RawInstance × (ℕ × ℕ)) ℕ
      inputEncoding unaryNatBitEncoding :=
    boundedBinaryToUnary.comp
      (projectSecond RawInstance.complexityBitEncoding
        (prodBitEncoding natBitEncoding unaryNatBitEncoding))
  exact (RawInstance.repeatSelectedConstraintsProgram chosen).comp
    (code.fanout exponent)

/-- Running `RawInstance.repeatSelectedConstraintsBoundedProgram` on `(code, (k, bound))` returns
    `code.repeatSelectedConstraints chosen (min k bound)`. -/
@[simp] theorem RawInstance.repeatSelectedConstraintsBoundedProgram_run
    (chosen : ℕ) (code : RawInstance) (k bound : ℕ) :
    (RawInstance.repeatSelectedConstraintsBoundedProgram chosen).run
        (code, (k, bound)) =
      code.repeatSelectedConstraints chosen (min k bound) :=
  rfl

/-- Print the first `n` positive selective-power queries. The unary
count pays for every query index and copy of a selected record. -/
noncomputable def RawInstance.selectedPowerQueryRangeProgram
    (chosen : ℕ) :
    Program (RawInstance × ℕ) (List RawInstance)
      (prodBitEncoding RawInstance.complexityBitEncoding
        unaryNatBitEncoding)
      (listBitEncoding RawInstance.complexityBitEncoding) := by
  let C := RawInstance.complexityBitEncoding
  let U := unaryNatBitEncoding
  let R := prodBitEncoding C U
  let count : Program (RawInstance × ℕ) ℕ R U :=
    projectSecond C U
  let code : Program (RawInstance × ℕ) RawInstance R C :=
    projectFirst C U
  let input : Program (RawInstance × ℕ)
      ((RawInstance × ℕ) × List ℕ) R
      (prodBitEncoding R (listBitEncoding natBitEncoding)) :=
    (code.fanout count).fanout (unaryRange.comp count)
  let retainedEncoding := prodBitEncoding C U
  let entryInput := prodBitEncoding retainedEncoding natBitEncoding
  let retained : Program ((RawInstance × ℕ) × ℕ)
      (RawInstance × ℕ) entryInput retainedEncoding :=
    projectFirst retainedEncoding natBitEncoding
  let clientCode : Program ((RawInstance × ℕ) × ℕ)
      RawInstance entryInput C :=
    (projectFirst C U).comp retained
  let clientCount : Program ((RawInstance × ℕ) × ℕ)
      ℕ entryInput natBitEncoding :=
    projectSecond retainedEncoding natBitEncoding
  let clientBound : Program ((RawInstance × ℕ) × ℕ)
      ℕ entryInput U :=
    (projectSecond C U).comp retained
  let client :=
    (RawInstance.repeatSelectedConstraintsBoundedProgram chosen).comp
      (clientCode.fanout (clientCount.fanout clientBound))
  exact (retainedWordRow client).comp input

/-- Running `RawInstance.selectedPowerQueryRangeProgram` on `(code, n)` returns `(List.range n).map
    (code.repeatSelectedConstraints chosen ·)`. -/
@[simp] theorem RawInstance.selectedPowerQueryRangeProgram_run
    (chosen : ℕ) (code : RawInstance) (n : ℕ) :
    (RawInstance.selectedPowerQueryRangeProgram chosen).run
        (code, n) =
      (List.range n).map
        (code.repeatSelectedConstraints chosen ·) := by
  simp [RawInstance.selectedPowerQueryRangeProgram]
  intro k hk
  simp [Nat.le_of_lt hk]

/-- A physical candidate frame list supplies the unary query count.
Each frame produces one selected-power query. -/
noncomputable def RawInstance.selectedPowerQueryRangeFromFramesProgram
    {α : Type} (encoding : BitEncoding α) (chosen : ℕ) :
    Program (RawInstance × List α) (List RawInstance)
      (prodBitEncoding RawInstance.complexityBitEncoding
        (listBitEncoding encoding))
      (listBitEncoding RawInstance.complexityBitEncoding) := by
  let C := RawInstance.complexityBitEncoding
  let A := listBitEncoding encoding
  let inputEncoding := prodBitEncoding C A
  let code : Program (RawInstance × List α) RawInstance
      inputEncoding C := projectFirst C A
  let count : Program (RawInstance × List α) ℕ
      inputEncoding unaryNatBitEncoding :=
    (framedListLengthUnary encoding).comp (projectSecond C A)
  exact (RawInstance.selectedPowerQueryRangeProgram chosen).comp
    (code.fanout count)

/-- Running `RawInstance.selectedPowerQueryRangeFromFramesProgram` on `(code, frames)` returns
    `(List.range frames.length).map (code.repeatSelectedConstraints chosen ·)`. -/
@[simp] theorem RawInstance.selectedPowerQueryRangeFromFramesProgram_run
    {α : Type} (encoding : BitEncoding α) (chosen : ℕ)
    (code : RawInstance) (frames : List α) :
    (RawInstance.selectedPowerQueryRangeFromFramesProgram
      encoding chosen).run (code, frames) =
      (List.range frames.length).map
        (code.repeatSelectedConstraints chosen ·) := by
  simp [RawInstance.selectedPowerQueryRangeFromFramesProgram]

end SymPlGH.Problem.CSP
