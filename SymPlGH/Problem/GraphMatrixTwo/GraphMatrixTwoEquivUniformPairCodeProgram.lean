module

public import SymPlGH.Problem.GraphMatrixTwo.GraphMatrixTwoEquivUniformClassCodeProgram
public import SymPlGH.Problem.GraphMatrixTwo.GraphMatrixTwoEquivThickenedPairCodeProgram
/-!
# Uniform positive-exponent copied equality pair

The exponent is one unary field of the source word. The complete
paired `TwoEquivCode` compiler is a single standard-TM2 polynomial
program, and its exact output coincides with the fixed-exponent
compiler for every input exponent. This is the uniform query kernel
of the variable-length interpolation schedule.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev GraphMatrixTwoEquivUniformPairCodeProgram.U := unaryNatBitEncoding
open GraphMatrixTwoEquivUniformPairCodeProgram
abbrev GraphMatrixTwoEquivUniformPairCodeProgram.Pair := prodBitEncoding bitEncoding bitEncoding

/-- Print both copied equality graph words from the source pair and
one input-paid unary exponent. -/
noncomputable def rawUniformThickenedPairCodeProgram :
    Program ((Code × Code) × ℕ) (Code × Code)
      (prodBitEncoding Pair U) Pair := by
  let pair := projectFirst Pair U
  let exponent := projectSecond Pair U
  let first := (projectFirst bitEncoding bitEncoding).comp pair
  let second := (projectSecond bitEncoding bitEncoding).comp pair
  let writer := checkedUniformThickenedClassCodeProgram
  let firstRoots := repeatedComponentLabelsProgram.comp first
  let secondRoots := repeatedComponentLabelsProgram.comp second
  exact (writer.comp (firstRoots.fanout exponent)).fanout
    (writer.comp (secondRoots.fanout exponent))

/-- The program builds the checked thickened class code of the repeated roots. -/
@[simp] theorem rawUniformThickenedPairCodeProgram_run
    (first second : Code) (t : ℕ) :
    rawUniformThickenedPairCodeProgram.run
        ((first, second), t) =
      (checkedThickenedClassCode t
          (repeatedComponentLabelsProgram.run first),
       checkedThickenedClassCode t
          (repeatedComponentLabelsProgram.run second)) := by
  simp [rawUniformThickenedPairCodeProgram]

/-- Exact agreement with the fixed-parameter pair writer. -/
theorem rawUniformThickenedPairCodeProgram_eq_fixed
    (input : Code × Code) (t : ℕ) :
    rawUniformThickenedPairCodeProgram.run
        (input, t) =
      (rawThickenedPairCodeProgram t).run input := by
  rcases input with ⟨first, second⟩
  rw [rawUniformThickenedPairCodeProgram_run,
    rawThickenedPairCodeProgram_run]

/-- The source pair's common count gives the copied pair a common
count for every unary input exponent. -/
theorem rawUniformThickenedPairCodeProgram_counts
    (input : TwoEquivCode) (t : ℕ) :
    (rawUniformThickenedPairCodeProgram.run
      (input.val, t)).1.val.variableCount =
    (rawUniformThickenedPairCodeProgram.run
      (input.val, t)).2.val.variableCount := by
  rw [rawUniformThickenedPairCodeProgram_eq_fixed]
  exact rawThickenedPairCodeProgram_counts t input

/-- The target's count witness is erased by its public encoding. -/
noncomputable def checkedUniformThickenedPairCode
    (input : TwoEquivCode) (t : ℕ) : TwoEquivCode :=
  ⟨rawUniformThickenedPairCodeProgram.run (input.val, t),
    rawUniformThickenedPairCodeProgram_counts input t⟩

/-- The checked uniform thickened pair code is the fixed code. -/
theorem checkedUniformThickenedPairCode_eq_fixed
    (input : TwoEquivCode) (t : ℕ) :
    checkedUniformThickenedPairCode input t =
      checkedThickenedPairCode t input := by
  apply Subtype.ext
  exact rawUniformThickenedPairCodeProgram_eq_fixed input.val t

/-- One standard-TM2 program covers all unary positive exponents,
with a polynomial bound jointly in the paired input and exponent. -/
noncomputable def checkedUniformThickenedPairCodeProgram :
    Program (TwoEquivCode × ℕ) TwoEquivCode
      (prodBitEncoding twoEquivCodeBitEncoding U)
      twoEquivCodeBitEncoding := by
  have hpoly : PolytimeComputable
      (prodBitEncoding twoEquivCodeBitEncoding U)
      twoEquivCodeBitEncoding
      (fun input : TwoEquivCode × ℕ =>
        checkedUniformThickenedPairCode input.1 input.2) := by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun input : TwoEquivCode × ℕ =>
        (input.1.val, input.2))
      (function := fun input : TwoEquivCode × ℕ =>
        checkedUniformThickenedPairCode input.1 input.2)
      (raw := rawUniformThickenedPairCodeProgram.polytime)
    · rintro ⟨input, t⟩
      rfl
    · rintro ⟨input, t⟩
      rfl
  exact Program.ofPolytime
    (prodBitEncoding twoEquivCodeBitEncoding U)
    twoEquivCodeBitEncoding
    (fun input =>
      checkedUniformThickenedPairCode input.1 input.2)
    hpoly

/-- `checkedUniformThickenedPairCodeProgram` computes `checkedThickenedPairCode`. -/
@[simp] theorem checkedUniformThickenedPairCodeProgram_run
    (input : TwoEquivCode) (t : ℕ) :
    checkedUniformThickenedPairCodeProgram.run (input, t) =
      checkedThickenedPairCode t input := by
  exact checkedUniformThickenedPairCode_eq_fixed input t

end SymPlGH.Problem.GraphMatrix
