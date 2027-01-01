module

public import SymPlGH.Problem.GraphMatrixTwo.GraphMatrixTwoEquivThickenedRawRelation
public import SymPlGH.Problem.GraphMatrixComponent.GraphMatrixComponentRawConvergence
public import SymPlGH.Complexity.Structured.OfPolytime

/-!
# Standard-TM2 printer for the positive-exponent copied equality pair

Both equality words are printed from their physically computed
component-root rows. The checked input guarantees equal source
variable counts, and each output count is that count times `t+1`.
The two subtype proofs are absent from the source and target bytes.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- Print both copied equality words from a pair of public graph
codes. The count-equality witness is added only after restricting the
input to `TwoEquivCode`. -/
noncomputable def rawThickenedPairCodeProgram (t : ℕ) :
    Program (Code × Code) (Code × Code)
      (prodBitEncoding bitEncoding bitEncoding)
      (prodBitEncoding bitEncoding bitEncoding) := by
  let first := projectFirst bitEncoding bitEncoding
  let second := projectSecond bitEncoding bitEncoding
  let writer := checkedThickenedClassCodeProgram t
  exact (writer.comp (repeatedComponentLabelsProgram.comp first)).fanout
    (writer.comp (repeatedComponentLabelsProgram.comp second))

/-- The raw thickened pair program builds the checked thickened class codes of the repeated
    component labels of both graphs. -/
@[simp] theorem rawThickenedPairCodeProgram_run
    (t : ℕ) (first second : Code) :
    (rawThickenedPairCodeProgram t).run (first, second) =
      (checkedThickenedClassCode t
          (repeatedComponentLabelsProgram.run first),
       checkedThickenedClassCode t
          (repeatedComponentLabelsProgram.run second)) := rfl

/-- The checked source pair's equal declared counts give equal
copied counts, including the empty source. -/
theorem rawThickenedPairCodeProgram_counts
    (t : ℕ) (input : TwoEquivCode) :
    ((rawThickenedPairCodeProgram t).run input.val).1.val.variableCount =
      ((rawThickenedPairCodeProgram t).run input.val).2.val.variableCount := by
  rcases input with ⟨⟨first, second⟩, hcount⟩
  rw [rawThickenedPairCodeProgram_run]
  change ((repeatedRootLabelsProgram t).run
      (repeatedComponentLabelsProgram.run first)).length =
    ((repeatedRootLabelsProgram t).run
      (repeatedComponentLabelsProgram.run second)).length
  rw [repeatedRootLabelsProgram_length,
    repeatedRootLabelsProgram_length,
    repeatedComponentLabelsProgram_eq_componentRoots,
    repeatedComponentLabelsProgram_eq_componentRoots,
    List.length_ofFn, List.length_ofFn, hcount]

/-- Checked copied equality pair, whose input and output proof
objects have no serialised payload. -/
noncomputable def checkedThickenedPairCode
    (t : ℕ) (input : TwoEquivCode) : TwoEquivCode :=
  ⟨(rawThickenedPairCodeProgram t).run input.val,
    rawThickenedPairCodeProgram_counts t input⟩

/-- The positive-exponent copied-pair transformation is a
polynomial-time standard-TM2 program. All loops have physically
framed source or intermediate rows. -/
noncomputable def checkedThickenedPairCodeProgram
    (t : ℕ) :
    Program TwoEquivCode TwoEquivCode
      twoEquivCodeBitEncoding twoEquivCodeBitEncoding := by
  have hpoly : PolytimeComputable
      twoEquivCodeBitEncoding twoEquivCodeBitEncoding
      (checkedThickenedPairCode t) := by
    apply PolytimeComputable.transport_encoding
      (inputMap := Subtype.val)
      (function := checkedThickenedPairCode t)
      (raw := (rawThickenedPairCodeProgram t).polytime)
    · intro _; rfl
    · intro _; rfl
  exact Program.ofPolytime twoEquivCodeBitEncoding
    twoEquivCodeBitEncoding
    (checkedThickenedPairCode t) hpoly

/-- `checkedThickenedPairCodeProgram` computes `checkedThickenedPairCode`. -/
@[simp] theorem checkedThickenedPairCodeProgram_run
    (t : ℕ) (input : TwoEquivCode) :
    (checkedThickenedPairCodeProgram t).run input =
      checkedThickenedPairCode t input := rfl

end SymPlGH.Problem.GraphMatrix
