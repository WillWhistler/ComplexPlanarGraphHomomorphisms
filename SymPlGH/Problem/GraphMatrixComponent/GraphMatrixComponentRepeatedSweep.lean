module

public import SymPlGH.Problem.GraphMatrixComponent.GraphMatrixComponentRelaxationSweep
public import SymPlGH.Complexity.Structured.UnaryMultiplication
public import SymPlGH.Complexity.Structured.FramedListRepeat

/-!
# Source-paid repeated component-label sweeps

The public graph code has a unary vertex count. Multiplying that
physical count by itself and repeating the physically framed edge
list produces exactly `n²` sweeps. The standard TM2 fold then runs
the checked edge relaxer. This file certifies the costed program and
its exact finite run; convergence to canonical roots is separate.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP

abbrev GraphMatrixComponentRepeatedSweep.labelRowEncoding := listBitEncoding natBitEncoding
open GraphMatrixComponentRepeatedSweep

/-- Total repeated-sweep value on a raw graph code. -/
def rawRepeatedComponentLabels (code : RawInstance) : List ℕ :=
  ((List.replicate (code.variableCount * code.variableCount)
      code.constraints).flatten).foldl
    (fun labels edge => relaxComponentLabels labels edge)
    (List.range code.variableCount)

/-- Standard TM2 implementation. The unary dimension pays for the
`n²` repetitions and the framed edge list pays for every edge copy. -/
noncomputable def rawRepeatedComponentLabelsProgram :
    Program RawInstance (List ℕ)
      RawInstance.complexityBitEncoding labelRowEncoding := by
  let U := unaryNatBitEncoding
  let C := RawConstraint.bitEncoding
  let L := listBitEncoding C
  let F := prodBitEncoding U L
  let count : Program (ℕ × List RawConstraint) ℕ F U :=
    projectFirst U L
  let constraints : Program (ℕ × List RawConstraint)
      (List RawConstraint) F L := projectSecond U L
  let square := mulUnary.comp (count.fanout count)
  let repeated := (repeatFramedListByUnary C).comp
    (constraints.fanout square)
  let initial := unaryRange.comp count
  let fields := componentLabelSweepProgram.comp
    (initial.fanout repeated)
  have hpoly : PolytimeComputable
      RawInstance.complexityBitEncoding labelRowEncoding
      rawRepeatedComponentLabels := by
    apply PolytimeComputable.transport_encoding
      (inputMap := RawInstance.serialise)
      (function := rawRepeatedComponentLabels)
      (raw := fields.polytime)
    · intro _; rfl
    · intro code
      change labelRowEncoding.encode
          (fields.run code.serialise) =
        labelRowEncoding.encode (rawRepeatedComponentLabels code)
      simp [fields, initial, repeated, square, count, constraints,
        rawRepeatedComponentLabels, RawInstance.serialise]
  exact Program.ofPolytime RawInstance.complexityBitEncoding
    labelRowEncoding rawRepeatedComponentLabels hpoly

/-- `rawRepeatedComponentLabelsProgram` computes `rawRepeatedComponentLabels`. -/
@[simp] theorem rawRepeatedComponentLabelsProgram_run
    (code : RawInstance) :
    rawRepeatedComponentLabelsProgram.run code =
      rawRepeatedComponentLabels code := rfl

/-- The checked graph code uses the same raw standard machine because
validation is erased by its public encoding. -/
noncomputable def repeatedComponentLabelsProgram :
    Program Code (List ℕ) bitEncoding labelRowEncoding := by
  have hpoly : PolytimeComputable bitEncoding
      labelRowEncoding
      (fun code : Code => rawRepeatedComponentLabels code.val) := by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun code : Code => code.val)
      (function := fun code : Code => rawRepeatedComponentLabels code.val)
      (raw := rawRepeatedComponentLabelsProgram.polytime)
    · intro _; rfl
    · intro _; rfl
  exact Program.ofPolytime bitEncoding labelRowEncoding
    (fun code : Code => rawRepeatedComponentLabels code.val) hpoly

/-- The repeated sweep program computes the repeated component labels of a graph code. -/
@[simp] theorem repeatedComponentLabelsProgram_run (code : Code) :
    repeatedComponentLabelsProgram.run code =
      rawRepeatedComponentLabels code.val := rfl

end SymPlGH.Problem.GraphMatrix
