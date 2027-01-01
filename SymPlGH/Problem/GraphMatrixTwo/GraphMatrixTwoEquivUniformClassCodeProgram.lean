module

public import SymPlGH.Problem.GraphMatrixTwo.GraphMatrixTwoEquivUniformRootRow
public import SymPlGH.Problem.GraphMatrixTwo.GraphMatrixTwoEquivThickenedRawCodeProgram

/-!
# A joint-cost copied equality word with unary exponent input

The exponent is supplied in unary rather than fixed when the TM2
program is constructed. The exact output agrees with the
fixed-exponent checked graph word, so its validity and component
relation theorems apply without a second semantic proof.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP

abbrev N_graphMatrixTwoEquivUniformClassCodeProgram := natBitEncoding
abbrev GraphMatrixTwoEquivUniformClassCodeProgram.U := unaryNatBitEncoding
open GraphMatrixTwoEquivUniformClassCodeProgram
abbrev L_graphMatrixTwoEquivUniformClassCodeProgram := listBitEncoding N_graphMatrixTwoEquivUniformClassCodeProgram
abbrev GraphMatrixTwoEquivUniformClassCodeProgram.In := prodBitEncoding L_graphMatrixTwoEquivUniformClassCodeProgram U
abbrev GraphMatrixTwoEquivUniformClassCodeProgram.Pair := prodBitEncoding N_graphMatrixTwoEquivUniformClassCodeProgram N_graphMatrixTwoEquivUniformClassCodeProgram
abbrev GraphMatrixTwoEquivUniformClassCodeProgram.Double := prodBitEncoding Pair Pair
abbrev GraphMatrixTwoEquivUniformClassCodeProgram.E := listBitEncoding RawConstraint.bitEncoding

/-- Number every copied root-row entry from its physical frame. -/
noncomputable def uniformIndexedRepeatedRootsProgram :
    Program (List ℕ × ℕ) (List (ℕ × ℕ)) In
      (listBitEncoding Pair) :=
  (enumerateFramedList N_graphMatrixTwoEquivUniformClassCodeProgram).comp positiveExponentRootLabelsProgram

/-- The uniform program agrees with the fixed program at `t`. -/
theorem uniformIndexedRepeatedRootsProgram_eq_fixed
    (roots : List ℕ) (t : ℕ) :
    uniformIndexedRepeatedRootsProgram.run (roots, t) =
      (indexedRepeatedRootsProgram t).run roots := by
  simp [uniformIndexedRepeatedRootsProgram,
    positiveExponentRootLabelsProgram_run,
    indexedRepeatedRootsProgram]

/-- The framed Cartesian square and root-equality filter are shared
with the fixed-exponent writer. -/
noncomputable def uniformSameRootIndexedPairsProgram :
    Program (List ℕ × ℕ)
      (List ((ℕ × ℕ) × (ℕ × ℕ))) In
      (listBitEncoding Double) := by
  let rows := uniformIndexedRepeatedRootsProgram
  let candidates := (cartesianFramedList Pair Pair).comp
    (rows.fanout rows)
  exact (filterFramedList sameRootIndexedPairProgram).comp
    candidates

/-- The uniform program agrees with the fixed program at `t`. -/
theorem uniformSameRootIndexedPairsProgram_eq_fixed
    (roots : List ℕ) (t : ℕ) :
    uniformSameRootIndexedPairsProgram.run (roots, t) =
      (sameRootIndexedPairsProgram t).run roots := by
  simp [uniformSameRootIndexedPairsProgram,
    sameRootIndexedPairsProgram,
    uniformIndexedRepeatedRootsProgram_eq_fixed]

/-- The numeric pair-to-constraint printer is unchanged. -/
noncomputable def uniformRawSameRootEdgesProgram :
    Program (List ℕ × ℕ) (List RawConstraint) In E :=
  (mapFramedList rawEqualityEdgeProgram).comp
    ((mapFramedList indexedPairPositionsProgram).comp
      uniformSameRootIndexedPairsProgram)

/-- The uniform program agrees with the fixed program at `t`. -/
theorem uniformRawSameRootEdgesProgram_eq_fixed
    (roots : List ℕ) (t : ℕ) :
    uniformRawSameRootEdgesProgram.run (roots, t) =
      (rawSameRootEdgesProgram t).run roots := by
  simp [uniformRawSameRootEdgesProgram,
    rawSameRootEdgesProgram,
    uniformSameRootIndexedPairsProgram_eq_fixed]

/-- Complete raw graph word with unary input exponent. -/
noncomputable def uniformRawThickenedClassCode
    (roots : List ℕ) (t : ℕ) : RawInstance :=
  { variableCount :=
      (positiveExponentRootLabelsProgram.run
        (roots, t)).length
    constraints :=
      uniformRawSameRootEdgesProgram.run (roots, t) }

/-- The uniform thickened class code agrees with the fixed one at `t`. -/
theorem uniformRawThickenedClassCode_eq_fixed
    (roots : List ℕ) (t : ℕ) :
    uniformRawThickenedClassCode roots t =
      rawThickenedClassCode t roots := by
  apply RawInstance.ext
  · exact congrArg List.length
      (positiveExponentRootLabelsProgram_run roots t)
  · exact uniformRawSameRootEdgesProgram_eq_fixed roots t

/-- The raw serializer is a single standard-TM2 program with a
joint polynomial bound in root-row and unary exponent input. -/
noncomputable def uniformRawThickenedClassCodeProgram :
    Program (List ℕ × ℕ) RawInstance In
      RawInstance.complexityBitEncoding := by
  let count := (framedListLengthUnary N_graphMatrixTwoEquivUniformClassCodeProgram).comp
    positiveExponentRootLabelsProgram
  let fields := count.fanout uniformRawSameRootEdgesProgram
  refine {
    run := fun input =>
      uniformRawThickenedClassCode input.1 input.2
    outputSize := ?_
    polytime := ?_
  }
  · apply PolynomialOutputSize.transport_encoding
      (inputMap := id)
      (function := fun input : List ℕ × ℕ =>
        uniformRawThickenedClassCode input.1 input.2)
      (raw := fields.outputSize)
    · intro _; rfl
    · rintro ⟨roots, t⟩
      change (prodBitEncoding U E).encode
          (fields.run (roots, t)) =
        RawInstance.complexityBitEncoding.encode
          (uniformRawThickenedClassCode roots t)
      simp [fields, count, uniformRawThickenedClassCode]
      rfl
  · apply PolytimeComputable.transport_encoding
      (inputMap := id)
      (function := fun input : List ℕ × ℕ =>
        uniformRawThickenedClassCode input.1 input.2)
      (raw := fields.polytime)
    · intro _; rfl
    · rintro ⟨roots, t⟩
      change (prodBitEncoding U E).encode
          (fields.run (roots, t)) =
        RawInstance.complexityBitEncoding.encode
          (uniformRawThickenedClassCode roots t)
      simp [fields, count, uniformRawThickenedClassCode]
      rfl

/-- The fixed-exponent validity proof applies to every unary input
exponent because the raw words coincide exactly. -/
theorem uniformRawThickenedClassCode_wellFormed
    (roots : List ℕ) (t : ℕ) :
    (uniformRawThickenedClassCode roots t).WellFormed
      binaryFamily := by
  rw [uniformRawThickenedClassCode_eq_fixed]
  exact rawThickenedClassCode_wellFormed t roots

/-- Validated public graph word; the validity proof has no bytes. -/
noncomputable def checkedUniformThickenedClassCode
    (roots : List ℕ) (t : ℕ) : Code :=
  ⟨uniformRawThickenedClassCode roots t,
    uniformRawThickenedClassCode_wellFormed roots t⟩

/-- The checked uniform thickened class code agrees with the fixed one at `t`. -/
theorem checkedUniformThickenedClassCode_eq_fixed
    (roots : List ℕ) (t : ℕ) :
    checkedUniformThickenedClassCode roots t =
      checkedThickenedClassCode t roots := by
  apply Subtype.ext
  exact uniformRawThickenedClassCode_eq_fixed roots t

/-- One checked public graph-word compiler, polynomial in the
complete root-row and unary exponent input word. -/
noncomputable def checkedUniformThickenedClassCodeProgram :
    Program (List ℕ × ℕ) Code In bitEncoding := by
  have hpoly : PolytimeComputable In bitEncoding
      (fun input : List ℕ × ℕ =>
        checkedUniformThickenedClassCode input.1 input.2) := by
    apply PolytimeComputable.transport_encoding
      (inputMap := id)
      (function := fun input : List ℕ × ℕ =>
        checkedUniformThickenedClassCode input.1 input.2)
      (raw := uniformRawThickenedClassCodeProgram.polytime)
    · intro _; rfl
    · rintro ⟨roots, t⟩
      rfl
  exact Program.ofPolytime In bitEncoding
    (fun input =>
      checkedUniformThickenedClassCode input.1 input.2)
    hpoly

/-- `checkedUniformThickenedClassCodeProgram` computes `checkedThickenedClassCode`. -/
@[simp] theorem checkedUniformThickenedClassCodeProgram_run
    (roots : List ℕ) (t : ℕ) :
    checkedUniformThickenedClassCodeProgram.run
        (roots, t) =
      checkedThickenedClassCode t roots := by
  exact checkedUniformThickenedClassCode_eq_fixed roots t

end SymPlGH.Problem.GraphMatrix
