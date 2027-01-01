module

public import SymPlGH.Problem.GraphMatrixTwo.GraphMatrixTwoEquivThickenedPairProgram
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.OfPolytime

/-!
# Costed checked graph word for one copied equality relation

The repeated physical root row pays for the copied variable count.
Every retained same-root ordered pair has in-range indices from the
framed enumerator, so the raw printer's output is always a checked
binary graph word. The machine uses only standard TM2 list and
numeric programs; its certification erases only the validity proof.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP

abbrev N_graphMatrixTwoEquivThickenedRawCodeProgram := natBitEncoding
abbrev L_graphMatrixTwoEquivThickenedRawCodeProgram := listBitEncoding N_graphMatrixTwoEquivThickenedRawCodeProgram
abbrev GraphMatrixTwoEquivThickenedRawCodeProgram.C := RawConstraint.bitEncoding
open GraphMatrixTwoEquivThickenedRawCodeProgram
abbrev GraphMatrixTwoEquivThickenedRawCodeProgram.E := listBitEncoding C

/-- The fully serialized raw graph word from one source root row. -/
noncomputable def rawThickenedClassCode (t : ℕ)
    (roots : List ℕ) : RawInstance :=
  { variableCount :=
      ((repeatedRootLabelsProgram t).run roots).length
    constraints := (rawSameRootEdgesProgram t).run roots }

/-- A source-paid raw graph writer with exact serializer alignment. -/
noncomputable def rawThickenedClassCodeProgram (t : ℕ) :
    Program (List ℕ) RawInstance L_graphMatrixTwoEquivThickenedRawCodeProgram
      RawInstance.complexityBitEncoding := by
  let copied := repeatedRootLabelsProgram t
  let count := (framedListLengthUnary N_graphMatrixTwoEquivThickenedRawCodeProgram).comp copied
  let edges := rawSameRootEdgesProgram t
  let fields := count.fanout edges
  refine {
    run := rawThickenedClassCode t
    outputSize := ?_
    polytime := ?_
  }
  · apply PolynomialOutputSize.transport_encoding
      (inputMap := id)
      (function := rawThickenedClassCode t)
      (raw := fields.outputSize)
    · intro _; rfl
    · intro roots
      change (prodBitEncoding unaryNatBitEncoding E).encode
          (fields.run roots) =
        RawInstance.complexityBitEncoding.encode
          (rawThickenedClassCode t roots)
      simp [fields, copied, count, edges,
        rawThickenedClassCode]
      rfl
  · apply PolytimeComputable.transport_encoding
      (inputMap := id)
      (function := rawThickenedClassCode t)
      (raw := fields.polytime)
    · intro _; rfl
    · intro roots
      change (prodBitEncoding unaryNatBitEncoding E).encode
          (fields.run roots) =
        RawInstance.complexityBitEncoding.encode
          (rawThickenedClassCode t roots)
      simp [fields, copied, count, edges,
        rawThickenedClassCode]
      rfl

/-- `rawThickenedClassCodeProgram` computes `rawThickenedClassCode`. -/
@[simp] theorem rawThickenedClassCodeProgram_run
    (t : ℕ) (roots : List ℕ) :
    (rawThickenedClassCodeProgram t).run roots =
      rawThickenedClassCode t roots := rfl

/-- Every indexed row entry is in range of its physically printed
copied-variable list. -/
theorem indexedRepeatedRoot_position_lt
    (t : ℕ) (roots : List ℕ) (entry : ℕ × ℕ)
    (hentry : entry ∈
      (indexedRepeatedRootsProgram t).run roots) :
    entry.1 < ((repeatedRootLabelsProgram t).run roots).length := by
  rw [indexedRepeatedRootsProgram_run] at hentry
  obtain ⟨index, hindex, heq⟩ := List.mem_mapIdx.mp hentry
  have hfirst : index = entry.1 := by
    simpa using congrArg Prod.fst heq
  exact hfirst ▸ hindex

/-- Both endpoints of every retained same-root candidate came from
the physically enumerated copied-variable row. -/
theorem sameRootIndexedPair_positions_lt
    (t : ℕ) (roots : List ℕ)
    (pair : (ℕ × ℕ) × (ℕ × ℕ))
    (hpair : pair ∈ (sameRootIndexedPairsProgram t).run roots) :
    pair.1.1 < ((repeatedRootLabelsProgram t).run roots).length ∧
      pair.2.1 < ((repeatedRootLabelsProgram t).run roots).length := by
  rw [sameRootIndexedPairsProgram_run] at hpair
  obtain ⟨hraw, _⟩ := List.mem_filter.mp hpair
  obtain ⟨left, hleft, hright⟩ := List.mem_flatMap.mp hraw
  obtain ⟨right, hrightMem, hpairEq⟩ := List.mem_map.mp hright
  subst pair
  exact ⟨indexedRepeatedRoot_position_lt t roots left hleft,
    indexedRepeatedRoot_position_lt t roots right hrightMem⟩

/-- The raw writer's two endpoints always fit its declared copied
variable count, even for an arbitrary numeric source row. -/
theorem rawThickenedClassCode_wellFormed
    (t : ℕ) (roots : List ℕ) :
    (rawThickenedClassCode t roots).WellFormed binaryFamily := by
  constructor
  intro item hitem
  change item ∈ (rawSameRootEdgesProgram t).run roots at hitem
  rw [rawSameRootEdgesProgram_run] at hitem
  obtain ⟨pair, hpair, rfl⟩ := List.mem_map.mp hitem
  obtain ⟨hfirst, hsecond⟩ :=
    sameRootIndexedPair_positions_lt t roots pair hpair
  refine ⟨by simp [binaryFamily], by simp [binaryFamily], ?_⟩
  intro value hvalue
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hvalue
  rcases hvalue with hvalue | hvalue
  · subst value
    exact hfirst
  · subst value
    exact hsecond

/-- Validated public graph word; its proof has no encoded payload. -/
noncomputable def checkedThickenedClassCode
    (t : ℕ) (roots : List ℕ) : Code :=
  ⟨rawThickenedClassCode t roots,
    rawThickenedClassCode_wellFormed t roots⟩

/-- Standard-TM2 checked-code printer from one physical root row. -/
noncomputable def checkedThickenedClassCodeProgram
    (t : ℕ) : Program (List ℕ) Code L_graphMatrixTwoEquivThickenedRawCodeProgram bitEncoding := by
  let raw := rawThickenedClassCodeProgram t
  have hpoly : PolytimeComputable L_graphMatrixTwoEquivThickenedRawCodeProgram bitEncoding
      (checkedThickenedClassCode t) := by
    apply PolytimeComputable.transport_encoding
      (inputMap := id)
      (function := checkedThickenedClassCode t)
      (raw := raw.polytime)
    · intro _; rfl
    · intro roots
      change RawInstance.complexityBitEncoding.encode
          (rawThickenedClassCode t roots) =
        bitEncoding.encode (checkedThickenedClassCode t roots)
      rfl
  exact Program.ofPolytime L_graphMatrixTwoEquivThickenedRawCodeProgram bitEncoding
    (checkedThickenedClassCode t) hpoly

/-- `checkedThickenedClassCodeProgram` computes `checkedThickenedClassCode`. -/
@[simp] theorem checkedThickenedClassCodeProgram_run
    (t : ℕ) (roots : List ℕ) :
    (checkedThickenedClassCodeProgram t).run roots =
      checkedThickenedClassCode t roots := rfl

end SymPlGH.Problem.GraphMatrix
