module

public import SymPlGH.Problem.Matching.MatchingNumericWeightedEdgesProgram
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Standard TM2 skew matrix producer from matching RawCode

The public RawCode word is byte-for-byte the numeric code word after
erasing bounded edge-index proofs. The producer extracts the left
vertex range and labelled weighted right-edge records, then invokes
the certified numeric skew adjacency matrix program.
-/

@[expose] public section

namespace SymPlGH.Problem.Matching

open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev MatchingRawCodeSkewMatrixProgram.B := boolBitEncoding
open MatchingRawCodeSkewMatrixProgram
noncomputable abbrev MatchingRawCodeSkewMatrixProgram.weightsEncoding
    {d : ℕ} (P : Presentation d) :=
  listBitEncoding P.bitEncoding
abbrev MatchingRawCodeSkewMatrixProgram.togglesEncoding := listBitEncoding B
noncomputable abbrev MatchingRawCodeSkewMatrixProgram.sideEncoding
    {d : ℕ} (P : Presentation d) :=
  prodBitEncoding (weightsEncoding P) togglesEncoding
noncomputable abbrev MatchingRawCodeSkewMatrixProgram.numericInputEncoding
    {d : ℕ} (P : Presentation d) :=
  prodBitEncoding numericCodeBitEncoding (sideEncoding P)
noncomputable abbrev MatchingRawCodeSkewMatrixProgram.rawInputEncoding
    {d : ℕ} (P : Presentation d) :=
  prodBitEncoding rawCodeBitEncoding (sideEncoding P)

/-- The numeric code program prints the exact nested skew table from
the row encoding and the user-supplied fixed-field weights and flips. -/
noncomputable def numericMatchingSkewRowsProgram
    {d : ℕ} (P : Presentation d) :
    Program
      (NumericCode × (List P.K × List Bool))
      (List (List P.K))
      (numericInputEncoding P)
      (presentationNumericMatrixEncoding P) := by
  let code : Program _ _ (numericInputEncoding P)
      numericCodeBitEncoding :=
    projectFirst numericCodeBitEncoding (sideEncoding P)
  let vertices : Program _ _ (numericInputEncoding P)
      (listBitEncoding natBitEncoding) :=
    numericMatchingVertexRangeProgram.comp code
  exact (numericSkewRowsProgram P).comp
    (vertices.fanout (numericMatchingWeightedEdgesProgram P))

/-- Running `numericMatchingSkewRowsProgram` on `(code, (weights, toggles))` returns
    `numericSkewRows (List.range code.2.1.length) (numericMatchingWeightedEdges code weights
    toggles)`. -/
@[simp] theorem numericMatchingSkewRowsProgram_run
    {d : ℕ} (P : Presentation d)
    (code : NumericCode)
    (weights : List P.K)
    (toggles : List Bool) :
    (numericMatchingSkewRowsProgram P).run
        (code, (weights, toggles)) =
      numericSkewRows
        (List.range code.2.1.length)
        (numericMatchingWeightedEdges code weights toggles) := by
  simp [numericMatchingSkewRowsProgram]

/-- Exact-byte, standard TM2 transport to the public dependent
`RawCode` representation. -/
noncomputable def rawCodeMatchingSkewRowsProgram
    {d : ℕ} (P : Presentation d) :
    Program
      (RawCode × (List P.K × List Bool))
      (List (List P.K))
      (rawInputEncoding P)
      (presentationNumericMatrixEncoding P) where
  run input := (numericMatchingSkewRowsProgram P).run
    (input.1.toNumeric, input.2)
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (raw := (numericMatchingSkewRowsProgram P).outputSize)
      (inputMap := fun input : RawCode ×
        (List P.K × List Bool) =>
          (input.1.toNumeric, input.2))
      (rawFunction := (numericMatchingSkewRowsProgram P).run)
      (function := fun input : RawCode ×
        (List P.K × List Bool) =>
          (numericMatchingSkewRowsProgram P).run
            (input.1.toNumeric, input.2))
    · intro input
      change
        productFirstFrame
            (numericCodeBitEncoding.encode
              input.1.toNumeric) ++
          (sideEncoding P).encode input.2 =
        productFirstFrame
            (rawCodeBitEncoding.encode input.1) ++
          (sideEncoding P).encode input.2
      rw [rawCode_toNumeric_encode]
    · intro input
      rfl
  polytime := by
    apply PolytimeComputable.transport_encoding
      (raw := (numericMatchingSkewRowsProgram P).polytime)
      (inputMap := fun input : RawCode ×
        (List P.K × List Bool) =>
          (input.1.toNumeric, input.2))
      (rawFunction := (numericMatchingSkewRowsProgram P).run)
      (function := fun input : RawCode ×
        (List P.K × List Bool) =>
          (numericMatchingSkewRowsProgram P).run
            (input.1.toNumeric, input.2))
    · intro input
      change
        productFirstFrame
            (numericCodeBitEncoding.encode
              input.1.toNumeric) ++
          (sideEncoding P).encode input.2 =
        productFirstFrame
            (rawCodeBitEncoding.encode input.1) ++
          (sideEncoding P).encode input.2
      rw [rawCode_toNumeric_encode]
    · intro input
      rfl

/-- The skew rows program returns the numeric skew rows, over the left rows, of the weighted
    matching edges given by `weights` and `toggles`. -/
@[simp] theorem rawCodeMatchingSkewRowsProgram_run
    {d : ℕ} (P : Presentation d)
    (code : RawCode)
    (weights : List P.K)
    (toggles : List Bool) :
    (rawCodeMatchingSkewRowsProgram P).run
        (code, (weights, toggles)) =
      numericSkewRows
        (List.range code.left.length)
        (numericMatchingWeightedEdges
          code.toNumeric weights toggles) := by
  simp [rawCodeMatchingSkewRowsProgram,
    RawCode.toNumeric]

end SymPlGH.Problem.Matching
