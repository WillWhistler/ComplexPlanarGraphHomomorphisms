module

public import SymPlGH.Problem.Matching.MatchingRawCodeSkewMatrixProgram
public import SymPlGH.Problem.Matching.MatchingNumericMaskedSkewMatrixProgram

/-!
# Masked skew matrix from public matching RawCode

This standard TM2 program exposes one more physically framed Boolean
list than the ordinary skew producer. The Boolean at each right-row
position determines whether that labelled edge contributes its weight.
-/

@[expose] public section

namespace SymPlGH.Problem.Matching

open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev MatchingRawCodeMaskedSkewProgram.B := boolBitEncoding
open MatchingRawCodeMaskedSkewProgram
noncomputable abbrev MatchingRawCodeMaskedSkewProgram.weightsEncoding
    {d : ℕ} (P : Presentation d) :=
  listBitEncoding P.bitEncoding
abbrev MatchingRawCodeMaskedSkewProgram.bitsEncoding := listBitEncoding B
noncomputable abbrev MatchingRawCodeMaskedSkewProgram.sideEncoding
    {d : ℕ} (P : Presentation d) :=
  prodBitEncoding (weightsEncoding P) bitsEncoding
noncomputable abbrev MatchingRawCodeMaskedSkewProgram.numericInputEncoding
    {d : ℕ} (P : Presentation d) :=
  prodBitEncoding
    (prodBitEncoding numericCodeBitEncoding
      (sideEncoding P)) bitsEncoding
noncomputable abbrev MatchingRawCodeMaskedSkewProgram.rawInputEncoding
    {d : ℕ} (P : Presentation d) :=
  prodBitEncoding
    (prodBitEncoding rawCodeBitEncoding
      (sideEncoding P)) bitsEncoding

/-- The polynomial-time program sending `((code, (weights, toggles)), keep)` to
    `numericMaskedSkewRows (List.range code.2.1.length) (numericMatchingWeightedEdges code weights
    toggles) keep`. -/
noncomputable def numericMatchingMaskedSkewRowsProgram
    {d : ℕ} (P : Presentation d) :
    Program
      ((NumericCode × (List P.K × List Bool)) × List Bool)
      (List (List P.K))
      (numericInputEncoding P)
      (presentationNumericMatrixEncoding P) := by
  let base : Program _ _ (numericInputEncoding P)
      (prodBitEncoding numericCodeBitEncoding
        (sideEncoding P)) :=
    projectFirst
      (prodBitEncoding numericCodeBitEncoding
        (sideEncoding P)) bitsEncoding
  let keep : Program _ _ (numericInputEncoding P)
      bitsEncoding :=
    projectSecond
      (prodBitEncoding numericCodeBitEncoding
        (sideEncoding P)) bitsEncoding
  let code : Program _ _ (numericInputEncoding P)
      numericCodeBitEncoding :=
    (projectFirst numericCodeBitEncoding
      (sideEncoding P)).comp base
  let vertices : Program _ _ (numericInputEncoding P)
      (listBitEncoding natBitEncoding) :=
    numericMatchingVertexRangeProgram.comp code
  let edges : Program _ _ (numericInputEncoding P)
      (listBitEncoding
        (prodBitEncoding
          (prodBitEncoding natBitEncoding natBitEncoding)
          P.bitEncoding)) :=
    (numericMatchingWeightedEdgesProgram P).comp base
  exact (numericMaskedSkewRowsProgram P).comp
    ((vertices.fanout edges).fanout keep)

/-- The masked skew rows program of a matching code returns the numeric masked skew rows of its
    weighted edges. -/
@[simp] theorem numericMatchingMaskedSkewRowsProgram_run
    {d : ℕ} (P : Presentation d)
    (code : NumericCode)
    (weights : List P.K) (toggles keep : List Bool) :
    (numericMatchingMaskedSkewRowsProgram P).run
      ((code, (weights, toggles)), keep) =
    numericMaskedSkewRows
      (List.range code.2.1.length)
      (numericMatchingWeightedEdges code weights toggles)
      keep := by
  simp [numericMatchingMaskedSkewRowsProgram]

/-- Exact-byte transport to the public RawCode encoding. -/
noncomputable def rawCodeMatchingMaskedSkewRowsProgram
    {d : ℕ} (P : Presentation d) :
    Program
      ((RawCode × (List P.K × List Bool)) × List Bool)
      (List (List P.K))
      (rawInputEncoding P)
      (presentationNumericMatrixEncoding P) where
  run input := (numericMatchingMaskedSkewRowsProgram P).run
    ((input.1.1.toNumeric, input.1.2), input.2)
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (raw := (numericMatchingMaskedSkewRowsProgram P).outputSize)
      (inputMap := fun input :
        (RawCode × (List P.K × List Bool)) × List Bool =>
        ((input.1.1.toNumeric, input.1.2), input.2))
      (rawFunction :=
        (numericMatchingMaskedSkewRowsProgram P).run)
      (function := fun input :
        (RawCode × (List P.K × List Bool)) × List Bool =>
        (numericMatchingMaskedSkewRowsProgram P).run
          ((input.1.1.toNumeric, input.1.2), input.2))
    · intro input
      change productFirstFrame
        (productFirstFrame
          (numericCodeBitEncoding.encode
            input.1.1.toNumeric) ++
          (sideEncoding P).encode input.1.2) ++
        bitsEncoding.encode input.2 =
        productFirstFrame
          (productFirstFrame
            (rawCodeBitEncoding.encode input.1.1) ++
            (sideEncoding P).encode input.1.2) ++
          bitsEncoding.encode input.2
      rw [rawCode_toNumeric_encode]
    · intro input
      rfl
  polytime := by
    apply PolytimeComputable.transport_encoding
      (raw := (numericMatchingMaskedSkewRowsProgram P).polytime)
      (inputMap := fun input :
        (RawCode × (List P.K × List Bool)) × List Bool =>
        ((input.1.1.toNumeric, input.1.2), input.2))
      (rawFunction :=
        (numericMatchingMaskedSkewRowsProgram P).run)
      (function := fun input :
        (RawCode × (List P.K × List Bool)) × List Bool =>
        (numericMatchingMaskedSkewRowsProgram P).run
          ((input.1.1.toNumeric, input.1.2), input.2))
    · intro input
      change productFirstFrame
        (productFirstFrame
          (numericCodeBitEncoding.encode
            input.1.1.toNumeric) ++
          (sideEncoding P).encode input.1.2) ++
        bitsEncoding.encode input.2 =
        productFirstFrame
          (productFirstFrame
            (rawCodeBitEncoding.encode input.1.1) ++
            (sideEncoding P).encode input.1.2) ++
          bitsEncoding.encode input.2
      rw [rawCode_toNumeric_encode]
    · intro input
      rfl

/-- The masked skew rows program returns the numeric masked skew rows of the weighted matching
    edges of the code over its left vertices, with mask `keep`. -/
@[simp] theorem rawCodeMatchingMaskedSkewRowsProgram_run
    {d : ℕ} (P : Presentation d)
    (code : RawCode)
    (weights : List P.K) (toggles keep : List Bool) :
    (rawCodeMatchingMaskedSkewRowsProgram P).run
      ((code, (weights, toggles)), keep) =
    numericMaskedSkewRows
      (List.range code.left.length)
      (numericMatchingWeightedEdges
        code.toNumeric weights toggles) keep := by
  simp [rawCodeMatchingMaskedSkewRowsProgram,
    RawCode.toNumeric]

end SymPlGH.Problem.Matching
