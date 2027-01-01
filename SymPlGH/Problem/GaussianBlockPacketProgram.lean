module

public import SymPlGH.Bridge.Gaussian.GaussianCertifiedMatrixProgram
public import SymPlGH.Complexity.Structured.FramedListFlatten

/-!
Gaussian block data (the physical mode list, vertex-local edge blocks and wire edges), its
encoding, and the program that flattens the local and wire quadratic records into one packet.
-/

@[expose] public section

namespace SymPlGH.Problem.Gaussian

open SymPlGH.Statement
open SymPlGH.Problem.Matching
open SymPlGH.Algorithm.Pfaffian.Gaussian
open SymPlGH.Bridge.Gaussian
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open scoped Classical

/-- Physical mode list, vertex-local edge blocks, and wire edge
blocks; endpoints in each block are already global mode identifiers. -/
abbrev GaussianBlockData (K : Type) :=
  List ℕ ×
    (List (List (NumericWeightedEdge K)) ×
      List (List (NumericWeightedEdge K)))

noncomputable abbrev edgeEncoding_gaussianBlockPacketProgram
    {d : ℕ} (P : Presentation d) :=
  prodBitEncoding
    (prodBitEncoding natBitEncoding natBitEncoding)
    P.bitEncoding

noncomputable abbrev blockEncoding
    {d : ℕ} (P : Presentation d) :=
  listBitEncoding (listBitEncoding (edgeEncoding_gaussianBlockPacketProgram P))

/-- The bit encoding of `GaussianBlockData P.K`. -/
noncomputable def gaussianBlockDataEncoding
    {d : ℕ} (P : Presentation d) :
    BitEncoding (GaussianBlockData P.K) :=
  prodBitEncoding (listBitEncoding natBitEncoding)
    (prodBitEncoding (blockEncoding P)
      (blockEncoding P))

/-- Flatten independently produced local and wire quadratic records
without changing their order or exact coefficients. -/
noncomputable def gaussianBlockFlattenProgram
    {d : ℕ} (P : Presentation d) :
    Program (GaussianBlockData P.K)
      (SparseMatrixData P.K)
      (gaussianBlockDataEncoding P)
      (sparseMatrixDataEncoding P) := by
  let vertices := projectFirst
    (listBitEncoding natBitEncoding)
    (prodBitEncoding (blockEncoding P)
      (blockEncoding P))
  let blocks := projectSecond
    (listBitEncoding natBitEncoding)
    (prodBitEncoding (blockEncoding P)
      (blockEncoding P))
  let localBlocks :=
    (projectFirst (blockEncoding P)
      (blockEncoding P)).comp blocks
  let wireBlocks :=
    (projectSecond (blockEncoding P)
      (blockEncoding P)).comp blocks
  let localEdges :=
    (flattenFramedList (edgeEncoding_gaussianBlockPacketProgram P)).comp
      localBlocks
  let wireEdges :=
    (flattenFramedList (edgeEncoding_gaussianBlockPacketProgram P)).comp
      wireBlocks
  exact vertices.fanout
    (localEdges.fanout wireEdges)

/-- The block flatten program keeps the first component and flattens both lists of Gaussian blocks. -/
@[simp] theorem gaussianBlockFlattenProgram_run
    {d : ℕ} (P : Presentation d)
    (data : GaussianBlockData P.K) :
    (gaussianBlockFlattenProgram P).run data =
      (data.1,
        (data.2.1.flatten, data.2.2.flatten)) := by
  simp [gaussianBlockFlattenProgram,
    flattenFramedList_run]

/-- The block data has mode list `0, …, 2m - 1` and off-diagonal blocks. -/
def IsCertifiedGaussianBlockData
    {d : ℕ} (P : Presentation d)
    (data : GaussianBlockData P.K) : Prop :=
  ∃ m : ℕ,
    data.1 = List.range (2 * m) ∧
      (∀ block ∈ data.2.1,
        EdgeListOffDiagonal block) ∧
      (∀ block ∈ data.2.2,
        EdgeListOffDiagonal block)

/-- Certified Gaussian block data. -/
abbrev CertifiedGaussianBlockData
    {d : ℕ} (P : Presentation d) :=
  {data : GaussianBlockData P.K //
    IsCertifiedGaussianBlockData P data}

/-- The bit encoding of `CertifiedGaussianBlockData P`. -/
noncomputable def certifiedGaussianBlockDataEncoding
    {d : ℕ} (P : Presentation d) :
    BitEncoding (CertifiedGaussianBlockData P) :=
  BitEncoding.restrict
    (gaussianBlockDataEncoding P)
    (IsCertifiedGaussianBlockData P)

/-- Flattening off-diagonal blocks gives an off-diagonal edge list. -/
theorem edgeListOffDiagonal_flatten
    {K : Type}
    (blocks : List (List (NumericWeightedEdge K)))
    (hblocks : ∀ block ∈ blocks,
      EdgeListOffDiagonal block) :
    EdgeListOffDiagonal blocks.flatten := by
  induction blocks with
  | nil =>
      intro edge hedge
      simp at hedge
  | cons block rest ih =>
      rw [List.flatten_cons]
      apply (edgeListOffDiagonal_append
        block rest.flatten).mpr
      refine ⟨hblocks block (by simp), ih ?_⟩
      intro item hitem
      exact hblocks item (by simp [hitem])

/-- The erased certification survives flattening of all blocks. -/
noncomputable def certifiedGaussianBlockFlatten
    {d : ℕ} (P : Presentation d)
    (input : CertifiedGaussianBlockData P) :
    CertifiedSparseMatrixData P := by
  refine ⟨(gaussianBlockFlattenProgram P).run input.val,
    ?_⟩
  obtain ⟨m, hvertices, hlocal, hwire⟩ :=
    input.property
  refine ⟨m, ?_, ?_, ?_⟩
  · simpa [gaussianBlockFlattenProgram_run] using
      hvertices
  · simpa [gaussianBlockFlattenProgram_run] using
      edgeListOffDiagonal_flatten
        input.val.2.1 hlocal
  · simpa [gaussianBlockFlattenProgram_run] using
      edgeListOffDiagonal_flatten
        input.val.2.2 hwire

/-- The certified flattening of Gaussian blocks is the block flatten program applied to the input. -/
@[simp] theorem certifiedGaussianBlockFlatten_val
    {d : ℕ} (P : Presentation d)
    (input : CertifiedGaussianBlockData P) :
    (certifiedGaussianBlockFlatten P input).val =
      (gaussianBlockFlattenProgram P).run input.val := rfl

/-- The certification is erased in the physical word, so the raw
flattening machine implements the certified function byte-for-byte. -/
noncomputable def certifiedGaussianBlockFlattenProgram
    {d : ℕ} (P : Presentation d) :
    Program (CertifiedGaussianBlockData P)
      (CertifiedSparseMatrixData P)
      (certifiedGaussianBlockDataEncoding P)
      (certifiedSparseMatrixDataEncoding P) where
  run := certifiedGaussianBlockFlatten P
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := Subtype.val)
      (rawFunction :=
        (gaussianBlockFlattenProgram P).run)
      (function := certifiedGaussianBlockFlatten P)
      (raw :=
        (gaussianBlockFlattenProgram P).outputSize)
    · intro input
      rfl
    · intro input
      rfl
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := Subtype.val)
      (rawFunction :=
        (gaussianBlockFlattenProgram P).run)
      (function := certifiedGaussianBlockFlatten P)
      (raw :=
        (gaussianBlockFlattenProgram P).polytime)
    · intro input
      rfl
    · intro input
      rfl

/-- `certifiedGaussianBlockFlattenProgram` computes `certifiedGaussianBlockFlatten`. -/
@[simp] theorem certifiedGaussianBlockFlattenProgram_run
    {d : ℕ} (P : Presentation d)
    (input : CertifiedGaussianBlockData P) :
    (certifiedGaussianBlockFlattenProgram P).run input =
      certifiedGaussianBlockFlatten P input := rfl

end SymPlGH.Problem.Gaussian
