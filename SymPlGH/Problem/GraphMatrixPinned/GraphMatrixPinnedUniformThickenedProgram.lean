module

public import SymPlGH.Problem.GraphMatrixPinned.GraphMatrixPinnedUniformAnchorProgram
public import SymPlGH.Problem.GraphMatrixTwo.GraphMatrixTwoEquivThickenedPairCodeProgram
public import SymPlGH.Complexity.Structured.OfPolytime

/-!
# Costed pinned copied-source writer

The equality pair is the copied pair. Pins and diagonal marks
are retained in order and moved to the first copy of their source
variable. The output range certificates are erased by its encoding.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev GraphMatrixPinnedUniformThickenedProgram.N := natBitEncoding
open GraphMatrixPinnedUniformThickenedProgram
abbrev GraphMatrixPinnedUniformThickenedProgram.U := unaryNatBitEncoding
abbrev GraphMatrixPinnedUniformThickenedProgram.Pin := rawPinWordBitEncoding
abbrev GraphMatrixPinnedUniformThickenedProgram.Pins := listBitEncoding Pin
abbrev GraphMatrixPinnedUniformThickenedProgram.Diagonal := listBitEncoding N
abbrev GraphMatrixPinnedUniformThickenedProgram.Rows := prodBitEncoding Pins Diagonal
noncomputable abbrev GraphMatrixPinnedUniformThickenedProgram.Pair := twoEquivCodeBitEncoding
noncomputable abbrev GraphMatrixPinnedUniformThickenedProgram.Raw := prodBitEncoding Pair Rows

/-- Print the copied equality pair and both anchored unary rows from
the full physical pinned source and a unary exponent. -/
noncomputable def rawUniformPinnedThickenedCodeProgram :
    Program (RawPinnedTwoEquivCode × ℕ) RawPinnedTwoEquivCode
      (prodBitEncoding Raw U) Raw := by
  let source := projectFirst Raw U
  let exponent := projectSecond Raw U
  let pair := (projectFirst Pair Rows).comp source
  let rows := (projectSecond Pair Rows).comp source
  let pins := (projectFirst Pins Diagonal).comp rows
  let diagonal := (projectSecond Pins Diagonal).comp rows
  let copiedPair := checkedUniformThickenedPairCodeProgram.comp
    (pair.fanout exponent)
  let copiedPins := pinnedUniformAnchorPinsProgram.comp
    (exponent.fanout pins)
  let copiedDiagonal := pinnedUniformAnchorDiagonalProgram.comp
    (exponent.fanout diagonal)
  exact copiedPair.fanout (copiedPins.fanout copiedDiagonal)

/-- The raw thickening program thickens the pair code by `t` and multiplies each pin position and
    pinned vertex by `t + 1`. -/
@[simp] theorem rawUniformPinnedThickenedCodeProgram_run
    (raw : RawPinnedTwoEquivCode) (t : ℕ) :
    rawUniformPinnedThickenedCodeProgram.run (raw, t) =
      (checkedUniformThickenedPairCode raw.1 t,
        (raw.2.1.map fun pin =>
          (pin.1 * (t + 1), pin.2),
         raw.2.2.map fun vertex => vertex * (t + 1))) := by
  rcases raw with ⟨pair, pins, diagonal⟩
  simp [rawUniformPinnedThickenedCodeProgram,
    Raw, Pair, Rows, Pins, Diagonal,
    checkedUniformThickenedPairCode_eq_fixed]

/-- The copied equality pair has exactly `t+1` numbered positions for
each original variable. -/
theorem checkedUniformThickenedPairCode_variableCount
    (input : TwoEquivCode) (t : ℕ) :
    (checkedUniformThickenedPairCode input t).val.1.val.variableCount =
      input.val.1.val.variableCount * (t + 1) := by
  rw [checkedUniformThickenedPairCode_eq_fixed]
  change ((repeatedRootLabelsProgram t).run
    (repeatedComponentLabelsProgram.run input.val.1)).length = _
  rw [repeatedRootLabelsProgram_length,
    repeatedComponentLabelsProgram_eq_componentRoots]
  simp

/-- The raw output's anchored pin and diagonal indices fit the copied
variable count. -/
theorem rawUniformPinnedThickenedCodeProgram_valid
    {k l : ℕ} (source : PinnedTwoEquivCode k l) (t : ℕ) :
    (rawUniformPinnedThickenedCodeProgram.run
      (source.val, t)).Valid k l := by
  rw [rawUniformPinnedThickenedCodeProgram_run]
  constructor
  · intro pin hpin
    obtain ⟨oldPin, holdPin, rfl⟩ := List.mem_map.mp hpin
    obtain ⟨hvertex, hrow, hcolumn⟩ :=
      source.property.1 oldPin holdPin
    refine ⟨?_, hrow, hcolumn⟩
    rw [checkedUniformThickenedPairCode_variableCount]
    exact Nat.mul_lt_mul_of_pos_right hvertex (by omega)
  · intro vertex hvertex
    obtain ⟨oldVertex, holdVertex, rfl⟩ :=
      List.mem_map.mp hvertex
    have hsource := source.property.2 oldVertex holdVertex
    rw [checkedUniformThickenedPairCode_variableCount]
    exact Nat.mul_lt_mul_of_pos_right hsource (by omega)

/-- Validated copied pinned source, with its range proof absent from
the output bits. -/
noncomputable def checkedUniformPinnedThickenedCode
    {k l : ℕ} (source : PinnedTwoEquivCode k l)
    (t : ℕ) : PinnedTwoEquivCode k l :=
  ⟨rawUniformPinnedThickenedCodeProgram.run (source.val, t),
    rawUniformPinnedThickenedCodeProgram_valid source t⟩

/-- A single standard-TM2 program prints the copied pinned source;
both the original source and the exponent are physical inputs. -/
noncomputable def checkedUniformPinnedThickenedCodeProgram
    (k l : ℕ) :
    Program (PinnedTwoEquivCode k l × ℕ) (PinnedTwoEquivCode k l)
      (prodBitEncoding (pinnedTwoEquivCodeBitEncoding k l) U)
      (pinnedTwoEquivCodeBitEncoding k l) := by
  have hpoly : PolytimeComputable
      (prodBitEncoding (pinnedTwoEquivCodeBitEncoding k l) U)
      (pinnedTwoEquivCodeBitEncoding k l)
      (fun input : PinnedTwoEquivCode k l × ℕ =>
        checkedUniformPinnedThickenedCode input.1 input.2) := by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun input : PinnedTwoEquivCode k l × ℕ =>
        (input.1.val, input.2))
      (function := fun input : PinnedTwoEquivCode k l × ℕ =>
        checkedUniformPinnedThickenedCode input.1 input.2)
      (raw := rawUniformPinnedThickenedCodeProgram.polytime)
    · rintro ⟨source, t⟩
      rfl
    · rintro ⟨source, t⟩
      rfl
  exact Program.ofPolytime _ _
    (fun input =>
      checkedUniformPinnedThickenedCode input.1 input.2)
    hpoly

/-- The checked thickening program thickens each edge uniformly. -/
@[simp] theorem checkedUniformPinnedThickenedCodeProgram_run
    {k l : ℕ} (source : PinnedTwoEquivCode k l)
    (t : ℕ) :
    (checkedUniformPinnedThickenedCodeProgram k l).run
        (source, t) =
      checkedUniformPinnedThickenedCode source t := rfl

end SymPlGH.Problem.GraphMatrix
