module

public import SymPlGH.Complexity.Structured.FramedListCartesian
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.RationalListProduct

/-!
# Source-paid rational cup rows

The input supplies a physically framed list of one-cocycle vectors
and ordered triangle edge pairs `(01,12)`. This standard-TM2 program
prints the Alexander–Whitney cup coefficient row for every ordered
pair of supplied vectors. Missing coordinates are interpreted as zero,
making the machine total on malformed row lengths.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev RationalCupRowsProgram.Q := ratBitEncoding
open RationalCupRowsProgram
abbrev RationalCupRowsProgram.QL := listBitEncoding Q
abbrev RationalCupRowsProgram.QLL := listBitEncoding QL
abbrev RationalCupRowsProgram.N := natBitEncoding
abbrev RationalCupRowsProgram.EdgePair := prodBitEncoding N N
abbrev RationalCupRowsProgram.EdgePairs := listBitEncoding EdgePair
abbrev VectorPair := prodBitEncoding QL QL
abbrev RationalCupRowsProgram.CellInput := prodBitEncoding VectorPair EdgePair
abbrev RationalCupRowsProgram.RowInput := prodBitEncoding VectorPair EdgePairs
abbrev RationalCupRowsProgram.Input := prodBitEncoding QLL EdgePairs

/-- The coordinate of a vector at an index, zero beyond its length. -/
def rationalCupCoordinate (vector : List ℚ) (index : ℕ) : ℚ :=
  vector[index]?.getD 0

/-- One cup coefficient `c[edge01] * d[edge12]`, with zero for a
missing entry of either supplied vector. -/
noncomputable def rationalCupCellProgram :
    Program ((List ℚ × List ℚ) × (ℕ × ℕ)) ℚ
      CellInput Q := by
  let vectors := projectFirst VectorPair EdgePair
  let edges := projectSecond VectorPair EdgePair
  let left := (projectFirst QL QL).comp vectors
  let right := (projectSecond QL QL).comp vectors
  let edge01 := (projectFirst N N).comp edges
  let edge12 := (projectSecond N N).comp edges
  let c := (selectFramedListGetD Q 0).comp
    (edge01.fanout left)
  let d := (selectFramedListGetD Q 0).comp
    (edge12.fanout right)
  exact rationalMultiplication.comp (c.fanout d)

/-- The cup cell is the product of the first cochain on edge `01` and the second on edge `12`. -/
@[simp] theorem rationalCupCellProgram_run
    (c d : List ℚ) (edge01 edge12 : ℕ) :
    rationalCupCellProgram.run ((c, d), (edge01, edge12)) =
      rationalCupCoordinate c edge01 * rationalCupCoordinate d edge12 := by
  simp [rationalCupCellProgram, rationalCupCoordinate]

/-- Every physical triangle frame contributes one coefficient to
the cup row for a retained pair of cocycle vectors. -/
noncomputable def rationalCupRowProgram :
    Program ((List ℚ × List ℚ) × List (ℕ × ℕ))
      (List ℚ) RowInput QL :=
  retainedWordRow rationalCupCellProgram

/-- The cup row of two one-cochains lists, for each triangle, the product of their values on the
    edges `01` and `12`. -/
@[simp] theorem rationalCupRowProgram_run
    (c d : List ℚ) (triangles : List (ℕ × ℕ)) :
    rationalCupRowProgram.run ((c, d), triangles) =
      triangles.map (fun edges =>
        rationalCupCoordinate c edges.1 * rationalCupCoordinate d edges.2) := by
  simp [rationalCupRowProgram]

/-- Print cup rows for every ordered pair in the supplied framed
basis list, in left-major pair order. -/
noncomputable def rationalCupRowsProgram :
    Program (List (List ℚ) × List (ℕ × ℕ))
      (List (List ℚ)) Input QLL := by
  let basis := projectFirst QLL EdgePairs
  let triangles := projectSecond QLL EdgePairs
  let pairs := (cartesianFramedList QL QL).comp
    (basis.fanout basis)
  let row := rationalCupRowProgram.comp
    (swapProduct EdgePairs VectorPair)
  exact (retainedWordRow row).comp
    (triangles.fanout pairs)

/-- The program lists the cup rows of all ordered pairs of basis cochains. -/
@[simp] theorem rationalCupRowsProgram_run
    (basis : List (List ℚ))
    (triangles : List (ℕ × ℕ)) :
    rationalCupRowsProgram.run (basis, triangles) =
      (basis.flatMap fun c => basis.map fun d => (c, d)).map
        (fun pair => triangles.map fun edges =>
          rationalCupCoordinate pair.1 edges.1 *
            rationalCupCoordinate pair.2 edges.2) := by
  simp [rationalCupRowsProgram]

end SymPlGH.Complexity.Structured
