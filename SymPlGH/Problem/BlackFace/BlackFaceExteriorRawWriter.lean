module

public import SymPlGH.Diagram.RawEncoding
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.FixedProgramList
public import SymPlGH.Complexity.Structured.FramedListFirstIndex
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Diagram.Encoding

/-!
# Raw exterior assembly from full physical rows

Scan the complete pairing row to pay for every flag address.
Its owner is read from the internal port rows or from the boundary
row. A separate correctness theorem identifies the result with an
ordered dependent shape whenever these three rows present that shape.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Diagram SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev BlackFaceExteriorRawWriter.N := natBitEncoding
open BlackFaceExteriorRawWriter
abbrev BlackFaceExteriorRawWriter.B := boolBitEncoding
abbrev BlackFaceExteriorRawWriter.Row := listBitEncoding N
abbrev BlackFaceExteriorRawWriter.Rows := listBitEncoding Row
abbrev BlackFaceExteriorRawWriter.OwnerBits := prodBitEncoding Rows Row

/-- Literal complete pairing, ordered internal ports, and exposed flags. -/
abbrev ExteriorRawRows := List ℕ × (List (List ℕ) × List ℕ)
/-- The bit encoding of pairs of `Row` and `OwnerBits`. -/
abbrev exteriorRawRowsBits := prodBitEncoding Row OwnerBits

/-- Read the unique owner on a well-formed port presentation.
The total expression uses the length as a sentinel for no match. -/
def exteriorOwner (ports : List (List ℕ)) (boundary : List ℕ) (flag : ℕ) : ℕ :=
  let vertex := (ports.map (fun row => row.contains flag)).idxOf true
  if vertex < ports.length then 2*vertex else 2*boundary.idxOf flag+1

def vertexHasFlag : Program (ℕ × List ℕ) Bool (prodBitEncoding N Row) B := by
  let row := projectSecond N Row
  let index := (firstIndexFramedList N).comp (Program.identity (prodBitEncoding N Row))
  exact lessThan.comp (index.fanout ((lengthFramedList N).comp row))

private theorem vertexHasFlag_run (flag : ℕ) (row : List ℕ) :
    vertexHasFlag.run (flag,row) = row.contains flag := by
  simp only [vertexHasFlag,Program.comp_run,Program.fanout_run,Program.identity_run,projectSecond_run,
    firstIndexFramedList_run,lengthFramedList_run,lessThan_run]
  exact Bool.eq_iff_iff.mpr (by simp [List.idxOf_lt_length_iff])

abbrev OwnerInput := prodBitEncoding OwnerBits N

def BlackFaceExteriorRawWriter.ownerProgram : Program ((List (List ℕ) × List ℕ) × ℕ) ℕ OwnerInput N := by
  let rows := (projectFirst Rows Row).comp (projectFirst OwnerBits N)
  let boundary := (projectSecond Rows Row).comp (projectFirst OwnerBits N)
  let dart := projectSecond OwnerBits N
  let owners := (retainedWordRow vertexHasFlag).comp (dart.fanout rows)
  let inner := (firstIndexFramedList B).comp ((constant OwnerInput B true).fanout owners)
  let isPort := lessThan.comp (inner.fanout ((lengthFramedList Row).comp rows))
  let port := add.comp (inner.fanout inner)
  let outer := twoMulAddOne.comp ((firstIndexFramedList N).comp (dart.fanout boundary))
  exact (selectByBool N).comp (isPort.fanout (port.fanout outer))

private theorem ownerProgram_run (p : List (List ℕ)) (b : List ℕ) (flag : ℕ) :
    ownerProgram.run ((p,b),flag) = exteriorOwner p b flag := by
  simp only [ownerProgram,exteriorOwner,Program.comp_run,Program.fanout_run,projectFirst_run,
    projectSecond_run,retainedWordRow_run,vertexHasFlag_run,firstIndexFramedList_run,constant_run,
    lengthFramedList_run,lessThan_run,selectByBool_run,add_run,twoMulAddOne_run,Nat.two_mul,decide_eq_true_eq]

def flagCountRow : Program (List ℕ) (List ℕ) Row Row :=
  (mapFramedList (projectFirst N N)).comp (enumerateFramedList N)

private theorem flagCountRow_run (p : List ℕ) :
    flagCountRow.run p = List.range p.length := by
  simp [flagCountRow,List.mapIdx_eq_ofFn,List.ofFn_eq_map,Function.comp_def,List.map_coe_finRange_eq_range]

def BlackFaceExteriorRawWriter.attachProgram : Program ExteriorRawRows (List ℕ) exteriorRawRowsBits Row :=
  (retainedWordRow ownerProgram).comp ((projectSecond Row OwnerBits).fanout
    (flagCountRow.comp (projectFirst Row OwnerBits)))

/-- Ordered raw shape, with no free circles and one checked count
obtained directly from each physical source row. -/
def exteriorRawShape (source : ExteriorRawRows) : RawShapeCode where
  flag_count := source.1.length
  vertexCount := source.2.1.length
  boundaryCount := source.2.2.length
  attach := (List.range source.1.length).map (exteriorOwner source.2.1 source.2.2)
  pairing := source.1
  arity := source.2.1.map List.length
  portFlag := source.2.1
  boundaryFlag := source.2.2
  circles := 0

def serialisedExteriorShape : Program ExteriorRawRows (List (List ℕ)) exteriorRawRowsBits Rows := by
  let pairing := projectFirst Row OwnerBits
  let ports := (projectFirst Rows Row).comp (projectSecond Row OwnerBits)
  let boundary := (projectSecond Rows Row).comp (projectSecond Row OwnerBits)
  let flags := (singletonFramedList N).comp ((lengthFramedList N).comp pairing)
  let vertices := (singletonFramedList N).comp ((lengthFramedList Row).comp ports)
  let exposed := (singletonFramedList N).comp ((lengthFramedList N).comp boundary)
  let arities := (mapFramedList (lengthFramedList N)).comp ports
  let header := listFixedPrograms exteriorRawRowsBits Row
    [flags,vertices,exposed,constant exteriorRawRowsBits Row [0],attachProgram,pairing,arities,boundary]
  exact (appendFramedList Row).comp (header.fanout ports)

theorem serialisedExteriorShape_run (source : ExteriorRawRows) :
    serialisedExteriorShape.run source = (exteriorRawShape source).serialise := by
  rcases source with ⟨pairing,ports,boundary⟩
  simp only [serialisedExteriorShape,attachProgram,exteriorRawShape,RawShapeCode.serialise,
    Program.comp_run,Program.fanout_run,appendFramedList_run,listFixedPrograms_run,projectFirst_run,
    projectSecond_run,List.map_cons,List.map_nil,lengthFramedList_run,singletonFramedList_run,constant_run,
    retainedWordRow_run,flagCountRow_run,ownerProgram_run,mapFramedList_run]
  rfl

/-- Standard bit-program for printing a complete paired raw
diagram from its ordered rows and literal boundary. -/
def exteriorRawShapeProgram : Program ExteriorRawRows RawShapeCode exteriorRawRowsBits RawShapeCode.bitEncoding where
  run := exteriorRawShape
  outputSize := PolynomialOutputSize.transport_encoding (inputMap := id) (function := exteriorRawShape)
    (fun _ => rfl) (fun source => by rw [serialisedExteriorShape_run]; rfl) serialisedExteriorShape.outputSize
  polytime := PolytimeComputable.transport_encoding (inputMap := id) (function := exteriorRawShape)
    (fun _ => rfl) (fun source => by rw [serialisedExteriorShape_run]; rfl) serialisedExteriorShape.polytime

/-- The exterior raw shape program computes the exterior raw shape of the source rows. -/
@[simp] theorem exteriorRawShapeProgram_run (source : ExteriorRawRows) :
    exteriorRawShapeProgram.run source = exteriorRawShape source := rfl

end SymPlGH.Record
