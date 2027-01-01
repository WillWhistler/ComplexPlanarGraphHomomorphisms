module

public import SymPlGH.Problem.TwoSorted.TwoSortedFieldedPublicWriter
public import SymPlGH.Problem.TwoSorted.TwoSortedFlaggedPlaneInput
public import SymPlGH.Problem.TwoSorted.TwoSortedConnectedTotalRouting
public import SymPlGH.Complexity.Structured.FramedListZipDefault
public import SymPlGH.Complexity.Structured.RetainedFramedFilter
public import SymPlGH.Complexity.Structured.UnaryRange

/-!
# Numbered edges and mark words of placed native coupons

A placed piece carries the final address of each of its original
vertices. Its edge occurrences are gathered in piece order. Its
complete mark words go to their addressed sites in the same order,
including repeated labels and several words at one seam vertex.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.Complexity.Structured

abbrev NativeRailRows.N := natBitEncoding
open NativeRailRows
abbrev NativeRailRows.Ns := listBitEncoding N
abbrev U_nativeRailRows := unaryNatBitEncoding
abbrev NativeRailRows.M := listBitEncoding Ns
abbrev NativeRailRows.Addr := prodBitEncoding Ns Ns
abbrev NativeRailRows.Edge := prodBitEncoding N N
abbrev NativeRailRows.Edges := listBitEncoding Edge
abbrev NativeRailRows.Mark := prodBitEncoding N Ns
abbrev NativeRailRows.Marks := listBitEncoding Mark
abbrev NativeRailRows.G := graphNumericEncoding

/-- The actual old edges and marks, with an address for every
vertex on each shore of this piece. -/
abbrev NativeRailPiece := (List ℕ × List ℕ) × (GraphCode × (MarkRows × MarkRows))

/-- The bit encoding of `NativeRailPiece`. -/
abbrev nativeRailPieceBits : BitEncoding NativeRailPiece :=
  prodBitEncoding Addr (prodBitEncoding G (prodBitEncoding M M))

/-- The unary shore sizes keep the declared isolated vertices
even if no piece has an edge at their addresses. -/
abbrev NativeRailPlacement := (ℕ × ℕ) × List NativeRailPiece

/-- The bit encoding of `NativeRailPlacement`. -/
abbrev nativeRailPlacementBits : BitEncoding NativeRailPlacement :=
  prodBitEncoding (prodBitEncoding U_nativeRailRows U_nativeRailRows) (listBitEncoding nativeRailPieceBits)

namespace NativeRailPiece

/-- Rename each edge occurrence by its two literal rail addresses. -/
def edgeRows (p : NativeRailPiece) : List (ℕ × ℕ) :=
  p.2.1.edges.map fun (a,b) => (p.1.1[a]?.getD 0,p.1.2[b]?.getD 0)

/-- Zip each complete local word with the address to which it was placed. -/
def markAddresses (addresses : List ℕ) (words : MarkRows) : List (ℕ × List ℕ) :=
  addresses.mapIdx fun i v => (v,words[i]?.getD [])

def edgeAtAddresses : Program ((List ℕ × List ℕ) × (ℕ × ℕ)) (ℕ × ℕ)
    (prodBitEncoding Addr Edge) Edge := by
  let maps := projectFirst Addr Edge
  let ends := projectSecond Addr Edge
  let read := selectFramedListGetD N 0
  exact (read.comp (((projectFirst N N).comp ends).fanout ((projectFirst Ns Ns).comp maps))).fanout
    (read.comp (((projectSecond N N).comp ends).fanout ((projectSecond Ns Ns).comp maps)))

/-- Append no new interaction at an identified port. Only rename
the endpoints of each old edge occurrence. -/
def edgeRowsProgram : Program NativeRailPiece (List (ℕ × ℕ)) nativeRailPieceBits Edges :=
  (retainedWordRow edgeAtAddresses).comp
    ((projectFirst Addr _).fanout (GraphCode.edgeRowsProgram.comp ((projectFirst G _).comp (projectSecond Addr _))))

/-- The edge rows program lists the edge rows of a piece. -/
@[simp] theorem edgeRowsProgram_run (piece : NativeRailPiece) :
    edgeRowsProgram.run piece = edgeRows piece := by
  rcases piece with ⟨⟨left,right⟩,graph,fields⟩
  simp only [edgeRowsProgram,edgeAtAddresses,edgeRows,Program.comp_run,Program.fanout_run,
    retainedWordRow_run,projectFirst_run,projectSecond_run,GraphCode.edgeRowsProgram_run,selectFramedListGetD_run]

def markAddressProgram (right : Bool) : Program NativeRailPiece (List (ℕ × List ℕ))
    nativeRailPieceBits Marks :=
  let shore := fun {A : Type} (E : BitEncoding A) => if right then projectSecond E E else projectFirst E E
  let name := (shore Ns).comp (projectFirst Addr _)
  let row := (shore M).comp ((projectSecond G _).comp (projectSecond Addr _))
  (zipFramedListsWithDefault N Ns []).comp (name.fanout row)

/-- With one mark word per address, the mark address rows are the zip of the addresses and the
    words. -/
theorem markAddresses_eq_zip (addresses : List ℕ) (words : MarkRows)
    (oneWordPerAddress : addresses.length = words.length) :
    markAddresses addresses words = addresses.zip words :=
  zipFramedListsWithDefault_eq_zip_of_length_eq N Ns [] addresses words oneWordPerAddress

end NativeRailPiece

namespace NativeRailPlacement

/-- The graph code of a layout. -/
def graph (layout : NativeRailPlacement) : GraphCode :=
  ⟨layout.1.1,layout.1.2,layout.2.flatMap NativeRailPiece.edgeRows⟩

/-- The mark rows of a shore of a layout. -/
def markRows (layout : NativeRailPlacement) (right : Bool) : List (ℕ × List ℕ) :=
  layout.2.flatMap fun piece =>
    if right then NativeRailPiece.markAddresses piece.1.2 piece.2.2.2
    else NativeRailPiece.markAddresses piece.1.1 piece.2.2.1

/-- The joined word at one vertex is the concatenation of all
addressed occurrences, in their original piece and row order. -/
def marksAt (layout : NativeRailPlacement) (right : Bool) (v : ℕ) : List ℕ :=
  ((layout.markRows right).filter (fun row => row.1 == v)).flatMap Prod.snd

/-- All marks of a shore of a layout. -/
def allMarks (layout : NativeRailPlacement) (right : Bool) : MarkRows :=
  (List.range (if right then layout.1.2 else layout.1.1)).map (layout.marksAt right)

abbrev NativeRailRows.D := prodBitEncoding U_nativeRailRows U_nativeRailRows
abbrev Pieces := listBitEncoding nativeRailPieceBits
abbrev NativeRailRows.I := nativeRailPlacementBits
open NativeRailRows

def collect_nativeRailRows {A : Type} (encoding : BitEncoding A)
    (table : Program NativeRailPiece (List A) nativeRailPieceBits (listBitEncoding encoding)) :
    Program NativeRailPlacement (List A) I (listBitEncoding encoding) :=
  (flattenFramedList encoding).comp ((mapFramedList table).comp (projectSecond D Pieces))

theorem collect_run {A : Type} (encoding : BitEncoding A)
    (table : Program NativeRailPiece (List A) nativeRailPieceBits (listBitEncoding encoding))
    (layout : NativeRailPlacement) :
    (collect_nativeRailRows encoding table).run layout = layout.2.flatMap table.run := by
  simp [collect_nativeRailRows,List.flatMap]

/-- The physically declared output edge list, with shore counts
paid by the unary placement header. -/
def graphProgram : Program NativeRailPlacement GraphCode I graphNumericEncoding := by
  let header := projectFirst D Pieces
  let left := (projectFirst U_nativeRailRows U_nativeRailRows).comp header
  let right := (projectSecond U_nativeRailRows U_nativeRailRows).comp header
  let raw := left.fanout (right.fanout (collect_nativeRailRows Edge NativeRailPiece.edgeRowsProgram))
  exact Program.ofPolytime _ _ graph (SymPlGH.Complexity.PolytimeComputable.transport_encoding
    (inputMap := id) (function := graph) (fun _ => rfl)
    (fun layout => by
      change (prodBitEncoding U_nativeRailRows (prodBitEncoding U_nativeRailRows Edges)).encode
        (layout.1.1,layout.1.2,(collect_nativeRailRows Edge NativeRailPiece.edgeRowsProgram).run layout) = _
      rw [collect_run]
      rfl) raw.polytime)

/-- The graph program returns the graph of a rail placement. -/
@[simp] theorem graphProgram_run (layout : NativeRailPlacement) : graphProgram.run layout = layout.graph := rfl

def marksAtAddress : Program (List (ℕ × List ℕ) × ℕ) (List ℕ)
    (prodBitEncoding Marks N) Ns := by
  let B := prodBitEncoding Marks N
  let test := equal.comp (((projectFirst N Ns).comp (projectSecond B Mark)).fanout
    ((projectSecond Marks N).comp (projectFirst B Mark)))
  let selected := retainedFramedFilter B Mark (projectFirst Marks N) test
  exact (flattenFramedList N).comp ((mapFramedList (projectSecond N Ns)).comp selected)

private theorem marksAtAddress_run (rows : List (ℕ × List ℕ)) (v : ℕ) :
    marksAtAddress.run (rows,v) = (rows.filter (fun row => row.1 == v)).flatMap Prod.snd := by
  simp only [marksAtAddress,Program.comp_run,retainedFramedFilter_run,mapFramedList_run,flattenFramedList_run,
    equal_run,Program.fanout_run,projectFirst_run,projectSecond_run,List.flatMap]
  rw [show (fun row : ℕ × List ℕ => decide (row.1 = v)) = fun row => row.1 == v from by
    funext row
    by_cases same : row.1 = v <;> simp [same]]
  rfl

/-- Print one mark row for every declared vertex, even if the word
at that vertex is empty. -/
def allMarksProgram (right : Bool) : Program NativeRailPlacement MarkRows I M :=
  let header := projectFirst D Pieces
  let count := (if right then projectSecond U_nativeRailRows U_nativeRailRows else projectFirst U_nativeRailRows U_nativeRailRows).comp header
  (retainedWordRow marksAtAddress).comp
    ((collect_nativeRailRows Mark (NativeRailPiece.markAddressProgram right)).fanout (unaryRange.comp count))

/-- The marks program returns all marks of a rail placement on the given side. -/
@[simp] theorem allMarksProgram_run (layout : NativeRailPlacement) (right : Bool) :
    (allMarksProgram right).run layout = layout.allMarks right := by
  simp only [allMarksProgram,Program.comp_run,Program.fanout_run,collect_run,retainedWordRow_run,
    unaryRange_run,marksAtAddress_run,allMarks]
  cases right <;> rfl

end NativeRailPlacement
end SymPlGH.TwoSorted
