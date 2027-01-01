module

public import SymPlGH.Problem.Numbered.NumberedRationalChordCensus
public import SymPlGH.Bridge.Numeric.NumericNamedCellRoute

/-!
# Route through the computed cells of an original chord window

The two side labels of each original chord determine a pair of
directed adjacencies. A permission row decides which original
crossings may be used.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source

open SymPlGH.Bridge SymPlGH.Complexity.Structured

abbrev N_numberedRationalChordRoute := natBitEncoding
abbrev NumberedRationalChordRoute.Chord := rationalSweptSegmentEncoding
open NumberedRationalChordRoute
abbrev NumberedRationalChordRoute.Chords := listBitEncoding Chord
abbrev B_numberedRationalChordRoute := boolBitEncoding
abbrev NumberedRationalChordRoute.Label := listBitEncoding B_numberedRationalChordRoute
abbrev NumberedRationalChordRoute.Census := listBitEncoding Label
abbrev NumberedRationalChordRoute.Flanks := prodBitEncoding Label Label
abbrev Edges_numberedRationalChordRoute := prodBitEncoding N_numberedRationalChordRoute N_numberedRationalChordRoute
abbrev Row_numberedRationalChordRoute := prodBitEncoding N_numberedRationalChordRoute Edges_numberedRationalChordRoute
abbrev Rows_numberedRationalChordRoute := listBitEncoding Row_numberedRationalChordRoute
private abbrev Markers := listBitEncoding unitBitEncoding
abbrev NumberedRationalChordRoute.Flags := listBitEncoding B_numberedRationalChordRoute
abbrev NumberedRationalChordRoute.Window := prodBitEncoding Chords Flags
abbrev RouteInput := prodBitEncoding Window Edges_numberedRationalChordRoute
abbrev NumberedRationalChordRoute.Client := prodBitEncoding Census (prodBitEncoding N_numberedRationalChordRoute Flanks)

def numberedChordCrossings (census : List (List Bool)) (i : ℕ) (pair : List Bool × List Bool) :
    List NamedCellBoundary :=
  let a := census.idxOf pair.1
  let b := census.idxOf pair.2
  [(i,a,b),(i,b,a)]

def numberedChordCrossingClient : Program (List (List Bool) × (ℕ × (List Bool × List Bool)))
    (List NamedCellBoundary) Client Rows_numberedRationalChordRoute := by
  let census := projectFirst Census (prodBitEncoding N_numberedRationalChordRoute Flanks)
  let data := projectSecond Census (prodBitEncoding N_numberedRationalChordRoute Flanks)
  let index := (projectFirst N_numberedRationalChordRoute Flanks).comp data
  let flanks := (projectSecond N_numberedRationalChordRoute Flanks).comp data
  let atSide (read : Program _ (List Bool) Flanks Label) :=
    (firstIndexFramedList Label).comp ((read.comp flanks).fanout census)
  let first := atSide (projectFirst Label Label)
  let last := atSide (projectSecond Label Label)
  exact listFixedPrograms Client Row_numberedRationalChordRoute [index.fanout (first.fanout last),index.fanout (last.fanout first)]

@[simp] theorem numberedChordCrossingClient_run (census : List (List Bool)) (i : ℕ)
    (pair : List Bool × List Bool) :
    numberedChordCrossingClient.run (census,i,pair) = numberedChordCrossings census i pair := by
  simp [numberedChordCrossingClient,numberedChordCrossings]

def chordCrossingPermittedClient : Program ((List RationalSweptSegment × List Bool) × NamedCellBoundary)
    Bool (prodBitEncoding Window Row_numberedRationalChordRoute) B_numberedRationalChordRoute :=
  (selectFramedListGetD B_numberedRationalChordRoute false).comp (((projectFirst N_numberedRationalChordRoute Edges_numberedRationalChordRoute).comp (projectSecond Window Row_numberedRationalChordRoute)).fanout
    ((projectSecond Chords Flags).comp (projectFirst Window Row_numberedRationalChordRoute)))

/-- The program that computes the named cell boundaries of a rational chord window from its chords
    and flags. -/
def rationalChordBoundaryRowsProgram : Program (List RationalSweptSegment × List Bool)
    (List NamedCellBoundary) Window Rows_numberedRationalChordRoute := by
  let chords := projectFirst Chords Flags
  let census := rationalChordCellCensusProgram.comp chords
  let pairs := rationalChordContactLabelsProgram.comp chords
  let crossed := (indexedRetainedWordRow numberedChordCrossingClient).comp (census.fanout pairs)
  let all := (flattenFramedList Row_numberedRationalChordRoute).comp crossed
  exact retainedFramedFilter Window Row_numberedRationalChordRoute all chordCrossingPermittedClient

/-- Use the finite row printed from the exact chord chart and the
physical traversal permissions. -/
def rationalChordWindowRouteProgram : Program ((List RationalSweptSegment × List Bool) × (ℕ × ℕ))
    NamedCellRouteState RouteInput (prodBitEncoding N_numberedRationalChordRoute Rows_numberedRationalChordRoute) := by
  let context := projectFirst Window Edges_numberedRationalChordRoute
  let ends := projectSecond Window Edges_numberedRationalChordRoute
  let rows := rationalChordBoundaryRowsProgram.comp context
  let census := rationalChordCellCensusProgram.comp ((projectFirst Chords Flags).comp context)
  let markers := (mapFramedList (constant Label unitBitEncoding ())).comp census
  let start := (projectFirst N_numberedRationalChordRoute N_numberedRationalChordRoute).comp ends
  let target := (projectSecond N_numberedRationalChordRoute N_numberedRationalChordRoute).comp ends
  exact namedCellRouteProgram.comp (((rows.fanout markers).fanout start).fanout target)

end SymPlGH.Source
