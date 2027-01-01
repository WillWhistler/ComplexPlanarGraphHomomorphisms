module

public import SymPlGH.Problem.Rational.RationalChordRouteRealization

/-!
# Read signed word handles on the computed chord route

Each original chord carries its word address and the direction
for crossing from its negative flank. A visited cell supplies
the flank actually entered, including at a reversed crossing.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Bridge SymPlGH.Complexity.Structured

abbrev N_rationalVacuumRoute := natBitEncoding
abbrev B_rationalVacuumRoute := boolBitEncoding
abbrev Point_rationalVacuumRoute := prodBitEncoding ratBitEncoding ratBitEncoding
abbrev RationalVacuumRoute.Ends := prodBitEncoding Point_rationalVacuumRoute Point_rationalVacuumRoute
open RationalVacuumRoute
abbrev Chord_rationalVacuumRoute := rationalSweptSegmentEncoding
private abbrev Chords := listBitEncoding Chord_rationalVacuumRoute
abbrev Flags_rationalVacuumRoute := listBitEncoding B_rationalVacuumRoute
abbrev Label_rationalVacuumRoute := listBitEncoding B_rationalVacuumRoute
abbrev Census_rationalVacuumRoute := listBitEncoding Label_rationalVacuumRoute
abbrev RationalVacuumRoute.Visit := prodBitEncoding N_rationalVacuumRoute (prodBitEncoding N_rationalVacuumRoute N_rationalVacuumRoute)
private abbrev State := prodBitEncoding N_rationalVacuumRoute (listBitEncoding Visit)
abbrev RationalVacuumRoute.Handle := prodBitEncoding N_rationalVacuumRoute B_rationalVacuumRoute
abbrev Path_rationalVacuumRoute := listBitEncoding Handle
abbrev RationalVacuumRoute.Marks := listBitEncoding (prodBitEncoding Chord_rationalVacuumRoute Handle)
abbrev Window_rationalVacuumRoute := prodBitEncoding Marks Flags_rationalVacuumRoute
abbrev Table_rationalVacuumRoute := prodBitEncoding Path_rationalVacuumRoute Census_rationalVacuumRoute

/-- Original directed chord handles, crossing permissions, and
the two endpoints of the measured route. -/
abbrev RationalVacuumRouteInput :=
  (List (RationalSweptSegment × (ℕ × Bool)) × List Bool) × (RationalPlanePoint × RationalPlanePoint)

/-- The bit encoding of `RationalVacuumRouteInput`, as pairs of `Window` and `Ends`. -/
abbrev rationalVacuumRouteInputBits : BitEncoding RationalVacuumRouteInput := prodBitEncoding Window_rationalVacuumRoute Ends

def signedRouteHandleProgram :
    Program ((List (ℕ × Bool) × List (List Bool)) × NamedCellBoundary) (ℕ × Bool)
      (prodBitEncoding Table_rationalVacuumRoute Visit) Handle := by
  let row := projectSecond Table_rationalVacuumRoute Visit
  let index := (projectFirst N_rationalVacuumRoute (prodBitEncoding N_rationalVacuumRoute N_rationalVacuumRoute)).comp row
  let before := (projectFirst N_rationalVacuumRoute N_rationalVacuumRoute).comp ((projectSecond N_rationalVacuumRoute (prodBitEncoding N_rationalVacuumRoute N_rationalVacuumRoute)).comp row)
  let table := projectFirst Table_rationalVacuumRoute Visit
  let handles := (projectFirst Path_rationalVacuumRoute Census_rationalVacuumRoute).comp table
  let census := (projectSecond Path_rationalVacuumRoute Census_rationalVacuumRoute).comp table
  let handle := (selectFramedListGetD Handle (0,false)).comp (index.fanout handles)
  let cell := (selectFramedListGetD Label_rationalVacuumRoute []).comp (before.fanout census)
  let flank := (selectFramedListGetD B_rationalVacuumRoute false).comp (index.fanout cell)
  let flip := ofFiniteDomain (prodBitEncoding B_rationalVacuumRoute B_rationalVacuumRoute) B_rationalVacuumRoute (fun p : Bool × Bool => p.1.xor p.2)
  exact ((projectFirst N_rationalVacuumRoute B_rationalVacuumRoute).comp handle).fanout
    (flip.comp (((projectSecond N_rationalVacuumRoute B_rationalVacuumRoute).comp handle).fanout flank))

attribute [local irreducible] rationalChordGateRouteProgram rationalChordCellNumberProgram
  rationalChordCellCensusProgram signedRouteHandleProgram

/-- Route on the measured cells and read the original oriented
words in the resulting order. An unreached source returns none. -/
def rationalVacuumRouteProgram :
    Program RationalVacuumRouteInput (Option (List (ℕ × Bool))) rationalVacuumRouteInputBits (optionBitEncoding Path_rationalVacuumRoute) := by
  let window := projectFirst Window_rationalVacuumRoute Ends
  let ends := projectSecond Window_rationalVacuumRoute Ends
  let marks := (projectFirst Marks Flags_rationalVacuumRoute).comp window
  let chords := (mapFramedList (projectFirst Chord_rationalVacuumRoute Handle)).comp marks
  let handles := (mapFramedList (projectSecond Chord_rationalVacuumRoute Handle)).comp marks
  let allow := (projectSecond Marks Flags_rationalVacuumRoute).comp window
  let chart := chords.fanout allow
  let visits := rationalChordGateRouteProgram.comp (chart.fanout ends)
  let source := rationalChordCellNumberProgram.comp (((projectFirst Point_rationalVacuumRoute Point_rationalVacuumRoute).comp ends).fanout chords)
  let reached := equal.comp (((projectFirst N_rationalVacuumRoute (listBitEncoding Visit)).comp visits).fanout source)
  let table := handles.fanout (rationalChordCellCensusProgram.comp chords)
  let route := (retainedWordRow signedRouteHandleProgram).comp
    (table.fanout ((projectSecond N_rationalVacuumRoute (listBitEncoding Visit)).comp visits))
  exact (selectByBool (optionBitEncoding Path_rationalVacuumRoute)).comp (reached.fanout
    (((optionSome Path_rationalVacuumRoute).comp route).fanout (constant rationalVacuumRouteInputBits (optionBitEncoding Path_rationalVacuumRoute) none)))

end SymPlGH.Record
