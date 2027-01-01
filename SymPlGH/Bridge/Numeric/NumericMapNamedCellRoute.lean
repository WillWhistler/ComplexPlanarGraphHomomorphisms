module

public import SymPlGH.Bridge.Numeric.NumericNamedCellRoute
public import SymPlGH.Bridge.Numeric.NumericMapFaceCrossingIndexedProgram
public import SymPlGH.Bridge.Numeric.NumericMapReachabilityQueryProgram

/-!
# Read each crossing in a computed route on the original map

The permission column marks directed darts of the actual map.
The route retains the original oriented crossings, starts and ends
at the selected original faces, and visits each face at most once.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Bridge

open SymPlGH.Algorithm.Pfaffian SymPlGH.Complexity.Structured SymPlGH.Source

abbrev N_numericMapNamedCellRoute := natBitEncoding
abbrev B_numericMapNamedCellRoute := boolBitEncoding
abbrev Numerals := listBitEncoding N_numericMapNamedCellRoute
abbrev NumericMapNamedCellRoute.Maps := prodBitEncoding Numerals Numerals
open NumericMapNamedCellRoute
abbrev NumericMapNamedCellRoute.Bits := listBitEncoding B_numericMapNamedCellRoute
abbrev NumericMapNamedCellRoute.Row := prodBitEncoding N_numericMapNamedCellRoute (prodBitEncoding N_numericMapNamedCellRoute N_numericMapNamedCellRoute)
abbrev NumericMapNamedCellRoute.Rows := listBitEncoding Row
abbrev BoundaryInput := prodBitEncoding Maps Bits
abbrev NumericMapNamedCellRoute.Input := prodBitEncoding BoundaryInput (prodBitEncoding N_numericMapNamedCellRoute N_numericMapNamedCellRoute)

def allowedBoundaryProgram : Program (List Bool × NamedCellBoundary) Bool
    (prodBitEncoding Bits Row) B_numericMapNamedCellRoute := by
  let marks := projectFirst Bits Row
  let address := (projectFirst N_numericMapNamedCellRoute (prodBitEncoding N_numericMapNamedCellRoute N_numericMapNamedCellRoute)).comp (projectSecond Bits Row)
  exact (selectFramedListGetD B_numericMapNamedCellRoute false).comp (address.fanout marks)

@[simp] theorem allowedBoundaryProgram_run (marks : List Bool) (row : NamedCellBoundary) :
    allowedBoundaryProgram.run (marks,row) = marks[row.1]?.getD false := by
  simp [allowedBoundaryProgram]

/-- Keep the oriented boundary rows permitted by the actual dart column. -/
def allowedMapBoundaryRowsProgram : Program ((List ℕ × List ℕ) × List Bool) (List NamedCellBoundary)
    BoundaryInput Rows := by
  let all := numericMapFaceCrossingIndexedProgram.comp (projectFirst Maps Bits)
  let keep := allowedBoundaryProgram.comp ((projectSecond Maps Bits).parallel (Program.identity Row))
  exact retainedFramedFilter BoundaryInput Row all keep

/-- Find an ordered route using only permitted crossings of the original
map. The two input addresses name original faces. -/
def namedMapCellRouteProgram :
    Program (((List ℕ × List ℕ) × List Bool) × (ℕ × ℕ)) NamedCellRouteState Input
      (prodBitEncoding N_numericMapNamedCellRoute Rows) := by
  let boundaries := projectFirst BoundaryInput (prodBitEncoding N_numericMapNamedCellRoute N_numericMapNamedCellRoute)
  let locations := projectSecond BoundaryInput (prodBitEncoding N_numericMapNamedCellRoute N_numericMapNamedCellRoute)
  let rotation := (projectFirst Numerals Numerals).comp ((projectFirst Maps Bits).comp boundaries)
  let markers := numericMapReachMarkersProgram.comp rotation
  let allowed := allowedMapBoundaryRowsProgram.comp boundaries
  let first := (projectFirst N_numericMapNamedCellRoute N_numericMapNamedCellRoute).comp locations
  let last := (projectSecond N_numericMapNamedCellRoute N_numericMapNamedCellRoute).comp locations
  exact namedCellRouteProgram.comp (((allowed.fanout markers).fanout first).fanout last)

variable (code : MapCode) (well : code.WellFormed) (allow : Fin code.dartCount → Bool)

private abbrev tables := (numericSuccessorTable code.rotation,numericSuccessorTable code.pairing)
private abbrev permitted := allowedMapBoundaryRowsProgram.run (tables code,List.ofFn allow)

/-- An actual directed adjacency allowed by the printed dart marks. -/
def PermittedFaceStep (source target : NumericFace code) : Prop :=
  ∃ dart : Fin code.dartCount, allow dart = true ∧ numericFaceBefore code well dart = source ∧
    numericFaceAfter code well dart = target

end SymPlGH.Bridge
