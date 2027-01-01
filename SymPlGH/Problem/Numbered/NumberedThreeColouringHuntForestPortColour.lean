module

public import SymPlGH.Problem.Numbered.NumberedThreeColouringHuntForestColourSplit
public import SymPlGH.Problem.Numbered.NumberedThreeColouringHuntSignalSitesProgram
public import SymPlGH.Problem.Numbered.NumberedThreeColouringHuntSignalJoinFoldProgram

/-!
# Fixed-carrier Hunt corner equalities read literal signal ports

The source-paid join program prints predecessor corners in the initial
forest. Proper forest colourings are constant around each vertex, so
equality of selected corner colours is exactly equality of the stated
W/N/E/S terminal colours. The first theorem is independent of the
south/east/diagonal schedule and can be reused for every join family.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Source
open NumberedThreeColouringHuntCellTablesProgram
open NumberedThreeColouringHalfMatrixSchedule
open NumberedThreeColouringPhysicalSignalJoinFoldProgram

/-- Both endpoints of a checked south/east request name real
lower-triangular Hunt cells. The site module proves this internally;
we expose it here for the boundary-family semantics. -/
alias graphHuntSignalRequest_validCells := SymPlGH.Problem.NumberedThreeColouringHuntCellTablesProgram.graphHuntSignalRequest_cells_mem

/-- Corner colours agree exactly when port colours agree. -/
theorem huntForest_cornerEquality_iff_portEquality
    (requests : List ((ℕ × ℕ) × Bool))
    (first second : Fin requests.length)
    (firstSide secondSide : Fin 4)
    (colour : Fin (huntCellForestCode requests).dartCount → Fin 3)
    (hproper : ProperThreeColouring
      (huntCellForestCode requests) colour) :
    colour (huntCellForestCorner requests first firstSide) =
        colour (huntCellForestCorner requests second secondSide) ↔
      colour (huntCellForestPort requests first firstSide) =
        colour (huntCellForestPort requests second secondSide) := by
  have hfirst := hproper.1
    (huntCellForestCorner requests first firstSide)
  have hsecond := hproper.1
    (huntCellForestCorner requests second secondSide)
  rw [huntCellForestCorner_target] at hfirst hsecond
  constructor
  · intro heq
    calc
      colour (huntCellForestPort requests first firstSide) =
          colour (huntCellForestCorner requests first firstSide) := hfirst
      _ = colour (huntCellForestCorner requests second secondSide) := heq
      _ = colour (huntCellForestPort requests second secondSide) :=
        hsecond.symm
  · intro heq
    calc
      colour (huntCellForestCorner requests first firstSide) =
          colour (huntCellForestPort requests first firstSide) := hfirst.symm
      _ = colour (huntCellForestPort requests second secondSide) := heq
      _ = colour (huntCellForestCorner requests second secondSide) := hsecond

/-- The numeric site printed for a checked source request has the
same proper-colouring equality as its two literal forest ports. Cell
validity is explicit so this theorem also applies to new diagonal
request families without changing the south/east writer. -/
theorem graphHuntSignalSite_colour_iff_ports
    (graph : NumberedThreeColouringGraph)
    (request : NumberedThreeColouringPhysicalSignalJoinFoldProgram.SignalRequest)
    (hfirst : request.2.1 ∈
      NumberedThreeColouringHalfMatrixSchedule.halfMatrixCells
        graph.vertexCount)
    (hsecond : request.2.2 ∈
      NumberedThreeColouringHalfMatrixSchedule.halfMatrixCells
        graph.vertexCount)
    (colour : Fin (huntCellForestCode
      (NumberedThreeColouringHalfMatrixSchedule.graphHalfMatrixScheduleProgram.run
        graph)).dartCount → Fin 3) :
    let requests :=
      NumberedThreeColouringHalfMatrixSchedule.graphHalfMatrixScheduleProgram.run
        graph
    let first := graphHuntCellFin graph request.2.1 hfirst
    let second := graphHuntCellFin graph request.2.2 hsecond
    let site := graphHuntSignalSite graph request
    ∀ (left : Fin (huntCellForestCode requests).dartCount)
      (right : Fin (huntCellForestCode requests).dartCount),
      left.val = site.1 → right.val = site.2 →
      ProperThreeColouring (huntCellForestCode requests) colour →
      (colour left = colour right ↔
        colour (huntCellForestPort requests first
          (if request.1 then 3 else 2)) =
          colour (huntCellForestPort requests second
            (if request.1 then 1 else 0))) := by
  intro requests first second site left right hleft hright hproper
  have hsites := graphHuntSignalSite_eq_forestCorners
    graph request hfirst hsecond
  change site =
      ((huntCellForestCorner requests first
        (if request.1 then 3 else 2)).val,
       (huntCellForestCorner requests second
        (if request.1 then 1 else 0)).val) at hsites
  have hleftCorner : left =
      huntCellForestCorner requests first
        (if request.1 then 3 else 2) := by
    apply Fin.ext
    exact hleft.trans (congrArg Prod.fst hsites)
  have hrightCorner : right =
      huntCellForestCorner requests second
        (if request.1 then 1 else 0) := by
    apply Fin.ext
    exact hright.trans (congrArg Prod.snd hsites)
  rw [hleftCorner, hrightCorner]
  exact huntForest_cornerEquality_iff_portEquality
    requests first second
      (if request.1 then 3 else 2)
      (if request.1 then 1 else 0) colour hproper

/-- The south/east adjacency predicate on the exact independent cell
colourings. The first side is E or S; the second is W or N. -/
def HuntSouthEastBoundaryEqualities
    (graph : NumberedThreeColouringGraph)
    (family : ProperCellTables
      (huntCellBlockCodes
        (graphHalfMatrixScheduleProgram.run graph))) : Prop :=
  ∀ request (hrequest : request ∈ graphSignalRequests graph),
    let valid := graphHuntSignalRequest_validCells graph request hrequest
    let first := graphHuntCellFin graph request.2.1 valid.1
    let second := graphHuntCellFin graph request.2.2 valid.2
    family.huntBoundary
        (graphHalfMatrixScheduleProgram.run graph) first
        (if request.1 then 3 else 2) =
      family.huntBoundary
        (graphHalfMatrixScheduleProgram.run graph) second
        (if request.1 then 1 else 0)

end SymPlGH.Problem
