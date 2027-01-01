module

public import SymPlGH.Problem.Numbered.NumberedThreeColouringHuntCellForestPorts
public import SymPlGH.Problem.Numbered.NumberedThreeColouringHuntCellOffsetsProgram
public import SymPlGH.Problem.Numbered.NumberedThreeColouringPhysicalSignalJoinFoldProgram
public import SymPlGH.Problem.Numbered.NumberedThreeColouringSouthColumnIndex
public import SymPlGH.Complexity.Structured.FramedListFirstIndex
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.Finite
public import SymPlGH.Complexity.Structured.Natural
public import Mathlib.Tactic

/-!
# Source-paid intercell corner requests for the Hunt forest

The lower-triangular graph schedule contains one 64- or 66-dart Hunt
cell per position. This program prints all south corner pairs, then
all east corner pairs, translating through the *variable* block
offsets. It constructs a numeric join request table only; no
whole-grid face or planarity certificate is asserted here.
-/

@[expose] public section

namespace SymPlGH.Problem.NumberedThreeColouringHuntCellTablesProgram

open SymPlGH.Problem
open SymPlGH.Complexity.Structured
open NumberedThreeColouringHalfMatrixSchedule
open NumberedThreeColouringPhysicalSignalJoinFoldProgram

set_option maxRecDepth 8192

abbrev N_numberedThreeColouringHuntSignalSitesProgram := natBitEncoding
abbrev Cell_numberedThreeColouringHuntSignalSitesProgram := prodBitEncoding N_numberedThreeColouringHuntSignalSitesProgram N_numberedThreeColouringHuntSignalSitesProgram
abbrev Mark_numberedThreeColouringHuntSignalSitesProgram := prodBitEncoding Cell_numberedThreeColouringHuntSignalSitesProgram boolBitEncoding
private abbrev Marks := listBitEncoding Mark_numberedThreeColouringHuntSignalSitesProgram
abbrev Join_numberedThreeColouringHuntSignalSitesProgram := prodBitEncoding Cell_numberedThreeColouringHuntSignalSitesProgram Cell_numberedThreeColouringHuntSignalSitesProgram
abbrev Request_numberedThreeColouringHuntSignalSitesProgram := prodBitEncoding boolBitEncoding Join_numberedThreeColouringHuntSignalSitesProgram
private abbrev Requests := listBitEncoding Request_numberedThreeColouringHuntSignalSitesProgram
abbrev Sites_numberedThreeColouringHuntSignalSitesProgram := prodBitEncoding N_numberedThreeColouringHuntSignalSitesProgram N_numberedThreeColouringHuntSignalSitesProgram
abbrev SiteList_numberedThreeColouringHuntSignalSitesProgram := listBitEncoding Sites_numberedThreeColouringHuntSignalSitesProgram
noncomputable abbrev Graph_numberedThreeColouringHuntSignalSitesProgram := numberedThreeColouringBitEncoding
noncomputable abbrev GraphCell := prodBitEncoding Graph_numberedThreeColouringHuntSignalSitesProgram Cell_numberedThreeColouringHuntSignalSitesProgram
noncomputable abbrev GraphRequest_numberedThreeColouringHuntSignalSitesProgram := prodBitEncoding Graph_numberedThreeColouringHuntSignalSitesProgram Request_numberedThreeColouringHuntSignalSitesProgram

/-- The canonical physical schedule index for a cell coordinate; an
absent coordinate returns the schedule length. -/
noncomputable def graphHuntCellIndex
    (graph : NumberedThreeColouringGraph)
    (cell : ℕ × ℕ) : ℕ :=
  ((graphHalfMatrixScheduleProgram.run graph).map Prod.fst).idxOf cell

/-- The polynomial-time program sending `(graph, cell)` to `graphHuntCellIndex graph cell`. -/
noncomputable def graphHuntCellIndexProgram :
    Program (NumberedThreeColouringGraph × (ℕ × ℕ)) ℕ
      GraphCell N_numberedThreeColouringHuntSignalSitesProgram := by
  let graph := projectFirst Graph_numberedThreeColouringHuntSignalSitesProgram Cell_numberedThreeColouringHuntSignalSitesProgram
  let cell := projectSecond Graph_numberedThreeColouringHuntSignalSitesProgram Cell_numberedThreeColouringHuntSignalSitesProgram
  let requests := graphHalfMatrixScheduleProgram.comp graph
  let coordinates :=
    (mapFramedList (projectFirst Cell_numberedThreeColouringHuntSignalSitesProgram boolBitEncoding)).comp requests
  exact (firstIndexFramedList Cell_numberedThreeColouringHuntSignalSitesProgram).comp (cell.fanout coordinates)

/-- Running `graphHuntCellIndexProgram` on `(graph, cell)` returns `graphHuntCellIndex graph cell`. -/
@[simp] theorem graphHuntCellIndexProgram_run
    (graph : NumberedThreeColouringGraph)
    (cell : ℕ × ℕ) :
    graphHuntCellIndexProgram.run (graph, cell) =
      graphHuntCellIndex graph cell := by
  have hkey : (projectFirst Cell_numberedThreeColouringHuntSignalSitesProgram boolBitEncoding).run =
      (Prod.fst : ((ℕ × ℕ) × Bool) → (ℕ × ℕ)) := rfl
  simp [graphHuntCellIndexProgram, graphHuntCellIndex, hkey]

/-- The exact start of a marked or unmarked cell in the forest. -/
noncomputable def graphHuntCellOffset
    (graph : NumberedThreeColouringGraph)
    (cell : ℕ × ℕ) : ℕ :=
  huntCellBlockOffset
    (graphHalfMatrixScheduleProgram.run graph)
    (graphHuntCellIndex graph cell)

/-- The polynomial-time program sending `(graph, cell)` to `graphHuntCellOffset graph cell`. -/
noncomputable def graphHuntCellOffsetProgram :
    Program (NumberedThreeColouringGraph × (ℕ × ℕ)) ℕ
      GraphCell N_numberedThreeColouringHuntSignalSitesProgram := by
  let graph := projectFirst Graph_numberedThreeColouringHuntSignalSitesProgram Cell_numberedThreeColouringHuntSignalSitesProgram
  let requests := graphHalfMatrixScheduleProgram.comp graph
  exact huntCellBlockOffsetProgram.comp
    (graphHuntCellIndexProgram.fanout requests)

/-- Running `graphHuntCellOffsetProgram` on `(graph, cell)` returns `graphHuntCellOffset graph
    cell`. -/
@[simp] theorem graphHuntCellOffsetProgram_run
    (graph : NumberedThreeColouringGraph)
    (cell : ℕ × ℕ) :
    graphHuntCellOffsetProgram.run (graph, cell) =
      graphHuntCellOffset graph cell := rfl

/-- The mark at a coordinate, with false as the harmless default for
an absent coordinate. Valid south/east requests never use it. -/
noncomputable def graphHuntCellMark
    (graph : NumberedThreeColouringGraph)
    (cell : ℕ × ℕ) : Bool :=
  let requests := graphHalfMatrixScheduleProgram.run graph
  (requests[graphHuntCellIndex graph cell]?.getD ((0, 0), false)).2

/-- The polynomial-time program sending `(graph, cell)` to `graphHuntCellMark graph cell`. -/
noncomputable def graphHuntCellMarkProgram :
    Program (NumberedThreeColouringGraph × (ℕ × ℕ)) Bool
      GraphCell boolBitEncoding := by
  let graph := projectFirst Graph_numberedThreeColouringHuntSignalSitesProgram Cell_numberedThreeColouringHuntSignalSitesProgram
  let requests := graphHalfMatrixScheduleProgram.comp graph
  let selected := (selectFramedListGetD Mark_numberedThreeColouringHuntSignalSitesProgram ((0, 0), false)).comp
    (graphHuntCellIndexProgram.fanout requests)
  exact (projectSecond Cell_numberedThreeColouringHuntSignalSitesProgram boolBitEncoding).comp selected

/-- Running `graphHuntCellMarkProgram` on `(graph, cell)` returns `graphHuntCellMark graph cell`. -/
@[simp] theorem graphHuntCellMarkProgram_run
    (graph : NumberedThreeColouringGraph)
    (cell : ℕ × ℕ) :
    graphHuntCellMarkProgram.run (graph, cell) =
      graphHuntCellMark graph cell := rfl

/-- The Hunt cell index of a lower-triangular cell is below the length of the schedule. -/
theorem graphHuntCellIndex_lt
    (graph : NumberedThreeColouringGraph)
    (cell : ℕ × ℕ)
    (hcell : cell ∈ halfMatrixCells graph.vertexCount) :
    graphHuntCellIndex graph cell <
      (graphHalfMatrixScheduleProgram.run graph).length := by
  have hkeys : cell ∈
      (graphHalfMatrixScheduleProgram.run graph).map Prod.fst := by
    rw [graphRequests_coordinates]
    exact hcell
  simpa [graphHuntCellIndex] using
    (List.idxOf_lt_length_iff.mpr hkeys)

/-- The index of a cell of the half matrix. -/
noncomputable def graphHuntCellFin
    (graph : NumberedThreeColouringGraph)
    (cell : ℕ × ℕ)
    (hcell : cell ∈ halfMatrixCells graph.vertexCount) :
    Fin (graphHalfMatrixScheduleProgram.run graph).length :=
  ⟨graphHuntCellIndex graph cell,
    graphHuntCellIndex_lt graph cell hcell⟩

/-- The schedule entry of a lower-triangular cell has that cell as its coordinate. -/
theorem graphHuntCellFin_coordinate
    (graph : NumberedThreeColouringGraph)
    (cell : ℕ × ℕ)
    (hcell : cell ∈ halfMatrixCells graph.vertexCount) :
    ((graphHalfMatrixScheduleProgram.run graph)[(graphHuntCellFin graph cell hcell).val]).1 =
      cell := by
  have hkeys : cell ∈
      (graphHalfMatrixScheduleProgram.run graph).map Prod.fst := by
    rw [graphRequests_coordinates]
    exact hcell
  have hget := List.getElem_idxOf
    (List.idxOf_lt_length_iff.mpr hkeys)
  simpa only [graphHuntCellFin, graphHuntCellIndex,
    List.getElem_map] using hget

/-- The mark of a hunt cell is the mark stored at that cell's position in the half-matrix schedule. -/
theorem graphHuntCellMark_eq_get
    (graph : NumberedThreeColouringGraph)
    (cell : ℕ × ℕ)
    (hcell : cell ∈ halfMatrixCells graph.vertexCount) :
    graphHuntCellMark graph cell =
      ((graphHalfMatrixScheduleProgram.run graph)[(graphHuntCellFin graph cell hcell).val]).2 := by
  have hi := graphHuntCellIndex_lt graph cell hcell
  change ((graphHalfMatrixScheduleProgram.run graph)[graphHuntCellIndex graph cell]?.getD
      ((0, 0), false)).2 =
    ((graphHalfMatrixScheduleProgram.run graph)[graphHuntCellIndex graph cell]).2
  rw [List.getElem?_eq_getElem hi]
  rfl

/-- South joins the lower port to the upper port. East joins the
right port to the left port. The marked cell only changes the
predecessor of its north signal port. -/
def huntSignalLocalCorners
    (south markedTarget : Bool) : ℕ × ℕ :=
  if south then (26, if markedTarget then 65 else 6)
  else (20, 4)

/-- The local corners of a signal join are the typed local corners on the appropriate sides of the
    source and target cells. -/
theorem huntSignalLocalCorners_typed
    (south markedSource markedTarget : Bool) :
    (huntSignalLocalCorners south markedTarget).1 =
      (huntCellLocalCorner markedSource
        (if south then 3 else 2)).val ∧
    (huntSignalLocalCorners south markedTarget).2 =
      (huntCellLocalCorner markedTarget
        (if south then 1 else 0)).val := by
  cases south <;> cases markedSource <;> cases markedTarget <;> decide

noncomputable def huntSignalLocalCornersProgram :
    Program (Bool × Bool) (ℕ × ℕ)
      (prodBitEncoding boolBitEncoding boolBitEncoding) Sites_numberedThreeColouringHuntSignalSitesProgram :=
  ofFiniteDomain
    (prodBitEncoding boolBitEncoding boolBitEncoding)
    Sites_numberedThreeColouringHuntSignalSitesProgram (fun input => huntSignalLocalCorners input.1 input.2)

/-- A single checked coordinate request becomes two literal forest
dart numbers, before any vertex-corner join is performed. -/
noncomputable def graphHuntSignalSite
    (graph : NumberedThreeColouringGraph)
    (request : SignalRequest) : ℕ × ℕ :=
  let corners := huntSignalLocalCorners request.1
    (graphHuntCellMark graph request.2.2)
  (graphHuntCellOffset graph request.2.1 + corners.1,
   graphHuntCellOffset graph request.2.2 + corners.2)

noncomputable def graphHuntSignalSiteProgram :
    Program (NumberedThreeColouringGraph × SignalRequest)
      (ℕ × ℕ) GraphRequest_numberedThreeColouringHuntSignalSitesProgram Sites_numberedThreeColouringHuntSignalSitesProgram := by
  let graph := projectFirst Graph_numberedThreeColouringHuntSignalSitesProgram Request_numberedThreeColouringHuntSignalSitesProgram
  let request := projectSecond Graph_numberedThreeColouringHuntSignalSitesProgram Request_numberedThreeColouringHuntSignalSitesProgram
  let direction := (projectFirst boolBitEncoding Join_numberedThreeColouringHuntSignalSitesProgram).comp request
  let cells := (projectSecond boolBitEncoding Join_numberedThreeColouringHuntSignalSitesProgram).comp request
  let first := (projectFirst Cell_numberedThreeColouringHuntSignalSitesProgram Cell_numberedThreeColouringHuntSignalSitesProgram).comp cells
  let second := (projectSecond Cell_numberedThreeColouringHuntSignalSitesProgram Cell_numberedThreeColouringHuntSignalSitesProgram).comp cells
  let firstOffset := graphHuntCellOffsetProgram.comp
    (graph.fanout first)
  let secondOffset := graphHuntCellOffsetProgram.comp
    (graph.fanout second)
  let targetMark := graphHuntCellMarkProgram.comp
    (graph.fanout second)
  let corners := huntSignalLocalCornersProgram.comp
    (direction.fanout targetMark)
  let firstLocal := (projectFirst N_numberedThreeColouringHuntSignalSitesProgram N_numberedThreeColouringHuntSignalSitesProgram).comp corners
  let secondLocal := (projectSecond N_numberedThreeColouringHuntSignalSitesProgram N_numberedThreeColouringHuntSignalSitesProgram).comp corners
  exact (add.comp (firstOffset.fanout firstLocal)).fanout
    (add.comp (secondOffset.fanout secondLocal))

@[simp] theorem graphHuntSignalSiteProgram_run
    (graph : NumberedThreeColouringGraph)
    (request : SignalRequest) :
    graphHuntSignalSiteProgram.run (graph, request) =
      graphHuntSignalSite graph request := by
  rcases request with ⟨south, ⟨first, second⟩⟩
  simp [graphHuntSignalSiteProgram, graphHuntSignalSite,
    huntSignalLocalCornersProgram]

/-- The two printed numbers are precisely the predecessor corners
selected by the typed variable-size forest. -/
theorem graphHuntSignalSite_eq_forestCorners
    (graph : NumberedThreeColouringGraph)
    (request : SignalRequest)
    (hfirst : request.2.1 ∈ halfMatrixCells graph.vertexCount)
    (hsecond : request.2.2 ∈ halfMatrixCells graph.vertexCount) :
    let requests := graphHalfMatrixScheduleProgram.run graph
    let first := graphHuntCellFin graph request.2.1 hfirst
    let second := graphHuntCellFin graph request.2.2 hsecond
    graphHuntSignalSite graph request =
      ((huntCellForestCorner requests first
          (if request.1 then 3 else 2)).val,
       (huntCellForestCorner requests second
          (if request.1 then 1 else 0)).val) := by
  let requests := graphHalfMatrixScheduleProgram.run graph
  let first := graphHuntCellFin graph request.2.1 hfirst
  let second := graphHuntCellFin graph request.2.2 hsecond
  have hmark : graphHuntCellMark graph request.2.2 =
      requests[second.val].2 :=
    graphHuntCellMark_eq_get graph request.2.2 hsecond
  have hlocal := huntSignalLocalCorners_typed request.1
    requests[first.val].2 requests[second.val].2
  have hfirstLocal :
      (huntSignalLocalCorners request.1
        (graphHuntCellMark graph request.2.2)).1 =
      (huntCellLocalCorner requests[first.val].2
        (if request.1 then 3 else 2)).val := by
    rw [hmark]
    exact hlocal.1
  have hsecondLocal :
      (huntSignalLocalCorners request.1
        (graphHuntCellMark graph request.2.2)).2 =
      (huntCellLocalCorner requests[second.val].2
        (if request.1 then 1 else 0)).val := by
    rw [hmark]
    exact hlocal.2
  simp only [graphHuntSignalSite, graphHuntCellOffset,
    huntCellForestCorner_val]
  exact Prod.ext
    (congrArg (huntCellBlockOffset requests first.val + ·) hfirstLocal)
    (congrArg (huntCellBlockOffset requests second.val + ·) hsecondLocal)

/-- The cells of a signal request are in the grid. -/
theorem graphHuntSignalRequest_cells_mem
    (graph : NumberedThreeColouringGraph)
    (request : SignalRequest)
    (hrequest : request ∈ graphSignalRequests graph) :
    request.2.1 ∈ halfMatrixCells graph.vertexCount ∧
      request.2.2 ∈ halfMatrixCells graph.vertexCount := by
  have hchecked := graphSignalRequests_checked graph request hrequest
  rcases request with ⟨southFlag, ⟨first, second⟩⟩
  cases southFlag
  · simp only [Bool.false_eq_true, ite_false] at hchecked
    obtain ⟨cell, hcell, hpair⟩ :=
      List.mem_map.mp (show (first, second) ∈
        NumberedThreeColouringHalfMatrixGlueSchedule.eastJoins
          graph.vertexCount from hchecked)
    obtain ⟨hvalid, heast⟩ := List.mem_filter.mp hcell
    obtain ⟨_, _⟩ := Prod.mk.inj hpair
    subst first
    subst second
    refine ⟨hvalid,
      (halfMatrixCells_mem_iff graph.vertexCount
        (NumberedThreeColouringHalfMatrixGlueSchedule.east cell).1
        (NumberedThreeColouringHalfMatrixGlueSchedule.east cell).2).mpr ?_⟩
    have hbounds :=
      (halfMatrixCells_mem_iff graph.vertexCount cell.1 cell.2).mp hvalid
    simp [NumberedThreeColouringHalfMatrixGlueSchedule.east] at heast ⊢
    omega
  · simp only [ite_true] at hchecked
    obtain ⟨cell, hcell, hpair⟩ :=
      List.mem_map.mp (show (first, second) ∈
        NumberedThreeColouringHalfMatrixGlueSchedule.southJoins
          graph.vertexCount from hchecked)
    obtain ⟨hvalid, hsouth⟩ := List.mem_filter.mp hcell
    obtain ⟨_, _⟩ := Prod.mk.inj hpair
    subst first
    subst second
    refine ⟨hvalid,
      (halfMatrixCells_mem_iff graph.vertexCount
        (NumberedThreeColouringHalfMatrixGlueSchedule.south cell).1
        (NumberedThreeColouringHalfMatrixGlueSchedule.south cell).2).mpr ?_⟩
    have hbounds :=
      (halfMatrixCells_mem_iff graph.vertexCount cell.1 cell.2).mp hvalid
    simp [NumberedThreeColouringHalfMatrixGlueSchedule.south] at hsouth ⊢
    omega

/-- Every checked pair is a pair of actual typed corners, hence both
numbers are below the printed forest's dart count. -/
theorem graphHuntSignalSite_checked
    (graph : NumberedThreeColouringGraph)
    (request : SignalRequest)
    (hrequest : request ∈ graphSignalRequests graph) :
    let requests := graphHalfMatrixScheduleProgram.run graph
    let first := graphHuntCellFin graph request.2.1
      (graphHuntSignalRequest_cells_mem graph request hrequest).1
    let second := graphHuntCellFin graph request.2.2
      (graphHuntSignalRequest_cells_mem graph request hrequest).2
    graphHuntSignalSite graph request =
      ((huntCellForestCorner requests first
          (if request.1 then 3 else 2)).val,
       (huntCellForestCorner requests second
          (if request.1 then 1 else 0)).val) := by
  exact graphHuntSignalSite_eq_forestCorners graph request
    (graphHuntSignalRequest_cells_mem graph request hrequest).1
    (graphHuntSignalRequest_cells_mem graph request hrequest).2

/-- The darts of a signal site are in range. -/
theorem graphHuntSignalSite_dartBounds
    (graph : NumberedThreeColouringGraph)
    (request : SignalRequest)
    (hrequest : request ∈ graphSignalRequests graph) :
    (graphHuntSignalSite graph request).1 <
        (huntCellForestCode
          (graphHalfMatrixScheduleProgram.run graph)).dartCount ∧
      (graphHuntSignalSite graph request).2 <
        (huntCellForestCode
          (graphHalfMatrixScheduleProgram.run graph)).dartCount := by
  have h := graphHuntSignalSite_checked graph request hrequest
  dsimp only at h
  rw [h]
  exact ⟨(huntCellForestCorner _ _ _).isLt,
    (huntCellForestCorner _ _ _).isLt⟩

/-- All south pairs, then all east pairs, in their checked source
order. -/
noncomputable def graphHuntSignalSites
    (graph : NumberedThreeColouringGraph) :
    List (ℕ × ℕ) :=
  (graphSignalRequests graph).map
    (graphHuntSignalSite graph)

/-- A standard-TM2 program prints the exact ordered numeric pairs. -/
noncomputable def graphHuntSignalSitesProgram :
    Program NumberedThreeColouringGraph
      (List (ℕ × ℕ)) Graph_numberedThreeColouringHuntSignalSitesProgram SiteList_numberedThreeColouringHuntSignalSitesProgram :=
  (retainedWordRow graphHuntSignalSiteProgram).comp
    ((Program.identity Graph_numberedThreeColouringHuntSignalSitesProgram).fanout graphSignalRequestsProgram)

/-- The signal sites program lists the signal sites. -/
@[simp] theorem graphHuntSignalSitesProgram_run
    (graph : NumberedThreeColouringGraph) :
    graphHuntSignalSitesProgram.run graph =
      graphHuntSignalSites graph := by
  simp [graphHuntSignalSitesProgram, graphHuntSignalSites]

end SymPlGH.Problem.NumberedThreeColouringHuntCellTablesProgram
