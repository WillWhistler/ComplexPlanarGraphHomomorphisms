module

public import SymPlGH.Problem.Numbered.NumberedThreeColouringPhysicalSignalJoinProgram
public import SymPlGH.Problem.Planar.PlanarPottsDisjointSumListComponents
public import SymPlGH.Problem.Planar.PlanarPottsVertexCornerListProgram
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.FramedListAppend
public import Mathlib.Tactic

/-!
# Source-paid south/east signal joins of the physical crossing grid

The two checked adjacency families are tagged with their directions,
translated through the graph's crossing-block offsets, and folded over
the literal initial forest's numeric tables. A capped standard-TM2
host writes the final two rows. The exact map equality is independent
of planarity; later joins need their own geometric certificates.
-/

@[expose] public section

namespace SymPlGH.Problem.NumberedThreeColouringPhysicalSignalJoinFoldProgram

open SymPlGH.Problem
open SymPlGH.Source
open SymPlGH.Complexity.Structured
open NumberedThreeColouringPhysicalSignalJoinProgram
open NumberedThreeColouringPhysicalDisjointTablesProgram
open NumberedThreeColouringPhysicalCellTablesProgram
open NumberedThreeColouringHalfMatrixSchedule
open NumberedThreeColouringHalfMatrixGlueSchedule
open Potts

abbrev N_numberedThreeColouringPhysicalSignalJoinFoldProgram := natBitEncoding
abbrev NL_numberedThreeColouringPhysicalSignalJoinFoldProgram := listBitEncoding N_numberedThreeColouringPhysicalSignalJoinFoldProgram
abbrev Rows_numberedThreeColouringPhysicalSignalJoinFoldProgram := prodBitEncoding NL_numberedThreeColouringPhysicalSignalJoinFoldProgram NL_numberedThreeColouringPhysicalSignalJoinFoldProgram
abbrev Cell_numberedThreeColouringPhysicalSignalJoinFoldProgram := prodBitEncoding N_numberedThreeColouringPhysicalSignalJoinFoldProgram N_numberedThreeColouringPhysicalSignalJoinFoldProgram
abbrev Join_numberedThreeColouringPhysicalSignalJoinFoldProgram := prodBitEncoding Cell_numberedThreeColouringPhysicalSignalJoinFoldProgram Cell_numberedThreeColouringPhysicalSignalJoinFoldProgram
abbrev Sites_numberedThreeColouringPhysicalSignalJoinFoldProgram := prodBitEncoding N_numberedThreeColouringPhysicalSignalJoinFoldProgram N_numberedThreeColouringPhysicalSignalJoinFoldProgram
abbrev Request_numberedThreeColouringPhysicalSignalJoinFoldProgram := prodBitEncoding boolBitEncoding Join_numberedThreeColouringPhysicalSignalJoinFoldProgram
abbrev NumberedNumberedThreeColouringPhysicalSignalJoinFoldProgram.Requests := listBitEncoding Request_numberedThreeColouringPhysicalSignalJoinFoldProgram
open NumberedNumberedThreeColouringPhysicalSignalJoinFoldProgram
abbrev NumberedNumberedThreeColouringPhysicalSignalJoinFoldProgram.SiteList := listBitEncoding Sites_numberedThreeColouringPhysicalSignalJoinFoldProgram
noncomputable abbrev Graph_numberedThreeColouringPhysicalSignalJoinFoldProgram :=
  numberedThreeColouringBitEncoding
noncomputable abbrev GraphRequest_numberedThreeColouringPhysicalSignalJoinFoldProgram :=
  prodBitEncoding Graph_numberedThreeColouringPhysicalSignalJoinFoldProgram Request_numberedThreeColouringPhysicalSignalJoinFoldProgram

/-- A signal request: a south flag and a pair of cells. -/
abbrev SignalRequest :=
  Bool × ((ℕ × ℕ) × (ℕ × ℕ))

/-- Every south request precedes every east request, each in the
source schedule's own order. -/
def graphSignalRequests (graph : NumberedThreeColouringGraph) :
    List SignalRequest :=
  (southJoins graph.vertexCount).map (fun pair => (true, pair)) ++
    (eastJoins graph.vertexCount).map (fun pair => (false, pair))

noncomputable def graphWidth :
    Program NumberedThreeColouringGraph ℕ Graph_numberedThreeColouringPhysicalSignalJoinFoldProgram
      unaryNatBitEncoding :=
  (projectFirst unaryNatBitEncoding (listBitEncoding N_numberedThreeColouringPhysicalSignalJoinFoldProgram)).comp
    NumberedThreeColouringPublicParser.graphUnaryFieldsProgram

@[simp] theorem graphWidth_run
    (graph : NumberedThreeColouringGraph) :
    graphWidth.run graph = graph.vertexCount := by
  simp [graphWidth]

noncomputable def tagSouth :
    Program ((ℕ × ℕ) × (ℕ × ℕ)) SignalRequest
      Join_numberedThreeColouringPhysicalSignalJoinFoldProgram Request_numberedThreeColouringPhysicalSignalJoinFoldProgram :=
  (constant Join_numberedThreeColouringPhysicalSignalJoinFoldProgram boolBitEncoding true).fanout
    (Program.identity Join_numberedThreeColouringPhysicalSignalJoinFoldProgram)

noncomputable def tagEast :
    Program ((ℕ × ℕ) × (ℕ × ℕ)) SignalRequest
      Join_numberedThreeColouringPhysicalSignalJoinFoldProgram Request_numberedThreeColouringPhysicalSignalJoinFoldProgram :=
  (constant Join_numberedThreeColouringPhysicalSignalJoinFoldProgram boolBitEncoding false).fanout
    (Program.identity Join_numberedThreeColouringPhysicalSignalJoinFoldProgram)

/-- The polynomial-time program sending `graph` to `graphSignalRequests graph`. -/
noncomputable def graphSignalRequestsProgram :
    Program NumberedThreeColouringGraph
      (List SignalRequest) Graph_numberedThreeColouringPhysicalSignalJoinFoldProgram Requests :=
  (appendFramedList Request_numberedThreeColouringPhysicalSignalJoinFoldProgram).comp
    (((mapFramedList tagSouth).comp
        (southJoinsProgram.comp graphWidth)).fanout
      ((mapFramedList tagEast).comp
        (eastJoinsProgram.comp graphWidth)))

/-- Running `graphSignalRequestsProgram` on `graph` returns `graphSignalRequests graph`. -/
@[simp] theorem graphSignalRequestsProgram_run
    (graph : NumberedThreeColouringGraph) :
    graphSignalRequestsProgram.run graph =
      graphSignalRequests graph := by
  have hsouth : tagSouth.run =
      (fun pair => (true, pair)) := by funext pair; rfl
  have heast : tagEast.run =
      (fun pair => (false, pair)) := by funext pair; rfl
  simp [graphSignalRequestsProgram, graphSignalRequests,
    hsouth, heast]

/-- One checked request's actual physical signal dart numbers. The
site projection reuses the audited one-step graph compiler. -/
noncomputable def graphSignalRequestSite
    (graph : NumberedThreeColouringGraph)
    (request : SignalRequest) : ℕ × ℕ :=
  (graphOneSignalJoinWithSitesProgram.run
    (graph, request)).1

noncomputable def requestSiteProgram :
    Program (NumberedThreeColouringGraph × SignalRequest)
      (ℕ × ℕ) GraphRequest_numberedThreeColouringPhysicalSignalJoinFoldProgram Sites_numberedThreeColouringPhysicalSignalJoinFoldProgram :=
  (projectFirst Sites_numberedThreeColouringPhysicalSignalJoinFoldProgram Rows_numberedThreeColouringPhysicalSignalJoinFoldProgram).comp
    graphOneSignalJoinWithSitesProgram

@[simp] theorem requestSiteProgram_run
    (graph : NumberedThreeColouringGraph)
    (request : SignalRequest) :
    requestSiteProgram.run (graph, request) =
      graphSignalRequestSite graph request := rfl

/-- The join sites of the signal requests of a graph. -/
noncomputable def graphSignalSites (graph : NumberedThreeColouringGraph) :
    List (ℕ × ℕ) :=
  (graphSignalRequests graph).map
    (graphSignalRequestSite graph)

/-- Source-paid translation of the complete south/east request packet
to one ordered list of global dart pairs. -/
noncomputable def graphSignalSitesProgram :
    Program NumberedThreeColouringGraph
      (List (ℕ × ℕ)) Graph_numberedThreeColouringPhysicalSignalJoinFoldProgram SiteList :=
  (retainedWordRow requestSiteProgram).comp
    ((Program.identity Graph_numberedThreeColouringPhysicalSignalJoinFoldProgram).fanout graphSignalRequestsProgram)

/-- Running `graphSignalSitesProgram` on `graph` returns `graphSignalSites graph`. -/
@[simp] theorem graphSignalSitesProgram_run
    (graph : NumberedThreeColouringGraph) :
    graphSignalSitesProgram.run graph =
      graphSignalSites graph := by
  simp [graphSignalSitesProgram, graphSignalSites]

/-- All-input standard-TM2 graph-to-tables writer for every checked
south/east signal request. The numeric cap is derived from the fully
materialized initial rows and site list. -/
noncomputable def graphSignalJoinFoldProgram :
    Program NumberedThreeColouringGraph
      (List ℕ × List ℕ) Graph_numberedThreeColouringPhysicalSignalJoinFoldProgram Rows_numberedThreeColouringPhysicalSignalJoinFoldProgram :=
  vertexCornerListCappedTablesProgram.comp
    (graphDisjointTablesProgram.fanout graphSignalSitesProgram)

/-- The signal join fold program applies the capped corner-list join to the disjoint forest tables
    and the signal sites. -/
@[simp] theorem graphSignalJoinFoldProgram_run
    (graph : NumberedThreeColouringGraph) :
    graphSignalJoinFoldProgram.run graph =
      vertexCornerListCappedTablesProgram.run
        (graphDisjointTablesProgram.run graph,
          graphSignalSites graph) := by
  simp [graphSignalJoinFoldProgram]

/-- Every request printed by the source-paid packet belongs to the
family named by its direction bit. -/
theorem graphSignalRequests_checked
    (graph : NumberedThreeColouringGraph)
    (request : SignalRequest)
    (hrequest : request ∈ graphSignalRequests graph) :
    if request.1 then
      request.2 ∈ southJoins graph.vertexCount
    else
      request.2 ∈ eastJoins graph.vertexCount := by
  simp only [graphSignalRequests, List.mem_append,
    List.mem_map] at hrequest
  rcases hrequest with
      ⟨pair, hpair, rfl⟩ | ⟨pair, hpair, rfl⟩
  · simpa using hpair
  · simpa using hpair

end SymPlGH.Problem.NumberedThreeColouringPhysicalSignalJoinFoldProgram
