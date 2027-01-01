module

public import SymPlGH.Problem.Numbered.NumberedThreeColouringHuntSignalJoinFoldProgram
public import SymPlGH.Problem.Numbered.NumberedThreeColouringHuntDiagonalTurnSitesProgram
public import SymPlGH.Complexity.Structured.FramedListAppend
public import Mathlib.Tactic

/-!
# Complete Hunt grid numeric corner-join fold

The source-paid request list performs all south joins, then all east
joins, then all diagonal turns linking each row signal to its column
signal. Every request is an actual dart pair in the initial 64/66-dart
forest. The numeric writer equals the literal fixed-carrier MapCode
fold even before a whole-grid face certificate is supplied.
-/

@[expose] public section

namespace SymPlGH.Problem.NumberedThreeColouringHuntCellTablesProgram

open SymPlGH.Problem
open SymPlGH.Problem.Potts
open SymPlGH.Source
open SymPlGH.Complexity.Structured
open NumberedThreeColouringHalfMatrixSchedule

set_option maxRecDepth 8192

abbrev N_numberedThreeColouringHuntFullJoinFoldProgram := natBitEncoding
abbrev NL_numberedThreeColouringHuntFullJoinFoldProgram := listBitEncoding N_numberedThreeColouringHuntFullJoinFoldProgram
abbrev Rows_numberedThreeColouringHuntFullJoinFoldProgram := prodBitEncoding NL_numberedThreeColouringHuntFullJoinFoldProgram NL_numberedThreeColouringHuntFullJoinFoldProgram
abbrev Sites_numberedThreeColouringHuntFullJoinFoldProgram := prodBitEncoding N_numberedThreeColouringHuntFullJoinFoldProgram N_numberedThreeColouringHuntFullJoinFoldProgram
abbrev NumberedThreeColouringHuntFullJoinFoldProgram.SiteList := listBitEncoding Sites_numberedThreeColouringHuntFullJoinFoldProgram
open NumberedThreeColouringHuntFullJoinFoldProgram
noncomputable abbrev NumberedThreeColouringHuntFullJoinFoldProgram.Graph := numberedThreeColouringBitEncoding

/-- The literal public order of intercell joins and diagonal turns. -/
noncomputable def graphHuntFullSites
    (graph : NumberedThreeColouringGraph) :
    List (ℕ × ℕ) :=
  graphHuntSignalSites graph ++
    graphHuntDiagonalTurnSites graph

/-- The polynomial-time program sending `graph` to `graphHuntFullSites graph`. -/
noncomputable def graphHuntFullSitesProgram :
    Program NumberedThreeColouringGraph
      (List (ℕ × ℕ)) Graph SiteList :=
  (appendFramedList Sites_numberedThreeColouringHuntFullJoinFoldProgram).comp
    (graphHuntSignalSitesProgram.fanout
      graphHuntDiagonalTurnSitesProgram)

/-- Running `graphHuntFullSitesProgram` on `graph` returns `graphHuntFullSites graph`. -/
@[simp] theorem graphHuntFullSitesProgram_run
    (graph : NumberedThreeColouringGraph) :
    graphHuntFullSitesProgram.run graph =
      graphHuntFullSites graph := by
  simp [graphHuntFullSitesProgram, graphHuntFullSites]

/-- Both darts of every diagonal turn site are darts of the Hunt cell forest. -/
theorem graphHuntDiagonalTurnSites_dartBounds
    (graph : NumberedThreeColouringGraph)
    (site : ℕ × ℕ)
    (hsite : site ∈ graphHuntDiagonalTurnSites graph) :
    site.1 < (huntCellForestCode
        (graphHalfMatrixScheduleProgram.run graph)).dartCount ∧
      site.2 < (huntCellForestCode
        (graphHalfMatrixScheduleProgram.run graph)).dartCount := by
  obtain ⟨pair, hpair, rfl⟩ := List.mem_map.mp hsite
  exact graphHuntDiagonalTurnSite_dartBounds graph pair hpair

/-- Both darts of every full Hunt join site are darts of the Hunt cell forest. -/
theorem graphHuntFullSites_dartBounds
    (graph : NumberedThreeColouringGraph)
    (site : ℕ × ℕ)
    (hsite : site ∈ graphHuntFullSites graph) :
    site.1 < (huntCellForestCode
        (graphHalfMatrixScheduleProgram.run graph)).dartCount ∧
      site.2 < (huntCellForestCode
        (graphHalfMatrixScheduleProgram.run graph)).dartCount := by
  rcases List.mem_append.mp hsite with hsignal | hturn
  · exact graphHuntSignalSites_dartBounds graph site hsignal
  · exact graphHuntDiagonalTurnSites_dartBounds graph site hturn

/-- Proof-only lift of the source-paid numeric sites to the fixed
numbered dart carrier. -/
noncomputable def graphHuntFullTypedSites
    (graph : NumberedThreeColouringGraph) :
    List (Fin (huntCellForestCode
        (graphHalfMatrixScheduleProgram.run graph)).dartCount ×
      Fin (huntCellForestCode
        (graphHalfMatrixScheduleProgram.run graph)).dartCount) :=
  (graphHuntFullSites graph).attach.map fun ⟨site, hsite⟩ =>
    (⟨site.1, (graphHuntFullSites_dartBounds graph site hsite).1⟩,
     ⟨site.2, (graphHuntFullSites_dartBounds graph site hsite).2⟩)

/-- The numeric join sites of the full Hunt grid are the values of its typed sites. -/
theorem graphHuntFullTypedSites_values
    (graph : NumberedThreeColouringGraph) :
    graphHuntFullSites graph =
      (graphHuntFullTypedSites graph).map
        (fun site => (site.1.val, site.2.val)) := by
  simp only [graphHuntFullTypedSites, List.map_map,
    Function.comp_def]
  exact (List.attach_map_subtype_val _).symm

/-- The actual complete MapCode join fold, including diagonal turns. -/
noncomputable def graphHuntFullJoinedMap
    (graph : NumberedThreeColouringGraph) :
    FixedDartMap (huntCellForestCode
      (graphHalfMatrixScheduleProgram.run graph)).dartCount :=
  (graphHuntSignalInitialMap graph).joinFold
    (graphHuntFullTypedSites graph)

/-- Source-paid standard-TM2 numeric writer for the complete physical
join schedule. -/
noncomputable def graphHuntFullJoinFoldProgram :
    Program NumberedThreeColouringGraph
      (List ℕ × List ℕ) Graph Rows_numberedThreeColouringHuntFullJoinFoldProgram :=
  vertexCornerListCappedTablesProgram.comp
    (graphHuntCellForestTablesProgram.fanout
      graphHuntFullSitesProgram)

/-- Literal table equality for every numbered graph; no global
planarity premise enters the numeric compiler. -/
theorem graphHuntFullJoinFoldProgram_raw
    (graph : NumberedThreeColouringGraph) :
    graphHuntFullJoinFoldProgram.run graph =
      rawPottsTables (graphHuntFullJoinedMap graph).val := by
  rw [graphHuntFullJoinFoldProgram, Program.comp_run,
    Program.fanout_run, graphHuntCellForestTablesProgram_run,
    graphHuntFullSitesProgram_run,
    graphHuntFullTypedSites_values]
  rw [vertexCornerListCappedTablesProgram_raw]
  exact vertexCornerListNumericFold_raw
    (graphHuntSignalInitialMap graph)
    (huntCellForestCode_isPlanar
      (graphHalfMatrixScheduleProgram.run graph)).1
    (graphHuntFullTypedSites graph)

end SymPlGH.Problem.NumberedThreeColouringHuntCellTablesProgram
