module

public import SymPlGH.Problem.Numbered.NumberedThreeColouringHuntSignalSitesProgram
public import SymPlGH.Problem.Numbered.NumberedThreeColouringHuntForestTablesProgram
public import SymPlGH.Problem.Planar.PlanarPottsVertexCornerListProgram
public import Mathlib.Tactic

/-!
# Exact source-paid Hunt intercell join table

The public graph program starts from the separate 64/66-dart Hunt
cells and performs the checked south-then-east corner joins on one
fixed dart carrier. Its result is literally the two tables of that
MapCode join fold. The table equality is unconditional; planarity of
the entire joined lower-triangular grid is a separate geometric
obligation.
-/

@[expose] public section

namespace SymPlGH.Problem.NumberedThreeColouringHuntCellTablesProgram

open SymPlGH.Problem
open SymPlGH.Problem.Potts
open SymPlGH.Source
open SymPlGH.Complexity.Structured
open NumberedThreeColouringHalfMatrixSchedule

set_option maxRecDepth 8192

private abbrev N := natBitEncoding
private abbrev NL := listBitEncoding N
private abbrev Rows := prodBitEncoding NL NL
private abbrev Sites := prodBitEncoding N N
private abbrev SiteList := listBitEncoding Sites
private noncomputable abbrev Graph := numberedThreeColouringBitEncoding

/-- The darts of the signal sites are in range. -/
theorem graphHuntSignalSites_dartBounds
    (graph : NumberedThreeColouringGraph)
    (site : ℕ × ℕ)
    (hsite : site ∈ graphHuntSignalSites graph) :
    site.1 < (huntCellForestCode
        (graphHalfMatrixScheduleProgram.run graph)).dartCount ∧
      site.2 < (huntCellForestCode
        (graphHalfMatrixScheduleProgram.run graph)).dartCount := by
  obtain ⟨request, hrequest, rfl⟩ := List.mem_map.mp hsite
  exact graphHuntSignalSite_dartBounds graph request hrequest

/-- The initial map of the Hunt forest of a graph, before the signal joins. -/
noncomputable def graphHuntSignalInitialMap
    (graph : NumberedThreeColouringGraph) :
    FixedDartMap (huntCellForestCode
      (graphHalfMatrixScheduleProgram.run graph)).dartCount :=
  ⟨huntCellForestCode
    (graphHalfMatrixScheduleProgram.run graph), rfl⟩

end SymPlGH.Problem.NumberedThreeColouringHuntCellTablesProgram
