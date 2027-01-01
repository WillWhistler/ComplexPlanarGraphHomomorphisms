module

public import SymPlGH.Problem.Numbered.NumberedThreeColouringPhysicalDisjointTablesProgram
public import SymPlGH.Problem.Planar.PlanarPottsVertexCornerWordProgram
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.Finite
public import SymPlGH.Complexity.Structured.FramedListLookup
public import SymPlGH.Source.Map.MapVertexCornerJoinSameFacePlanar
public import SymPlGH.Source.Map.MapVertexCornerJoinDifferentComponents
public import Mathlib.Tactic

/-!
# One numbered signal join between adjacent physical crossing blocks

The four guarded-crossing signal darts are west 18, north 170, east
322, south 474. A south request joins their exterior predecessor
corners 476 and 172; an east request joins predecessors 324 and 20.
The input carries the checked source coordinates, their offset rows,
and the disjoint numeric tables. A standard-TM2 table updater performs
one literal vertex-corner surgery. This is a numeric operation; its
planarity needs a separate geometric certificate.
-/

@[expose] public section

namespace SymPlGH.Problem.NumberedThreeColouringPhysicalSignalJoinProgram

set_option maxRecDepth 8192

open SymPlGH.Problem
open SymPlGH.Source
open SymPlGH.Complexity.Structured
open NumberedThreeColouringHalfMatrixSchedule
open NumberedThreeColouringHalfMatrixGlueSchedule
open NumberedThreeColouringPhysicalCellTablesProgram
open NumberedThreeColouringPhysicalDisjointTablesProgram
open Potts

abbrev N_numberedThreeColouringPhysicalSignalJoinProgram := natBitEncoding
abbrev NL_numberedThreeColouringPhysicalSignalJoinProgram := listBitEncoding N_numberedThreeColouringPhysicalSignalJoinProgram
abbrev Rows_numberedThreeColouringPhysicalSignalJoinProgram := prodBitEncoding NL_numberedThreeColouringPhysicalSignalJoinProgram NL_numberedThreeColouringPhysicalSignalJoinProgram
abbrev Cell_numberedThreeColouringPhysicalSignalJoinProgram := prodBitEncoding N_numberedThreeColouringPhysicalSignalJoinProgram N_numberedThreeColouringPhysicalSignalJoinProgram
abbrev OffsetRow_numberedThreeColouringPhysicalSignalJoinProgram := prodBitEncoding Cell_numberedThreeColouringPhysicalSignalJoinProgram N_numberedThreeColouringPhysicalSignalJoinProgram
abbrev OffsetPair := prodBitEncoding OffsetRow_numberedThreeColouringPhysicalSignalJoinProgram OffsetRow_numberedThreeColouringPhysicalSignalJoinProgram
abbrev OffsetRows_numberedThreeColouringPhysicalSignalJoinProgram := listBitEncoding OffsetRow_numberedThreeColouringPhysicalSignalJoinProgram
abbrev Sites_numberedThreeColouringPhysicalSignalJoinProgram := prodBitEncoding N_numberedThreeColouringPhysicalSignalJoinProgram N_numberedThreeColouringPhysicalSignalJoinProgram
abbrev Source_numberedThreeColouringPhysicalSignalJoinProgram := prodBitEncoding boolBitEncoding
  (prodBitEncoding OffsetPair Rows_numberedThreeColouringPhysicalSignalJoinProgram)

/-- Literal exterior predecessor corners for west, north, east and
south. Their rotation successors are the four signal darts. Using
these corners makes the numeric writer agree with the certified
two-crossing face route. -/
def guardedCrossingSignalPredecessor : Fin 4 → Fin 740 :=
  ![20, 172, 324, 476]

/-- true means a south request; false means an east request. -/
def localSignalSites (south : Bool) : ℕ × ℕ :=
  if south then
    ((guardedCrossingSignalPredecessor 3).val,
      (guardedCrossingSignalPredecessor 1).val)
  else
    ((guardedCrossingSignalPredecessor 2).val,
      (guardedCrossingSignalPredecessor 0).val)

/-- Translate the two local exterior signal corners by the checked block
starts. Each selected number is a dart of the initial disjoint sum
once the offset rows are checked against the graph inventory. -/
def globalSignalSites (south : Bool)
    (first second : (ℕ × ℕ) × ℕ) : ℕ × ℕ :=
  (first.2 + (localSignalSites south).1,
    second.2 + (localSignalSites south).2)

/-- The tables after one south or east signal join. -/
def oneSignalJoinTables (south : Bool)
    (first second : (ℕ × ℕ) × ℕ)
    (tables : List ℕ × List ℕ) :
    List ℕ × List ℕ :=
  joinVertexNumericTables
    (globalSignalSites south first second).1
    (globalSignalSites south first second).2 tables

noncomputable def localSignalSitesProgram :
    Program Bool (ℕ × ℕ) boolBitEncoding Sites_numberedThreeColouringPhysicalSignalJoinProgram :=
  ofFiniteDomain boolBitEncoding Sites_numberedThreeColouringPhysicalSignalJoinProgram localSignalSites

noncomputable def directionProgram :
    Program (Bool ×
      (((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ)) ×
        (List ℕ × List ℕ))
      Bool Source_numberedThreeColouringPhysicalSignalJoinProgram boolBitEncoding :=
  projectFirst boolBitEncoding
    (prodBitEncoding OffsetPair Rows_numberedThreeColouringPhysicalSignalJoinProgram)

noncomputable def offsetPairProgram :
    Program (Bool ×
      (((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ)) ×
        (List ℕ × List ℕ))
      (((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ))
      Source_numberedThreeColouringPhysicalSignalJoinProgram OffsetPair :=
  (projectFirst OffsetPair Rows_numberedThreeColouringPhysicalSignalJoinProgram).comp
    (projectSecond boolBitEncoding
      (prodBitEncoding OffsetPair Rows_numberedThreeColouringPhysicalSignalJoinProgram))

noncomputable def NumberedNumberedThreeColouringPhysicalSignalJoinProgram.firstOffsetProgram :
    Program (Bool ×
      (((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ)) ×
        (List ℕ × List ℕ))
      ℕ Source_numberedThreeColouringPhysicalSignalJoinProgram N_numberedThreeColouringPhysicalSignalJoinProgram :=
  (projectSecond Cell_numberedThreeColouringPhysicalSignalJoinProgram N_numberedThreeColouringPhysicalSignalJoinProgram).comp
    ((projectFirst OffsetRow_numberedThreeColouringPhysicalSignalJoinProgram OffsetRow_numberedThreeColouringPhysicalSignalJoinProgram).comp offsetPairProgram)
open NumberedNumberedThreeColouringPhysicalSignalJoinProgram

noncomputable def NumberedNumberedThreeColouringPhysicalSignalJoinProgram.secondOffsetProgram :
    Program (Bool ×
      (((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ)) ×
        (List ℕ × List ℕ))
      ℕ Source_numberedThreeColouringPhysicalSignalJoinProgram N_numberedThreeColouringPhysicalSignalJoinProgram :=
  (projectSecond Cell_numberedThreeColouringPhysicalSignalJoinProgram N_numberedThreeColouringPhysicalSignalJoinProgram).comp
    ((projectSecond OffsetRow_numberedThreeColouringPhysicalSignalJoinProgram OffsetRow_numberedThreeColouringPhysicalSignalJoinProgram).comp offsetPairProgram)

noncomputable def localFirstProgram :
    Program (Bool ×
      (((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ)) ×
        (List ℕ × List ℕ))
      ℕ Source_numberedThreeColouringPhysicalSignalJoinProgram N_numberedThreeColouringPhysicalSignalJoinProgram :=
  (projectFirst N_numberedThreeColouringPhysicalSignalJoinProgram N_numberedThreeColouringPhysicalSignalJoinProgram).comp
    (localSignalSitesProgram.comp directionProgram)

noncomputable def localSecondProgram :
    Program (Bool ×
      (((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ)) ×
        (List ℕ × List ℕ))
      ℕ Source_numberedThreeColouringPhysicalSignalJoinProgram N_numberedThreeColouringPhysicalSignalJoinProgram :=
  (projectSecond N_numberedThreeColouringPhysicalSignalJoinProgram N_numberedThreeColouringPhysicalSignalJoinProgram).comp
    (localSignalSitesProgram.comp directionProgram)

noncomputable def globalSitesProgram :
    Program (Bool ×
      (((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ)) ×
        (List ℕ × List ℕ))
      (ℕ × ℕ) Source_numberedThreeColouringPhysicalSignalJoinProgram Sites_numberedThreeColouringPhysicalSignalJoinProgram :=
  (add.comp (firstOffsetProgram.fanout localFirstProgram)).fanout
    (add.comp (secondOffsetProgram.fanout localSecondProgram))

noncomputable def NumberedNumberedThreeColouringPhysicalSignalJoinProgram.tablesProgram :
    Program (Bool ×
      (((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ)) ×
        (List ℕ × List ℕ))
      (List ℕ × List ℕ) Source_numberedThreeColouringPhysicalSignalJoinProgram Rows_numberedThreeColouringPhysicalSignalJoinProgram :=
  (projectSecond OffsetPair Rows_numberedThreeColouringPhysicalSignalJoinProgram).comp
    (projectSecond boolBitEncoding
      (prodBitEncoding OffsetPair Rows_numberedThreeColouringPhysicalSignalJoinProgram))

@[simp] theorem globalSitesProgram_run
    (south : Bool)
    (first second : (ℕ × ℕ) × ℕ)
    (tables : List ℕ × List ℕ) :
    globalSitesProgram.run (south, ((first, second), tables)) =
      globalSignalSites south first second := by
  simp [globalSitesProgram, globalSignalSites,
    firstOffsetProgram, secondOffsetProgram,
    localFirstProgram, localSecondProgram,
    localSignalSitesProgram, directionProgram,
    offsetPairProgram]

/-- Source-paid numeric table update for one supplied south/east
request and its two selected physical block offset rows. -/
noncomputable def oneSignalJoinTablesProgram :
    Program (Bool ×
      (((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ)) ×
        (List ℕ × List ℕ))
      (List ℕ × List ℕ) Source_numberedThreeColouringPhysicalSignalJoinProgram Rows_numberedThreeColouringPhysicalSignalJoinProgram :=
  joinVertexTables.comp (globalSitesProgram.fanout tablesProgram)

/-- Running `oneSignalJoinTablesProgram` on `(south, ((first, second), tables))` returns
    `oneSignalJoinTables south first second tables`. -/
@[simp] theorem oneSignalJoinTablesProgram_run
    (south : Bool)
    (first second : (ℕ × ℕ) × ℕ)
    (tables : List ℕ × List ℕ) :
    oneSignalJoinTablesProgram.run
      (south, ((first, second), tables)) =
        oneSignalJoinTables south first second tables := by
  simp [oneSignalJoinTablesProgram, oneSignalJoinTables,
    globalSignalSites, globalSitesProgram, tablesProgram,
    firstOffsetProgram, secondOffsetProgram,
    localFirstProgram, localSecondProgram,
    localSignalSitesProgram, directionProgram,
    offsetPairProgram]

private theorem disjointSumList_wellFormed
    (head : MapCode) (tail : List MapCode)
    (hhead : head.WellFormed)
    (htail : ∀ code ∈ tail, code.WellFormed) :
    (disjointSumList head tail).WellFormed := by
  unfold disjointSumList
  induction tail generalizing head with
  | nil => simpa using hhead
  | cons next rest ih =>
      simp only [List.foldl_cons]
      apply ih
      · exact head.disjointSum_wellFormed next hhead
          (htail next (by simp))
      · intro code hmem
        exact htail code (by simp [hmem])

/-- Total first-match lookup of a coordinate in the checked crossing
offset rows. An invalid coordinate returns a zero row; the theorem
below proves that a valid scheduled coordinate never takes it. -/
def lookupOffsetRow (cell : ℕ × ℕ)
    (rows : List ((ℕ × ℕ) × ℕ)) : (ℕ × ℕ) × ℕ :=
  rows[(rows.map Prod.fst).idxOf cell]?.getD ((0, 0), 0)

/-- The polynomial-time program sending `(cell, rows)` to `lookupOffsetRow cell rows`. -/
noncomputable def lookupOffsetRowProgram :
    Program ((ℕ × ℕ) × List ((ℕ × ℕ) × ℕ))
      ((ℕ × ℕ) × ℕ)
      (prodBitEncoding Cell_numberedThreeColouringPhysicalSignalJoinProgram OffsetRows_numberedThreeColouringPhysicalSignalJoinProgram) OffsetRow_numberedThreeColouringPhysicalSignalJoinProgram := by
  let target := projectFirst Cell_numberedThreeColouringPhysicalSignalJoinProgram OffsetRows_numberedThreeColouringPhysicalSignalJoinProgram
  let rows := projectSecond Cell_numberedThreeColouringPhysicalSignalJoinProgram OffsetRows_numberedThreeColouringPhysicalSignalJoinProgram
  let keys := (mapFramedList (projectFirst Cell_numberedThreeColouringPhysicalSignalJoinProgram N_numberedThreeColouringPhysicalSignalJoinProgram)).comp rows
  exact (firstValueForKey Cell_numberedThreeColouringPhysicalSignalJoinProgram OffsetRow_numberedThreeColouringPhysicalSignalJoinProgram ((0, 0), 0)).comp
    (target.fanout (keys.fanout rows))

/-- Running `lookupOffsetRowProgram` on `(cell, rows)` returns `lookupOffsetRow cell rows`. -/
@[simp] theorem lookupOffsetRowProgram_run
    (cell : ℕ × ℕ) (rows : List ((ℕ × ℕ) × ℕ)) :
    lookupOffsetRowProgram.run (cell, rows) =
      lookupOffsetRow cell rows := by
  have hkey : (projectFirst Cell_numberedThreeColouringPhysicalSignalJoinProgram N_numberedThreeColouringPhysicalSignalJoinProgram).run =
      (Prod.fst : ((ℕ × ℕ) × ℕ) → (ℕ × ℕ)) := rfl
  simp [lookupOffsetRowProgram, lookupOffsetRow, hkey]

abbrev Join_numberedThreeColouringPhysicalSignalJoinProgram := prodBitEncoding Cell_numberedThreeColouringPhysicalSignalJoinProgram Cell_numberedThreeColouringPhysicalSignalJoinProgram
abbrev NumberedNumberedThreeColouringPhysicalSignalJoinProgram.Request := prodBitEncoding boolBitEncoding Join_numberedThreeColouringPhysicalSignalJoinProgram
noncomputable abbrev NumberedNumberedThreeColouringPhysicalSignalJoinProgram.Graph :=
  numberedThreeColouringBitEncoding
noncomputable abbrev NumberedNumberedThreeColouringPhysicalSignalJoinProgram.GraphRequest :=
  prodBitEncoding Graph Request
private abbrev OffsetPacket := prodBitEncoding OffsetRows_numberedThreeColouringPhysicalSignalJoinProgram OffsetRows_numberedThreeColouringPhysicalSignalJoinProgram

/-- The graph plus one proposed south/east coordinate request is a
complete public source for selecting its two physical block rows. -/
noncomputable def graphSignalOffsetRowsProgram :
    Program (NumberedThreeColouringGraph ×
      (Bool × ((ℕ × ℕ) × (ℕ × ℕ))))
      (((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ))
      GraphRequest OffsetPair := by
  let graph := projectFirst Graph Request
  let request := projectSecond Graph Request
  let cells := (projectSecond boolBitEncoding Join_numberedThreeColouringPhysicalSignalJoinProgram).comp request
  let first := (projectFirst Cell_numberedThreeColouringPhysicalSignalJoinProgram Cell_numberedThreeColouringPhysicalSignalJoinProgram).comp cells
  let second := (projectSecond Cell_numberedThreeColouringPhysicalSignalJoinProgram Cell_numberedThreeColouringPhysicalSignalJoinProgram).comp cells
  let offsets := (projectFirst OffsetRows_numberedThreeColouringPhysicalSignalJoinProgram OffsetRows_numberedThreeColouringPhysicalSignalJoinProgram).comp
    (graphBlockOffsetsProgram.comp graph)
  exact (lookupOffsetRowProgram.comp
      (first.fanout offsets)).fanout
    (lookupOffsetRowProgram.comp (second.fanout offsets))

/-- The signal offset rows program returns the offset rows of `first` and `second` looked up in the
    graph's block offset table; it ignores the side flag. -/
@[simp] theorem graphSignalOffsetRowsProgram_run
    (graph : NumberedThreeColouringGraph)
    (south : Bool) (first second : ℕ × ℕ) :
    graphSignalOffsetRowsProgram.run
      (graph, (south, (first, second))) =
      (lookupOffsetRow first
        (graphBlockOffsetsProgram.run graph).1,
       lookupOffsetRow second
        (graphBlockOffsetsProgram.run graph).1) := by
  simp [graphSignalOffsetRowsProgram]

noncomputable def graphSignalJoinInputProgram :
    Program (NumberedThreeColouringGraph ×
      (Bool × ((ℕ × ℕ) × (ℕ × ℕ))))
      (Bool ×
        ((((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ)) ×
          (List ℕ × List ℕ)))
      GraphRequest Source_numberedThreeColouringPhysicalSignalJoinProgram := by
  let graph := projectFirst Graph Request
  let direction := (projectFirst boolBitEncoding Join_numberedThreeColouringPhysicalSignalJoinProgram).comp
    (projectSecond Graph Request)
  let rows := graphDisjointTablesProgram.comp graph
  exact direction.fanout
    (graphSignalOffsetRowsProgram.fanout rows)

@[simp] theorem graphSignalJoinInputProgram_run
    (graph : NumberedThreeColouringGraph)
    (south : Bool) (first second : ℕ × ℕ) :
    graphSignalJoinInputProgram.run
      (graph, (south, (first, second))) =
      (south,
        (graphSignalOffsetRowsProgram.run
          (graph, (south, (first, second))),
          graphDisjointTablesProgram.run graph)) := by
  simp [graphSignalJoinInputProgram]

/-- Public graph plus one coordinate request prints the two exact
global dart numbers and the two rows after one numeric corner join.
The program is total on malformed requests; its literal-map theorem
is conditional on membership in the checked south/east family. -/
noncomputable def graphOneSignalJoinWithSitesProgram :
    Program (NumberedThreeColouringGraph ×
      (Bool × ((ℕ × ℕ) × (ℕ × ℕ))))
      ((ℕ × ℕ) × (List ℕ × List ℕ))
      GraphRequest (prodBitEncoding Sites_numberedThreeColouringPhysicalSignalJoinProgram Rows_numberedThreeColouringPhysicalSignalJoinProgram) :=
  (globalSitesProgram.fanout oneSignalJoinTablesProgram).comp
    graphSignalJoinInputProgram

/-- One numbered signal join returns the global signal sites of the selected offset rows together
    with the tables obtained by joining those offsets in the disjoint cell tables of the graph. -/
@[simp] theorem graphOneSignalJoinWithSitesProgram_run
    (graph : NumberedThreeColouringGraph)
    (south : Bool) (first second : ℕ × ℕ) :
    graphOneSignalJoinWithSitesProgram.run
      (graph, (south, (first, second))) =
      let selected := graphSignalOffsetRowsProgram.run
        (graph, (south, (first, second)))
      (globalSignalSites south selected.1 selected.2,
        oneSignalJoinTables south selected.1 selected.2
          (graphDisjointTablesProgram.run graph)) := by
  simp only [graphOneSignalJoinWithSitesProgram,
    Program.comp_run, Program.fanout_run,
    graphSignalJoinInputProgram_run]
  cases hselected :
      graphSignalOffsetRowsProgram.run
        (graph, (south, (first, second))) with
  | mk firstRow secondRow =>
      simp only [globalSitesProgram_run,
        oneSignalJoinTablesProgram_run]

end SymPlGH.Problem.NumberedThreeColouringPhysicalSignalJoinProgram
