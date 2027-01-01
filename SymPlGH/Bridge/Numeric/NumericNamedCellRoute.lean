module

public import SymPlGH.Bridge.Numeric.NumericDirectedFirstArrivalCorrect
public import SymPlGH.Complexity.Structured.CappedThreadFold
public import SymPlGH.Complexity.Structured.PhysicalMonomialBudget
public import SymPlGH.Complexity.Structured.RetainedFramedFilter
public import SymPlGH.Complexity.Structured.FramedListCons
public import SymPlGH.Complexity.Structured.FramedListAllBool
public import SymPlGH.Complexity.Structured.OptionTag
public import SymPlGH.Encoding.ListSizeMonotone

/-!
# Select a simple route through numbered cell boundaries

Each directed row gives its original boundary address and both
adjacent cells. The input contains exactly the permitted rows.
First-arrival ranks select predecessors, and each traversed row keeps
its original address and direction.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold

/-- A cell boundary: a name and a pair of cells. -/
abbrev NamedCellBoundary := ℕ × (ℕ × ℕ)
/-- A route search: the boundaries, a clock and a target. -/
abbrev NamedCellSearch := (List NamedCellBoundary × List Unit) × ℕ
/-- A route request: a search and a start cell. -/
abbrev NamedCellRouteRequest := NamedCellSearch × ℕ
/-- A route state: the current cell and the route so far. -/
abbrev NamedCellRouteState := ℕ × List NamedCellBoundary

abbrev NumericNamedCellRoute.N := natBitEncoding
open NumericNamedCellRoute
abbrev NumericNamedCellRoute.Edge := prodBitEncoding N N
abbrev NumericNamedCellRoute.Row := prodBitEncoding N Edge
abbrev NumericNamedCellRoute.Rows := listBitEncoding Row
abbrev NumericNamedCellRoute.Markers := listBitEncoding unitBitEncoding
abbrev NumericNamedCellRoute.Graph := prodBitEncoding Rows Markers
abbrev Search := prodBitEncoding Graph N
abbrev NumericNamedCellRoute.Input := prodBitEncoding Search N
abbrev NumericNamedCellRoute.State := prodBitEncoding N Rows
abbrev NumericNamedCellRoute.Candidate := prodBitEncoding Input Row

/-- The first-arrival rank of a cell in the search. -/
def namedCellRank (context : NamedCellSearch) (cell : ℕ) : ℕ :=
  numericDirectedFirstArrivalProgram.run (((context.1.1.map Prod.snd,context.2),cell),context.1.2)

def namedCellRankProgram : Program NamedCellRouteRequest ℕ Input N := by
  let context := projectFirst Search N
  let cell := projectSecond Search N
  let graph := (projectFirst Graph N).comp context
  let root := (projectSecond Graph N).comp context
  let rows := (projectFirst Rows Markers).comp graph
  let edges := (mapFramedList (projectSecond N Edge)).comp rows
  let markers := (projectSecond Rows Markers).comp graph
  exact numericDirectedFirstArrivalProgram.comp (((edges.fanout root).fanout cell).fanout markers)

@[simp] theorem namedCellRankProgram_run (context : NamedCellSearch) (cell : ℕ) :
    namedCellRankProgram.run (context,cell) = namedCellRank context cell := by
  simp [namedCellRankProgram,namedCellRank]
  rfl

def namedCellParentCandidate (request : NamedCellRouteRequest) (entry : NamedCellBoundary) : Bool :=
  decide (entry.2.2 = request.2) &&
    decide (namedCellRank request.1 entry.2.1 < namedCellRank request.1 request.2)

def namedCellParentCandidateProgram : Program (NamedCellRouteRequest × NamedCellBoundary) Bool
    Candidate boolBitEncoding := by
  let request := projectFirst Input Row
  let entry := projectSecond Input Row
  let context := (projectFirst Search N).comp request
  let cell := (projectSecond Search N).comp request
  let ends := (projectSecond N Edge).comp entry
  let before := (projectFirst N N).comp ends
  let after := (projectSecond N N).comp ends
  let matchTarget := equal.comp (after.fanout cell)
  let previous := namedCellRankProgram.comp (context.fanout before)
  let current := namedCellRankProgram.comp request
  exact andBoolProgram.comp (matchTarget.fanout (lessThan.comp (previous.fanout current)))

@[simp] theorem namedCellParentCandidateProgram_run (request : NamedCellRouteRequest)
    (entry : NamedCellBoundary) :
    namedCellParentCandidateProgram.run (request,entry) = namedCellParentCandidate request entry := by
  rcases request with ⟨context,cell⟩
  simp [namedCellParentCandidateProgram,namedCellParentCandidate]

/-- Select an incoming boundary of lower first-arrival rank. -/
def namedCellParentProgram : Program NamedCellRouteRequest (Option NamedCellBoundary) Input
    (optionBitEncoding Row) := by
  let graph := (projectFirst Graph N).comp (projectFirst Search N)
  let rows := (projectFirst Rows Markers).comp graph
  let candidates := retainedFramedFilter Input Row rows namedCellParentCandidateProgram
  exact (selectOptionalFramedList Row).comp ((constant Input N 0).fanout candidates)

/-- One route step: move to the parent cell of the current cell. -/
def namedCellRouteTick (state : NamedCellRouteState) (context : NamedCellSearch) : NamedCellRouteState :=
  match namedCellParentProgram.run (context,state.1) with
  | none => state
  | some previous => (previous.2.1,previous :: state.2)

def namedCellRouteTickProgram : Program (NamedCellRouteState × NamedCellSearch) NamedCellRouteState
    (prodBitEncoding State Search) State := by
  let tickInput := prodBitEncoding State Search
  let state := projectFirst State Search
  let context := projectSecond State Search
  let current := (projectFirst N Rows).comp state
  let route := (projectSecond N Rows).comp state
  let selected := namedCellParentProgram.comp (context.fanout current)
  let entry := (optionGetD Row (0,0,0)).comp selected
  let source := (projectFirst N N).comp ((projectSecond N Edge).comp entry)
  let extended := source.fanout ((consFramedList Row).comp (entry.fanout route))
  exact (selectByBool State).comp (((optionIsSome Row).comp selected).fanout (extended.fanout state))

@[simp] theorem namedCellRouteTickProgram_run (state : NamedCellRouteState) (context : NamedCellSearch) :
    namedCellRouteTickProgram.run (state,context) = namedCellRouteTick state context := by
  cases selected : namedCellParentProgram.run (context,state.1) <;>
    simp [namedCellRouteTickProgram,namedCellRouteTick,selected]

/-- Follow the selected predecessors for the physical number of cells.
Each step prepends one boundary, so the output follows the forward
direction between the named endpoints. -/
def namedCellRouteProgram : Program NamedCellRouteRequest NamedCellRouteState Input State := by
  let context := projectFirst Search N
  let target := projectSecond Search N
  let markers := (projectSecond Rows Markers).comp ((projectFirst Graph N).comp context)
  let ticks := (retainedWordRow (projectFirst Search unitBitEncoding)).comp (context.fanout markers)
  let initial := target.fanout (constant Input Rows [])
  let budget := physicalMonomialBudget Input 8 2
  let loop := cappedThreadFold State Search namedCellRouteTickProgram (0,[])
  exact (projectSecond unaryNatBitEncoding State).comp (loop.comp ((budget.fanout initial).fanout ticks))

/-- A path of original directed boundaries with strictly increasing
first-arrival rank towards its destination. -/
inductive RankedNamedCellRoute (rows : List NamedCellBoundary) (rank : ℕ → ℕ) :
    ℕ → ℕ → List NamedCellBoundary → Prop
  | done (cell : ℕ) : RankedNamedCellRoute rows rank cell cell []
  | cons {entry : NamedCellBoundary} {rest : List NamedCellBoundary} {target : ℕ}
      (listed : entry ∈ rows) (increase : rank entry.2.1 < rank entry.2.2)
      (tail : RankedNamedCellRoute rows rank entry.2.2 target rest) :
      RankedNamedCellRoute rows rank entry.2.1 target (entry :: rest)

namespace RankedNamedCellRoute

variable {rows : List NamedCellBoundary} {rank : ℕ → ℕ}
  {start target : ℕ} {path : List NamedCellBoundary}
/-- The rank of the start bounds the ranks along the route. -/
theorem startRank_le (valid : RankedNamedCellRoute rows rank start target path)
    (cell : ℕ) (member : cell ∈ path.map (Prod.fst ∘ Prod.snd) ++ [target]) : rank start ≤ rank cell := by
  induction valid with
  | done start =>
    have same : cell = start := by simpa using member
    rw [same]
  | @cons entry rest target _ next _ prior =>
    simp only [List.map_cons,List.cons_append,List.mem_cons,Function.comp_apply] at member
    rcases member with rfl | suffix
    · exact le_rfl
    · exact next.le.trans (prior suffix)

/-- The ranks along a visit path increase strictly. -/
theorem visitRanks_pairwise (valid : RankedNamedCellRoute rows rank start target path) :
    (path.map (Prod.fst ∘ Prod.snd) ++ [target]).Pairwise (fun earlier later => rank earlier < rank later) := by
  induction valid with
  | done _ => simp
  | @cons entry rest target _ next tail prior =>
    simp only [List.map_cons,List.cons_append,Function.comp_apply,List.pairwise_cons]
    exact ⟨fun cell later => next.trans_le (tail.startRank_le cell later),prior⟩


/-- A cell is met at most once by the selected route. -/
theorem visits_nodup (valid : RankedNamedCellRoute rows rank start target path) :
    (path.map (Prod.fst ∘ Prod.snd) ++ [target]).Nodup := by
  apply valid.visitRanks_pairwise.imp
  intro a b later same
  subst b
  exact lt_irrefl _ later

end RankedNamedCellRoute

section Exact

open scoped Classical

variable (rows : List NamedCellBoundary) (markers : List Unit)
  (valid : ∀ row ∈ rows, row.2.1 < markers.length ∧ row.2.2 < markers.length)
  (root : Fin markers.length)

private abbrev numericEdges := rows.map Prod.snd

include valid

end Exact

end SymPlGH.Bridge
