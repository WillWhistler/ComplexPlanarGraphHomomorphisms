module

public import SymPlGH.Bridge.Numeric.NumericDirectedReachabilityCorrect
public import SymPlGH.Bridge.Numeric.NumericMapReachabilityQueryProgram
public import SymPlGH.Complexity.Structured.FramedListPrefixRange
public import SymPlGH.Complexity.Structured.FramedListFirstIndex
public import SymPlGH.Complexity.Structured.RetainedWordRow

/-!
# Source-paid first-arrival rank on a directed edge row

The physical marker row pays for every closure round. The machine
tests reachability at each prefix length, including zero, then returns
the first successful round. An absent target receives the sentinel
`markers.length + 1`.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

abbrev NumericDirectedFirstArrivalProgram.N := natBitEncoding
open NumericDirectedFirstArrivalProgram
abbrev NumericDirectedFirstArrivalProgram.Row := listBitEncoding N
abbrev NumericDirectedFirstArrivalProgram.Edge := prodBitEncoding N N
abbrev NumericDirectedFirstArrivalProgram.Edges := listBitEncoding Edge
abbrev NumericDirectedFirstArrivalProgram.Markers := listBitEncoding unitBitEncoding
abbrev NumericDirectedFirstArrivalProgram.Source := prodBitEncoding (prodBitEncoding Edges N) N
abbrev NumericDirectedFirstArrivalProgram.Retained := prodBitEncoding Source Markers
abbrev NumericDirectedFirstArrivalProgram.ClientInput := prodBitEncoding Retained N

/-- A single costed membership query at the requested number of
closure rounds. The prefix is cut from a physical marker row. -/
noncomputable def numericDirectedAtRoundMemberProgram :
    Program (((((List (ℕ × ℕ) × ℕ) × ℕ) × List Unit) × ℕ))
      Bool ClientInput boolBitEncoding := by
  let retained : Program _ _ ClientInput Retained :=
    projectFirst Retained N
  let source : Program _ _ ClientInput Source :=
    (projectFirst Source Markers).comp retained
  let edgeStart : Program _ _ ClientInput
      (prodBitEncoding Edges N) :=
    (projectFirst (prodBitEncoding Edges N) N).comp source
  let edges : Program _ _ ClientInput Edges :=
    (projectFirst Edges N).comp edgeStart
  let start : Program _ _ ClientInput N :=
    (projectSecond Edges N).comp edgeStart
  let target : Program _ _ ClientInput N :=
    (projectSecond (prodBitEncoding Edges N) N).comp source
  let markers : Program _ _ ClientInput Markers :=
    (projectSecond Source Markers).comp retained
  let rounds : Program _ _ ClientInput N :=
    projectSecond Retained N
  let taken : Program _ _ ClientInput Markers :=
    (takeFramedList unitBitEncoding).comp
      (rounds.fanout markers)
  let initial : Program _ _ ClientInput
      (prodBitEncoding Edges Row) :=
    edges.fanout ((singletonFramedList N).comp start)
  let folded : Program _ _ ClientInput
      (prodBitEncoding Edges Row) :=
    numericDirectedReachFoldProgram.comp (initial.fanout taken)
  let reached : Program _ _ ClientInput Row :=
    (projectSecond Edges Row).comp folded
  exact numericRowMemberProgram.comp (target.fanout reached)

/-- The round membership program tests whether the target is reached after the given rounds. -/
@[simp] theorem numericDirectedAtRoundMemberProgram_run
    (edges : List (ℕ × ℕ)) (start target : ℕ)
    (markers : List Unit) (rounds : ℕ) :
    numericDirectedAtRoundMemberProgram.run
      ((((edges, start), target), markers), rounds) =
        decide (target ∈ numericDirectedReachedAt
          edges start (min rounds markers.length)) := by
  simp [numericDirectedAtRoundMemberProgram,
    numericDirectedReachedAt]
  have hmarkers : markers = List.replicate markers.length () :=
    List.eq_replicate_length.mpr (by
      intro marker _
      cases marker
      rfl)
  rw [hmarkers, List.take_replicate]
  simp

/-- One standard-TM2 machine for the first closure round at which
the target appears. The output is bounded by the physical marker count. -/
noncomputable def numericDirectedFirstArrivalProgram :
    Program (((List (ℕ × ℕ) × ℕ) × ℕ) × List Unit)
      ℕ Retained N := by
  let markers : Program _ _ Retained Markers :=
    projectSecond Source Markers
  let indices : Program _ _ Retained Row :=
    (framedRangeSucc unitBitEncoding).comp markers
  let hits : Program _ _ Retained (listBitEncoding boolBitEncoding) :=
    (retainedWordRow numericDirectedAtRoundMemberProgram).comp
      ((Program.identity Retained).fanout indices)
  let first : Program _ _ Retained N :=
    (firstIndexFramedList boolBitEncoding).comp
      ((constant Retained boolBitEncoding true).fanout hits)
  exact first

/-- The first arrival program runs the reachability rounds for the given markers. -/
@[simp] theorem numericDirectedFirstArrivalProgram_run
    (edges : List (ℕ × ℕ)) (start target : ℕ)
    (markers : List Unit) :
    numericDirectedFirstArrivalProgram.run
      (((edges, start), target), markers) =
        ((List.range (markers.length + 1)).map fun rounds =>
          decide (target ∈ numericDirectedReachedAt
            edges start rounds)).idxOf true := by
  simp [numericDirectedFirstArrivalProgram]
  congr 1
  apply List.map_congr_left
  intro rounds hrounds
  have hle : rounds ≤ markers.length := by
    have := List.mem_range.mp hrounds
    omega
  simp [hle]

end SymPlGH.Bridge
