module

public import SymPlGH.Bridge.Numeric.NumericUndirectedReachRoundProgram

/-!
# One costed directed reachability round

The edge row is ordered: an edge contributes its target only when its
source has already been reached. The full row is framed and charged to
the standard two-tape computation, including malformed numeric edges.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev NumericDirectedReachRoundProgram.N := natBitEncoding
open NumericDirectedReachRoundProgram
abbrev NumericDirectedReachRoundProgram.Row := listBitEncoding N
abbrev NumericDirectedReachRoundProgram.Edge := prodBitEncoding N N
abbrev NumericDirectedReachRoundProgram.Edges := listBitEncoding Edge
abbrev NumericDirectedReachRoundProgram.ClientInput := prodBitEncoding Row Edge
abbrev NumericDirectedReachRoundProgram.State := prodBitEncoding Edges Row

/-- Candidates justified by a single oriented edge. -/
noncomputable def numericDirectedEdgeNeighborsProgram :
    Program (List ℕ × (ℕ × ℕ)) (List ℕ)
      ClientInput Row := by
  let reached := projectFirst Row Edge
  let edge := projectSecond Row Edge
  let source := (projectFirst N N).comp edge
  let target := (projectSecond N N).comp edge
  let sourceReached := numericCutIndexContainsProgram.comp
    (reached.fanout source)
  let empty := constant ClientInput Row []
  exact (selectByBool Row).comp
    (sourceReached.fanout
      (((singletonFramedList N).comp target).fanout empty))

/-- The neighbour program returns the target of an edge whose source has been reached. -/
@[simp] theorem numericDirectedEdgeNeighborsProgram_run
    (reached : List ℕ) (source target : ℕ) :
    numericDirectedEdgeNeighborsProgram.run
        (reached, (source, target)) =
      if source ∈ reached then [target] else [] := by
  simp [numericDirectedEdgeNeighborsProgram]

/-- One source-paid scan of an oriented edge list. -/
noncomputable def numericDirectedReachRoundProgram :
    Program (List (ℕ × ℕ) × List ℕ) (List ℕ)
      State Row := by
  let edges := projectFirst Edges Row
  let reached := projectSecond Edges Row
  let blocks := (retainedWordRow numericDirectedEdgeNeighborsProgram).comp
    (reached.fanout edges)
  let neighbors := (flattenFramedList N).comp blocks
  let appended := (appendFramedList N).comp
    (reached.fanout neighbors)
  exact (dedupFramedList N).comp appended

/-- One reachability round adds the targets of edges from reached vertices, without duplicates. -/
@[simp] theorem numericDirectedReachRoundProgram_run
    (edges : List (ℕ × ℕ)) (reached : List ℕ) :
    numericDirectedReachRoundProgram.run (edges, reached) =
      (dedupFramedList N).run
        (reached ++ (edges.map fun edge =>
          if edge.1 ∈ reached then [edge.2] else []).flatten) := by
  simp only [numericDirectedReachRoundProgram,
    Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, retainedWordRow_run,
    flattenFramedList_run, appendFramedList_run]
  have hmap :
      (edges.map fun entry =>
        numericDirectedEdgeNeighborsProgram.run (reached, entry)) =
      edges.map fun edge =>
        if edge.1 ∈ reached then [edge.2] else [] := by
    apply List.map_congr_left
    intro edge _
    rcases edge with ⟨source, target⟩
    exact numericDirectedEdgeNeighborsProgram_run reached source target
  rw [hmap]

/-- Exact semantics of one scan, with no validity assumption on the
numeric endpoints. -/
theorem mem_numericDirectedReachRoundProgram_run
    (edges : List (ℕ × ℕ)) (reached : List ℕ) (target : ℕ) :
    target ∈ numericDirectedReachRoundProgram.run (edges, reached) ↔
      target ∈ reached ∨
        ∃ edge ∈ edges,
          edge.1 ∈ reached ∧ edge.2 = target := by
  rw [numericDirectedReachRoundProgram_run,
    mem_dedupFramedList_run]
  simp only [List.mem_append, List.mem_flatten, List.mem_map]
  constructor
  · rintro (h | ⟨block, ⟨edge, hedge, rfl⟩, htarget⟩)
    · exact Or.inl h
    · right
      refine ⟨edge, hedge, ?_⟩
      split_ifs at htarget with hsource
      · exact ⟨hsource, (List.mem_singleton.mp htarget).symm⟩
      · simp at htarget
  · rintro (h | ⟨edge, hedge, hsource, rfl⟩)
    · exact Or.inl h
    · right
      exact ⟨[edge.2], ⟨edge, hedge, by simp [hsource]⟩,
        List.mem_singleton_self _⟩

/-- One reachability round produces a list without repetitions. -/
theorem numericDirectedReachRoundProgram_nodup
    (edges : List (ℕ × ℕ)) (reached : List ℕ) :
    (numericDirectedReachRoundProgram.run
      (edges, reached)).Nodup := by
  rw [numericDirectedReachRoundProgram_run]
  exact dedupFramedList_run_nodup N _

end SymPlGH.Bridge
