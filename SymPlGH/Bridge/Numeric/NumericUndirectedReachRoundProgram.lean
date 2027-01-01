module

public import SymPlGH.Bridge.Finite.FiniteTrainFamilyShoreMixedNumericCutFilter
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.FramedListDedup

/-!
# One costed reachability round in a numeric undirected multigraph

Edges are a physically framed list of endpoint pairs. A round scans every
edge against the current reached row, appends either endpoint when the
other is reached, and removes duplicates. Self-links, parallel edges,
empty edge lists and malformed numeric endpoint values are allowed.
Iteration and the connection to native identity components are separate.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev NumericUndirectedReachRoundProgram.N := natBitEncoding
open NumericUndirectedReachRoundProgram
abbrev NumericUndirectedReachRoundProgram.Row := listBitEncoding N
abbrev NumericUndirectedReachRoundProgram.Edge := prodBitEncoding N N
abbrev NumericUndirectedReachRoundProgram.Edges := listBitEncoding Edge
abbrev NumericUndirectedReachRoundProgram.ClientInput := prodBitEncoding Row Edge
abbrev NumericUndirectedReachRoundProgram.State := prodBitEncoding Edges Row

/-- From one edge, emit every endpoint newly justified by the current
reached row. The two singleton candidates are created only from fields
already present in the encoded edge. -/
noncomputable def numericUndirectedEdgeNeighborsProgram :
    Program (List ℕ × (ℕ × ℕ)) (List ℕ)
      ClientInput Row := by
  let reached := projectFirst Row Edge
  let edge := projectSecond Row Edge
  let first := (projectFirst N N).comp edge
  let second := (projectSecond N N).comp edge
  let firstReached := numericCutIndexContainsProgram.comp
    (reached.fanout first)
  let secondReached := numericCutIndexContainsProgram.comp
    (reached.fanout second)
  let empty := constant ClientInput Row []
  let outgoing := (selectByBool Row).comp
    (firstReached.fanout
      (((singletonFramedList N).comp second).fanout empty))
  let incoming := (selectByBool Row).comp
    (secondReached.fanout
      (((singletonFramedList N).comp first).fanout empty))
  exact (appendFramedList N).comp (outgoing.fanout incoming)

/-- The neighbour program returns the other endpoint of an edge with a reached endpoint. -/
@[simp] theorem numericUndirectedEdgeNeighborsProgram_run
    (reached : List ℕ) (first second : ℕ) :
    numericUndirectedEdgeNeighborsProgram.run
        (reached, (first, second)) =
      (if first ∈ reached then [second] else []) ++
        (if second ∈ reached then [first] else []) := by
  simp [numericUndirectedEdgeNeighborsProgram]

/-- One standard polynomial-time TM2 round of symmetric edge closure.
The reached row is retained as a framed list and each edge is scanned
once, with the membership test charged to the complete encoded state. -/
noncomputable def numericUndirectedReachRoundProgram :
    Program (List (ℕ × ℕ) × List ℕ) (List ℕ)
      State Row := by
  let edges := projectFirst Edges Row
  let reached := projectSecond Edges Row
  let blocks := (retainedWordRow numericUndirectedEdgeNeighborsProgram).comp
    (reached.fanout edges)
  let neighbors := (flattenFramedList N).comp blocks
  let appended := (appendFramedList N).comp
    (reached.fanout neighbors)
  exact (dedupFramedList N).comp appended

/-- One undirected reachability round adds the neighbours of reached vertices, without duplicates. -/
@[simp] theorem numericUndirectedReachRoundProgram_run
    (edges : List (ℕ × ℕ)) (reached : List ℕ) :
    numericUndirectedReachRoundProgram.run (edges, reached) =
      (dedupFramedList N).run
        (reached ++ (edges.map fun edge =>
          (if edge.1 ∈ reached then [edge.2] else []) ++
            (if edge.2 ∈ reached then [edge.1] else [])).flatten) := by
  simp only [numericUndirectedReachRoundProgram,
    Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, retainedWordRow_run,
    flattenFramedList_run, appendFramedList_run]
  have hmap :
      (edges.map fun entry =>
        numericUndirectedEdgeNeighborsProgram.run (reached, entry)) =
      edges.map fun edge =>
        (if edge.1 ∈ reached then [edge.2] else []) ++
          (if edge.2 ∈ reached then [edge.1] else []) := by
    apply List.map_congr_left
    intro edge _
    rcases edge with ⟨first, second⟩
    exact numericUndirectedEdgeNeighborsProgram_run reached first second
  rw [hmap]

/-- Exact one-round adjacency semantics, independent of edge order or
duplicate edge labels. -/
theorem mem_numericUndirectedReachRoundProgram_run
    (edges : List (ℕ × ℕ)) (reached : List ℕ) (target : ℕ) :
    target ∈ numericUndirectedReachRoundProgram.run (edges, reached) ↔
      target ∈ reached ∨
        (∃ edge ∈ edges,
          (edge.1 ∈ reached ∧ edge.2 = target) ∨
            (edge.2 ∈ reached ∧ edge.1 = target)) := by
  rw [numericUndirectedReachRoundProgram_run,
    mem_dedupFramedList_run]
  simp only [List.mem_append, List.mem_flatten, List.mem_map]
  constructor
  · rintro (h | ⟨block, ⟨edge, hedge, rfl⟩, htarget⟩)
    · exact Or.inl h
    · right
      refine ⟨edge, hedge, ?_⟩
      simp only [List.mem_append] at htarget
      rcases htarget with hfirst | hsecond
      · split_ifs at hfirst with hreach
        · exact Or.inl ⟨hreach, (List.mem_singleton.mp hfirst).symm⟩
        · simp at hfirst
      · split_ifs at hsecond with hreach
        · exact Or.inr ⟨hreach, (List.mem_singleton.mp hsecond).symm⟩
        · simp at hsecond
  · rintro (h | ⟨edge, hedge, hcase⟩)
    · exact Or.inl h
    · right
      refine ⟨(if edge.1 ∈ reached then [edge.2] else []) ++
        (if edge.2 ∈ reached then [edge.1] else []),
          ⟨edge, hedge, rfl⟩, ?_⟩
      rcases hcase with ⟨hreach, rfl⟩ | ⟨hreach, rfl⟩
      · exact List.mem_append.mpr (Or.inl (by simp [hreach]))
      · exact List.mem_append.mpr (Or.inr (by simp [hreach]))

/-- Every reached row after a round is duplicate-free. -/
theorem numericUndirectedReachRoundProgram_nodup
    (edges : List (ℕ × ℕ)) (reached : List ℕ) :
    (numericUndirectedReachRoundProgram.run
      (edges, reached)).Nodup := by
  rw [numericUndirectedReachRoundProgram_run]
  exact dedupFramedList_run_nodup N _

end SymPlGH.Bridge
