module

public import SymPlGH.Problem.TwoSortedProjection.TwoSortedProjectionOpenCellGeometry
public import PlanarHom.TwoTerminalSeriesDegree

/-!
# Alternating cycles made from bundles

The cycle has one edge directly between the terminals and an odd
path of bundles. Along the path the sizes alternate between
`period - 1` and one. Every incidence degree, including the terminal
degree, is exactly `period`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom PlanarHom.TwoTerminal

/-- A typed strip path that begins and ends with a bundle of
`period - 1` edges. Its interior vertices have degree `period`. -/
structure AlternatingPhasePath (period : ℕ) where
  Private : Type
  Edges : Type
  privateFinite : Fintype Private
  edgeFinite : Fintype Edges
  graph : TwoTerminal Private Edges
  typed : ShoreTyped graph true false
  strip : graph.StripDrawing
  terminalDegree : letI := edgeFinite
    ∀ b : Bool, graph.degree (.inl b) = period - 1
  privateDegree : letI := edgeFinite
    ∀ a : Private, graph.degree (.inr a) = period

namespace AlternatingPhasePath

def stepGraph (period : ℕ) :=
  (TwoTerminal.parallelEdges (period - 1)).series (TwoTerminal.parallelEdges 1)

/-- Extend the path on the left by a conjugate bundle and a single
edge, with the original endpoint now a private vertex. -/
def prepend {period : ℕ} (positive : 0 < period) (tail : AlternatingPhasePath period) :
    AlternatingPhasePath period := by
  letI := tail.privateFinite
  letI := tail.edgeFinite
  let g := stepGraph period
  have start : g.degree (.inl false) = period - 1 := by
    simpa [g, stepGraph, seriesLeft] using
      (degree_seriesLeft (TwoTerminal.parallelEdges (period - 1))
        (TwoTerminal.parallelEdges 1) (.inl false))
  have finish : g.degree (.inl true) = 1 := by
    simpa [g, stepGraph, seriesRight] using
      (degree_seriesRight (TwoTerminal.parallelEdges (period - 1))
        (TwoTerminal.parallelEdges 1) (.inl true))
  have centre : g.degree (.inr (.inl PUnit.unit)) = period := by
    change ((TwoTerminal.parallelEdges (period - 1)).series
      (TwoTerminal.parallelEdges 1)).degree (seriesLeft (.inl true)) = _
    rw [degree_seriesLeft]
    simp [Nat.sub_add_cancel positive]
  refine {
    Private := PUnit ⊕ ((PUnit ⊕ (Empty ⊕ Empty)) ⊕ tail.Private)
    Edges := (Fin (period - 1) ⊕ Fin 1) ⊕ tail.Edges
    privateFinite := inferInstance
    edgeFinite := inferInstance
    graph := g.series tail.graph
    typed := ((ShoreTyped.parallelEdges (period - 1) true).series
      (ShoreTyped.parallelEdges 1 false)).series tail.typed
    strip := ((StripDrawing.parallelEdges (period - 1)).series
      (StripDrawing.parallelEdges 1)).series tail.strip
    terminalDegree := ?_
    privateDegree := ?_
  }
  · intro b
    cases b
    · simpa [seriesLeft, start] using degree_seriesLeft g tail.graph (.inl false)
    · simpa [seriesRight, tail.terminalDegree] using degree_seriesRight g tail.graph (.inl true)
  · rintro (joint | (middle | impossible) | a)
    · cases joint
      have read := degree_seriesLeft g tail.graph (.inl true)
      simp only [seriesLeft, finish, tail.terminalDegree, ite_true] at read
      rw [read, add_comm, Nat.sub_add_cancel positive]
    · cases middle
      simpa [seriesLeft, centre] using
        degree_seriesLeft g tail.graph (.inr (.inl PUnit.unit))
    · exact impossible.elim Empty.elim Empty.elim
    · simpa [seriesRight, tail.privateDegree] using
        degree_seriesRight g tail.graph (.inr a)

/-- A path with `n` positive occurrences between its `n + 1`
conjugate bundles. -/
def build {period : ℕ} (positive : 0 < period) : ℕ → AlternatingPhasePath period
  | 0 => {
    Private := Empty
    Edges := Fin (period - 1)
    privateFinite := inferInstance
    edgeFinite := inferInstance
    graph := TwoTerminal.parallelEdges (period - 1)
    typed := ShoreTyped.parallelEdges (period - 1) true
    strip := StripDrawing.parallelEdges (period - 1)
    terminalDegree := degree_parallelEdges_terminal _
    privateDegree := fun a => a.elim
  }
  | n + 1 => (build positive n).prepend positive

/-- Close the alternating path by a direct edge between its
distinct terminals. -/
def cycle {period : ℕ} (path : AlternatingPhasePath period) :
    TwoTerminal (Empty ⊕ path.Private) (Fin 1 ⊕ path.Edges) :=
  (TwoTerminal.parallelEdges 1).parallel path.graph

end AlternatingPhasePath

end SymPlGH.TwoSorted
