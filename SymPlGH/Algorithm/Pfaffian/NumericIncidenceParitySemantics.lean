module

public import SymPlGH.Algorithm.Pfaffian.NumericIncidenceParitySolve

/-!
# Vertex-incidence parity on numeric finite graphs

The target-parity list fixes the vertex domain `Fin targets.length`.
The edge table is ordered; each pair gives two endpoint numbers. Equal
endpoints cancel automatically over two-element parity, and out-of-range
endpoints contribute to no vertex equation. The external validity
hypothesis `endpoint < targets.length` can be imposed by applications.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

/-- The coefficient of one edge in the parity equation at a vertex.
Both ends of a loop contribute and hence cancel. -/
def numericIncidenceBit (vertex : ℕ) (edge : ℕ × ℕ) : Bool :=
  decide (edge.1 = vertex) ^^ decide (edge.2 = vertex)

/-- One equation in the numeric vertex-incidence system. -/
def numericIncidenceRow (edges : List (ℕ × ℕ))
    (vertex : ℕ) (target : Bool) : BoolParityRow :=
  (edges.map (numericIncidenceBit vertex), target)

/-- Every vertex contributes exactly one row, in numeric order. -/
def numericIncidenceRows (targets : List Bool)
    (edges : List (ℕ × ℕ)) : List BoolParityRow :=
  targets.mapIdx fun vertex bit => numericIncidenceRow edges vertex bit

/-- The explicit parity criterion solved by the Boolean basis algorithm. -/
def NumericIncidenceSolution (targets : List Bool)
    (edges : List (ℕ × ℕ)) (toggles : List Bool) : Prop :=
  toggles.length = edges.length ∧
    ∀ vertex : Fin targets.length,
      boolDot (edges.map (numericIncidenceBit vertex.val)) toggles =
        targets[vertex.val]

/-- A uniform finite Boolean solver for vertex-incidence equations. -/
def solveNumericIncidenceParity (targets : List Bool)
    (edges : List (ℕ × ℕ)) : Option (List Bool) :=
  boolSolveRows edges.length (numericIncidenceRows targets edges)

/-- Every numeric incidence row has one coefficient per input edge. -/
theorem numericIncidenceRows_width
    (targets : List Bool) (edges : List (ℕ × ℕ)) :
    ∀ row ∈ numericIncidenceRows targets edges,
      row.1.length = edges.length := by
  intro row hmem
  obtain ⟨index, hindex, heq⟩ :=
    List.mem_mapIdx.mp hmem
  rw [← heq]
  simp [numericIncidenceRow]

/-- Every returned toggle row has one bit per edge and solves every
vertex equation, including loop cancellation. -/
theorem solveNumericIncidenceParity_sound
    (targets : List Bool) (edges : List (ℕ × ℕ))
    (toggles : List Bool)
    (hresult : solveNumericIncidenceParity targets edges =
      some toggles) :
    NumericIncidenceSolution targets edges toggles := by
  have h := boolSolveRows_sound edges.length
    (numericIncidenceRows targets edges)
    (numericIncidenceRows_width targets edges)
    toggles hresult
  refine ⟨h.1, ?_⟩
  intro vertex
  have hmem : numericIncidenceRow edges vertex.val
      targets[vertex.val] ∈ numericIncidenceRows targets edges := by
    apply List.mem_mapIdx.mpr
    exact ⟨vertex.val, vertex.isLt, rfl⟩
  exact h.2 _ hmem

/-- Returning `none` is a proof of unsatisfiability of the complete
numeric incidence system. -/
theorem solveNumericIncidenceParity_none_no_solution
    (targets : List Bool) (edges : List (ℕ × ℕ))
    (hresult : solveNumericIncidenceParity targets edges = none) :
    ¬∃ toggles, NumericIncidenceSolution targets edges toggles := by
  have hnone := boolSolveRows_none_no_solution edges.length
    (numericIncidenceRows targets edges)
    (numericIncidenceRows_width targets edges)
    hresult
  rintro ⟨toggles, hsolution⟩
  apply hnone
  refine ⟨toggles, hsolution.1, ?_⟩
  intro row hmem
  obtain ⟨index, hindex, heq⟩ := List.mem_mapIdx.mp hmem
  rw [← heq]
  exact hsolution.2 ⟨index, hindex⟩

end SymPlGH.Algorithm.Pfaffian
