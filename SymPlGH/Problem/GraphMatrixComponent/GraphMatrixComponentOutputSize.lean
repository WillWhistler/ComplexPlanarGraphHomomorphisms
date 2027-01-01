module

public import SymPlGH.Problem.GraphMatrixComponent.GraphMatrixComponentPositiveListProgram

/-!
# Source-paid size of the compact component-code list

The key combinatorial obligation is that each stored edge occurrence
is printed under one canonical root. This file first isolates the
finite-list partition identity used by that count.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

/-- The physical origin row contains exactly the vertices of the
selected canonical component. -/
theorem compactFiberOrigins_mem_iff {n : ℕ}
    (edges : List (Fin n × Fin n)) (root vertex : Fin n) :
    vertex.val ∈ (compactFiberVertices edges root).map Fin.val ↔
      edgeComponentRoot edges vertex = root := by
  constructor
  · intro hmem
    obtain ⟨selected, hselected, hvalue⟩ := List.mem_map.mp hmem
    have hsame : selected = vertex := Fin.ext hvalue
    subst selected
    exact (mem_compactFiberVertices_iff edges root vertex).mp hselected
  · intro hroot
    exact List.mem_map.mpr
      ⟨vertex,
        (mem_compactFiberVertices_iff edges root vertex).mpr hroot,
        rfl⟩

end SymPlGH.Problem.GraphMatrix
