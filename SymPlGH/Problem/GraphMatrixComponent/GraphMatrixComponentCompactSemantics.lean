module

public import SymPlGH.Problem.GraphMatrixComponent.GraphMatrixComponentRawConvergence
public import Mathlib.Data.List.NodupEquivFin

/-!
# The ordered vertex fibers for compact component printing

This semantic slice selects canonical fixed-point roots and lists
each root's original vertices in increasing index order. The source-
paid writer is a separate machine construction.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

variable {n : ℕ}

/-- Root indices selected from the canonical row in original order. -/
def fixedComponentRoots (edges : List (Fin n × Fin n)) :
    List (Fin n) :=
  (List.ofFn (fun vertex : Fin n => vertex)).filter
    (fun root => decide (edgeComponentRoot edges root = root))

/-- Original vertices in one component, in original index order. -/
def compactFiberVertices (edges : List (Fin n × Fin n))
    (root : Fin n) : List (Fin n) :=
  (List.ofFn (fun vertex : Fin n => vertex)).filter
    (fun vertex => decide (edgeComponentRoot edges vertex = root))

/-- A vertex is a fixed component root exactly when it is an active component root. -/
theorem mem_fixedComponentRoots_iff
    (edges : List (Fin n × Fin n)) (root : Fin n) :
    root ∈ fixedComponentRoots edges ↔
      root ∈ activeComponentRoots edges := by
  have hfixed : root ∈ fixedComponentRoots edges ↔
      edgeComponentRoot edges root = root := by
    simp [fixedComponentRoots]
  rw [hfixed]
  constructor
  · intro hroot
    exact Finset.mem_image.mpr ⟨root, Finset.mem_univ _, hroot⟩
  · intro hroot
    obtain ⟨vertex, _, hvertex⟩ := Finset.mem_image.mp hroot
    rw [← hvertex]
    exact edgeComponentRoot_idempotent edges vertex

/-- A vertex lies in the compact fibre of a root exactly when its edge component root is that root. -/
@[simp] theorem mem_compactFiberVertices_iff
    (edges : List (Fin n × Fin n)) (root vertex : Fin n) :
    vertex ∈ compactFiberVertices edges root ↔
      edgeComponentRoot edges vertex = root := by
  simp [compactFiberVertices]

/-- The fixed root itself supplies a physically printed vertex,
including when it is isolated. -/
theorem compactFiberVertices_pos_of_active
    (edges : List (Fin n × Fin n)) (root : Fin n)
    (hroot : root ∈ activeComponentRoots edges) :
    0 < (compactFiberVertices edges root).length := by
  apply List.length_pos_of_mem (a := root)
  have hmem : root ∈ fixedComponentRoots edges :=
    (mem_fixedComponentRoots_iff edges root).mpr hroot
  have hfixed : edgeComponentRoot edges root = root := by
    simpa [fixedComponentRoots] using hmem
  exact (mem_compactFiberVertices_iff edges root root).mpr
    hfixed

/-- The compact fibre vertex list has no duplicates. -/
theorem compactFiberVertices_nodup
    (edges : List (Fin n × Fin n)) (root : Fin n) :
    (compactFiberVertices edges root).Nodup := by
  unfold compactFiberVertices
  exact List.Nodup.filter _
    (List.nodup_ofFn_ofInjective (fun _ _ h => h))

/-- The fixed component roots are distinct. -/
theorem fixedComponentRoots_nodup
    (edges : List (Fin n × Fin n)) :
    (fixedComponentRoots edges).Nodup := by
  unfold fixedComponentRoots
  exact List.Nodup.filter _
    (List.nodup_ofFn_ofInjective (fun _ _ h => h))

/-- Local indices are positions in the physically printed ordered
fiber list, so endpoint renumbering is exactly an `idxOf` scan. -/
def compactFiberEquiv
    (edges : List (Fin n × Fin n)) (root : Fin n) :
    ComponentVertex edges root ≃
      Fin (compactFiberVertices edges root).length := by
  let hsub : { vertex : Fin n //
      vertex ∈ compactFiberVertices edges root } ≃
      ComponentVertex edges root :=
    { toFun := fun vertex =>
        ⟨vertex.val,
          (mem_compactFiberVertices_iff edges root vertex.val).mp
            vertex.prop⟩
      invFun := fun vertex =>
        ⟨vertex.val,
          (mem_compactFiberVertices_iff edges root vertex.val).mpr
            vertex.prop⟩
      left_inv := by intro vertex; cases vertex; rfl
      right_inv := by intro vertex; cases vertex; rfl }
  exact hsub.symm.trans
    (List.Nodup.getEquiv (compactFiberVertices edges root)
      (compactFiberVertices_nodup edges root)).symm

/-- The compact fibre equivalence sends a vertex to its position in the list of compact fibre
    vertices. -/
@[simp] theorem compactFiberEquiv_apply_val
    (edges : List (Fin n × Fin n)) (root : Fin n)
    (vertex : ComponentVertex edges root) :
    (compactFiberEquiv edges root vertex).val =
      (compactFiberVertices edges root).idxOf vertex.val := rfl

end SymPlGH.Problem.GraphMatrix
