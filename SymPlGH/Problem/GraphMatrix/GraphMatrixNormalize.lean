module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixComponents

/-!
# Normal form for public fixed-matrix graph codes

The binary one-relation CSP validator guarantees that every stored
constraint is exactly a pair of in-range vertex indices. Extracting
those pairs and rebuilding the code recovers the original public input.
This makes edge-list graph algebra applicable to every validated input,
not just codes constructed with `ofEdges`.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

/-- The ordered edge occurrences of a validated public graph code. -/
def edgesOfCode (code : Code) :
    List (Fin code.val.variableCount × Fin code.val.variableCount) :=
  List.ofFn fun index : Fin code.val.constraints.length =>
    (code.val.variableAt code.prop index ⟨0, by simp [binaryFamily]⟩,
     code.val.variableAt code.prop index ⟨1, by simp [binaryFamily]⟩)

/-- A graph code has one edge per constraint. -/
@[simp] theorem edgesOfCode_length (code : Code) :
    (edgesOfCode code).length = code.val.constraints.length := by
  simp [edgesOfCode]

/-- Extracting edge pairs and rebuilding them gives the same validated
public graph code, including its declared isolated vertices. -/
theorem ofEdges_edgesOfCode (code : Code) :
    ofEdges code.val.variableCount (edgesOfCode code) = code := by
  apply Subtype.ext
  apply CSP.RawInstance.ext
  · rfl
  · change (edgesOfCode code).map (fun edge =>
        ({ label := 0, scope := [edge.1.val, edge.2.val] } :
          CSP.RawConstraint)) = code.val.constraints
    rw [code.val.constraints_eq_ofFn_constraintAt]
    simp only [edgesOfCode, List.map_ofFn]
    congr 1
    funext index
    apply CSP.RawConstraint.ext
    · change 0 = (code.val.constraintAt index).label
      have hlabel :=
        (code.val.constraint_at_well_formed code.prop index).label_lt
      simp [binaryFamily] at hlabel
      omega
    · change [
        (code.val.variableAt code.prop index ⟨0, by simp [binaryFamily]⟩).val,
        (code.val.variableAt code.prop index ⟨1, by simp [binaryFamily]⟩).val] =
          (code.val.constraintAt index).scope
      rw [code.val.constraintAt_scope_eq_ofFn_variableAt code.prop index]
      simp [binaryFamily, List.ofFn_succ]

end SymPlGH.Problem.GraphMatrix
