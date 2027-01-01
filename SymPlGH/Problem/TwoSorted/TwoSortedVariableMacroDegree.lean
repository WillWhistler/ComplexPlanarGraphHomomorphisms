module

public import SymPlGH.Problem.TwoSorted.TwoSortedVariableRootedMacroCode
public import SymPlGH.Problem.Rooted.RootedFamilyDegree
public import SymPlGH.Problem.Binary.BinaryLeftOpenResidue
public import SymPlGH.Problem.TwoSorted.TwoSortedDegreeBoundaryMoments

/-!
# Degrees in the numbered rooted macro graph

Every old vertex gains exactly its macro's root degree. Each new
private vertex keeps its degree in its own macro. The statements
refer to the numbering printed by the variable macro program.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.GraphCode

open PlanarCounting.Statement (toPlanarHomGraph)
open PlanarHom.MultiGraph
open SymPlGH.TwoSorted.TwinPhaseCompletionData (boundaryVertexDegree)
open scoped Classical BigOperators

variable (g : GraphCode) {same opposite : ℕ}
  (left : Fin g.leftVertices → VariableRootedBipartiteMacro same opposite)
  (right : Fin g.rightVertices → VariableRootedBipartiteMacro same opposite)
  (valid : g.Valid)

private theorem degree_as_occurrences (g : GraphCode) (valid : g.Valid) (v : ShoreVertices g) :
    boundaryVertexDegree g v = (toPlanarHomGraph (g.toGraph valid)).degree v := by
  rcases v with a | b
  · exact g.leftDegree_eq_multigraphDegree valid a
  · exact g.rightDegree_eq_multigraphDegree valid b

include valid in
/-- After attaching variable macros, an old vertex has its original degree plus the macro root
    degree. -/
theorem variableMacro_degree_old (v : ShoreVertices g) :
    boundaryVertexDegree (g.attachVariableMacroFamilies left right)
        (g.macroVertexEquiv same opposite (.inl v)) =
      boundaryVertexDegree g v + (g.variableMacroRooted left right v).degree (.inl PUnit.unit) := by
  let rename := g.variableMacroIncidenceEquiv left right valid
  calc
    _ = (toPlanarHomGraph ((g.attachVariableMacroFamilies left right).toGraph
        (g.attachVariableMacroFamilies_valid left right valid))).degree (rename.vertex (.inl v)) :=
      degree_as_occurrences _ _ _
    _ = (g.variableMacroFamilyGraph left right valid).degree (.inl v) := rename.degree_eq _
    _ = _ := by
      change ((toPlanarHomGraph (g.toGraph valid)).attachFamily id
          (g.variableMacroRooted left right)).degree (.inl v) = _
      rw [attachFamily_degree_old,degree_as_occurrences _ valid]
      simp only [id_eq]
      congr 1
      rw [Finset.sum_eq_single v]
      · exact ite_eq_left rfl
      · intro i _ different
        exact ite_eq_right different
      · intro missing
        exact (missing (Finset.mem_univ v)).elim

include valid in
/-- After attaching variable macros, a macro site has its degree in the macro. -/
theorem variableMacro_degree_private (root : ShoreVertices g) (site : Fin same ⊕ Fin opposite) :
    boundaryVertexDegree (g.attachVariableMacroFamilies left right)
        (g.macroVertexEquiv same opposite (.inr ⟨root,site⟩)) =
      (g.variableMacroRooted left right root).degree (.inr site) := by
  let rename := g.variableMacroIncidenceEquiv left right valid
  calc
    _ = (toPlanarHomGraph ((g.attachVariableMacroFamilies left right).toGraph
        (g.attachVariableMacroFamilies_valid left right valid))).degree (rename.vertex (.inr ⟨root,site⟩)) :=
      degree_as_occurrences _ _ _
    _ = (g.variableMacroFamilyGraph left right valid).degree (.inr ⟨root,site⟩) := rename.degree_eq _
    _ = _ := attachFamily_degree_new (toPlanarHomGraph (g.toGraph valid)) id
      (g.variableMacroRooted left right) root site

end SymPlGH.TwoSorted.GraphCode
