module

public import SymPlGH.Problem.Fielded.FieldedComponentInput
public import SymPlGH.Problem.BlackFace.BlackFaceExteriorLocalAddresses

/-!
# Local hypotheses on each paid component

The literal component has the same fielded restrictions as the
original component. Any edgeful member of that list satisfies
the connected plane-map promise used by the scheduler.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open PlanarCounting.Statement SymPlGH.TwoSorted SymPlGH
open SymPlGH.Algorithm.Pfaffian (EndpointStep)
open scoped BigOperators Classical

variable {l r : ℕ} {P : SymPlGH.TwoSorted.Presentation l r}

/-- The exact marked graph printed at one component address. -/
def fieldedEvenNumberedComponent (R : ResiduePalette P) (input : FieldedEvenInput R)
    (i : Fin input.val.graph.completionComponentParts.length) : FieldedEvenInput R := by
  let part := input.val.numberedComponent i
  let old := fieldedEvenComponent R input i
  let L := input.val.graph.numberedComponentLeftEquiv i
  let H := input.val.graph.numberedComponentRightEquiv i
  refine ⟨part,⟨⟨?_,?_⟩,?_⟩⟩
  · intro v
    have bound := old.property.1.1 (L v)
    change ((part.leftMarks v).map R.left_grade).sum % R.leftOrder =
      part.graph.val.leftDegree v % R.leftOrder
    exact (congrArg (fun marks => (marks.map R.left_grade).sum % R.leftOrder)
      (input.val.numberedComponent_leftMarks i v)).trans
      (bound.trans (congrArg (· % R.leftOrder) (input.val.numberedComponent_leftDegree i v)).symm)
  · intro v
    have bound := old.property.1.2 (H v)
    change ((part.rightMarks v).map R.right_grade).sum % R.rightOrder =
      part.graph.val.rightDegree v % R.rightOrder
    exact (congrArg (fun marks => (marks.map R.right_grade).sum % R.rightOrder)
      (input.val.numberedComponent_rightMarks i v)).trans
      (bound.trans (congrArg (· % R.rightOrder) (input.val.numberedComponent_rightDegree i v)).symm)
  · rintro (v | v)
    · change Even (part.graph.val.leftDegree v)
      exact (input.val.numberedComponent_leftDegree i v).symm ▸ old.property.2 (.inl (L v))
    · change Even (part.graph.val.rightDegree v)
      exact (input.val.numberedComponent_rightDegree i v).symm ▸ old.property.2 (.inr (H v))

/-- The paid numbered component is the literal numbered component. -/
@[simp] theorem fieldedEvenNumberedComponent_val (R : ResiduePalette P) (input : FieldedEvenInput R)
    (i : Fin input.val.graph.completionComponentParts.length) :
    (fieldedEvenNumberedComponent R input i).val = input.val.numberedComponent i := rfl

/-- The fielded value is the product over the numbered components. -/
theorem fieldedValue_eq_numberedComponentsProduct (R : ResiduePalette P) (input : FieldedEvenInput R) :
    fieldedValue P input.val =
      ∏ i : Fin input.val.graph.completionComponentParts.length,
        fieldedValue P (fieldedEvenNumberedComponent R input i).val := by
  rw [fieldedValue_eq_evenComponentsProduct R input]
  apply Finset.prod_congr rfl
  intro i _
  exact (input.val.numberedComponent_value i).symm

private theorem numberedComponent_preconnected (g : PlaneInput)
    (i : Fin g.completionComponentParts.length) :
    let h := g.numberedComponentPlaneInput i
    (h.val.toGraph (Classical.choose h.property)).Preconnected := by
  let S := g.completionComponentSelection i
  let earlier := S.code.toGraph S.code_valid
  let vertices := g.numberedComponentSiteEquiv i
  let edges := g.numberedComponentEdgeEquiv i
  have connected : earlier.Preconnected := by
    intro u v
    have path := g.completionComponentSelection_connected i u v
    rw [← Relation.reflTransGen_symmGen] at path
    apply Relation.ReflTransGen.mono _ u v path
    intro a b step
    rcases step with ⟨e,src,dst⟩ | ⟨e,src,dst⟩
    · exact ⟨e,Or.inl ⟨src,dst⟩⟩
    · exact ⟨e,Or.inr ⟨src,dst⟩⟩
  have read := connected.relabel vertices.symm edges.symm
  exact Eq.mp (congrArg MultiGraph.Preconnected (g.numberedComponent_relabel i)) read

private theorem numberedComponent_toOrdinary_preconnected (g : PlaneInput)
    (i : Fin g.completionComponentParts.length) :
    let h := (g.numberedComponentPlaneInput i).toOrdinaryInput
    (h.val.toGraph (Classical.choose h.property)).Preconnected := by
  let part := g.numberedComponentPlaneInput i
  let good := Classical.choose part.property
  change (part.val.toOrdinaryCode.toGraph (part.val.toOrdinaryCode_valid good)).Preconnected
  rw [part.val.toOrdinaryGraph_eq_relabel good]
  exact (numberedComponent_preconnected g i).relabel finSumFinEquiv part.val.edgeEquiv

private theorem preconnected_incident {V E : Type} (G : MultiGraph V E)
    (connected : G.Preconnected) (edge : E) (v : V) :
    ∃ e, G.src e = v ∨ G.dst e = v := by
  by_contra absent
  have stays (u : V) (walk : Relation.ReflTransGen G.EdgeStep v u) : u = v := by
    induction walk with
    | refl => rfl
    | tail _ step same =>
      rcases step with ⟨e,⟨src,_⟩ | ⟨_,dst⟩⟩
      · exact (absent ⟨e,Or.inl (src.trans same)⟩).elim
      · exact (absent ⟨e,Or.inr (dst.trans same)⟩).elim
  exact absent ⟨edge,Or.inl (stays _ (connected v (G.src edge)))⟩

/-- The test for a written edge guarantees that every printed site
appears at an original dart of the emitted component. -/
theorem fieldedEvenNumberedComponent_incident (R : ResiduePalette P) (input : FieldedEvenInput R)
    (i : Fin input.val.graph.completionComponentParts.length)
    (edges : 0 < (fieldedEvenNumberedComponent R input i).val.graph.val.edges.length) :
    HasOriginalIncidences (fieldedEvenNumberedComponent R input i).val.graph := by
  let part := input.val.graph.numberedComponentPlaneInput i
  let G := part.val.toGraph (Classical.choose part.property)
  change HasOriginalIncidences part
  intro v
  obtain ⟨e,src | dst⟩ := preconnected_incident G (numberedComponent_preconnected input.val.graph i)
    ⟨0,edges⟩ v
  · exact ⟨publicBlockEdgeDart part e true,(publicBlockEdgeDart_host part e true).trans src⟩
  · exact ⟨publicBlockEdgeDart part e false,(publicBlockEdgeDart_host part e false).trans dst⟩

/-- The literal edgeful component has the exact connected
rotation-map promise, with no search input supplied by the caller. -/
theorem fieldedEvenNumberedComponent_isPlane (R : ResiduePalette P) (input : FieldedEvenInput R)
    (i : Fin input.val.graph.completionComponentParts.length)
    (edges : 0 < (fieldedEvenNumberedComponent R input i).val.graph.val.edges.length) :
    (publicBlockFaceMap (fieldedEvenNumberedComponent R input i).val.graph).IsPlane := by
  let part := (fieldedEvenNumberedComponent R input i).val.graph
  let g := part.toOrdinaryInput
  let valid := Classical.choose g.property
  have ordinaryEdges : 0 < g.val.edges.length := by
    change 0 < (part.val.edges.map _).length
    rwa [List.length_map]
  have vertices : 0 < g.val.vertices :=
    (Nat.zero_le _).trans_lt ((g.val.toGraph valid).src ⟨0,ordinaryEdges⟩).isLt
  have support := g.val.sourceSupport_connected valid
    (numberedComponent_toOrdinary_preconnected input.val.graph i) vertices
  change (g.val.computedMap valid).IsPlane
  exact SymPlGH.Medial.computedRotationMap_isPlane g.val.toPlanarHomMixedCode
    ((g.val.toPlanarHomMixedCode_planarValid_iff valid).mpr (Classical.choose_spec g.property)) support
    (by simpa [PlanarCounting.Statement.GraphCode.toPlanarHomMixedCode] using ordinaryEdges)

end SymPlGH.Record
