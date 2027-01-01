module

public import SymPlGH.Problem.Ordered.OrderedGraphDisk
public import SymPlGH.Problem.Balanced.BalancedTemplateSubstitution
public import PlanarHom.ColoredEdgeGadgetJointReduction

/-!
# Register an ordered disk as a numbered charge-balanced template

Number the private vertices and the edge occurrences. The template
retains the original ordered ports and its named coefficient labels.
Balance is required at all vertices, including the ports.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph PlanarHom.FixedGadgetNetwork
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open scoped Classical BigOperators Matrix

/-- A fixed template with its ordered boundary drawing and one palette
index for each directed edge occurrence. -/
structure OrderedBalancedTemplate {b : ℕ} (charge : Fin b → ℤ) (n : ℕ) where
  privateCount : ℕ
  edgeCount : ℕ
  graph : MultiGraph (Fin n ⊕ Fin privateCount) (Fin edgeCount)
  drawing : OrderedBoundaryDrawing graph
  label : Fin edgeCount → Fin b
  balanced : ∀ v, chargeDivergence graph (charge ∘ label) v = 0

namespace OrderedBalancedTemplate

variable {b n : ℕ} {charge : Fin b → ℤ}

/-- The numbered template of an ordered charge-balanced disk. -/
def template (D : OrderedBalancedTemplate charge n) : Template := ofColoredFinGraph D.graph D.label

/-- The template of an ordered balanced template has `n` boundary vertices. -/
@[simp] theorem template_boundary (D : OrderedBalancedTemplate charge n) : D.template.boundary = n := rfl

/-- The registered template has no unaries. -/
@[simp] theorem template_unaries (D : OrderedBalancedTemplate charge n) : D.template.unaries = [] := rfl

/-- The code of an ordered balanced template is valid. -/
theorem valid (D : OrderedBalancedTemplate charge n) : D.template.code.Valid b 0 :=
  ofColoredFinGraph_valid D.graph D.label

/-- The value of an ordered balanced template is its boundary value. -/
theorem value_eq {C K : Type} [Fintype C] [CommSemiring K]
    (D : OrderedBalancedTemplate charge n) (M : Fin b → Matrix C C K) (pins : Fin n → C) :
    templateSignature D.template M Fin.elim0 pins =
      boundaryGraphValue D.graph (fun e => M (D.label e)) (fun _ => 1) pins := by
  change (∑ η : Fin D.privateCount → C,
    factor (ofColoredFinGraph D.graph D.label).code M Fin.elim0 (mergeColor pins η)) = _
  unfold boundaryGraphValue
  have enumeration :
      @Pi.instFintype (Fin D.privateCount) (fun _ => C) (fun a b => Classical.propDecidable (a = b)) _ _ =
      @Pi.instFintype (Fin D.privateCount) (fun _ => C) (instDecidableEqFin _) _ _ := Subsingleton.elim _ _
  rw [enumeration]
  apply Finset.sum_congr rfl
  intro y _
  rw [ofColoredFinGraph_factor]
  simp

variable {V E : Type} [Fintype V] [Fintype E]

/-- Number private vertices and edges while fixing each exposed vertex. -/
def ofDrawing (G : MultiGraph (Fin n ⊕ V) E) (D : OrderedBoundaryDrawing G)
    (label : E → Fin b) (balance : ∀ v, chargeDivergence G (charge ∘ label) v = 0) :
    OrderedBalancedTemplate charge n := by
  let v := Fintype.equivFin V
  let e := Fintype.equivFin E
  let vertices := (Equiv.refl (Fin n)).sumCongr v
  let H := G.reindex vertices e
  let number := G.reindexEquiv vertices e
  let drawing := D.drawing.transport number
  let ord : OrderedBoundaryDrawing H := ⟨drawing,D.boundaryAxis,D.boundaryOrder,
    fun j => D.privateVertices (v.symm j),fun j => D.privateCurves (e.symm j)⟩
  let chosen := label ∘ e.symm
  refine ⟨_,_,H,ord,chosen,?_⟩
  intro w
  obtain ⟨u,rfl⟩ := number.vertex.surjective w
  rw [chargeDivergence_incidenceEquiv number (charge ∘ label) (charge ∘ chosen)
    (fun i => by simp [number,reindexEquiv,chosen]), balance]

end OrderedBalancedTemplate

namespace OrderedGraphDisk

variable {C K L : Type} [Fintype C] [Field K] [Field L] {b n : ℕ}
variable {conj : L →+* L} {tables : Set (Matrix C C L)}

end OrderedGraphDisk
end SymPlGH
