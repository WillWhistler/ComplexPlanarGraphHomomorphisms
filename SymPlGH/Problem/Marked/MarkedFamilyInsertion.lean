module

public import PlanarHom.PlanarHeterogeneousGadgetInsertion
public import PlanarHom.PlanarEdgeOperations

/-!
# Retaining a cofacial marker under edge insertion

Substitute at all original occurrences and leave one marked edge
at its original endpoints. Its trivial one-edge template adds no
private vertex.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph PlanarHom.TwoTerminal

variable {V E : Type} [Fintype V] [Fintype E] {W F : E → Type}
    [∀ e,Fintype (W e)] [∀ e,Fintype (F e)]

/-- Inserting a family with an edge keeps planarity. -/
theorem insertFamily_withEdge_planar (G : MultiGraph V E) (H : ∀ e, TwoTerminal (W e) (F e))
    (cofacial : ∀ e, PlanarEdgeGadget (H e)) (u v : V) (marked : (G.withEdge u v).Planar) :
    ((G.insertFamily H).withEdge (.inl u) (.inl v)).Planar := by
  let Private : E ⊕ Unit → Type := Sum.elim W (fun _ => Empty)
  let Edges : E ⊕ Unit → Type := Sum.elim F (fun _ => PUnit)
  let _ : ∀ e,Finite (Private e) := by
    intro e
    cases e <;> dsimp [Private] <;> infer_instance
  let _ : ∀ e,Finite (Edges e) := by
    intro e
    cases e <;> dsimp [Edges] <;> infer_instance
  let kept : (e : E ⊕ Unit) → TwoTerminal (Private e) (Edges e) := by
    intro e
    cases e with
    | inl e => exact H e
    | inr _ => exact TwoTerminal.singleEdge
  have keptPlane (e : E ⊕ Unit) : PlanarEdgeGadget (kept e) := by
    cases e with
    | inl e => exact cofacial e
    | inr _ => exact TwoTerminal.StripDrawing.singleEdge_planarEdgeGadget
  let privateIndex : (Σ e, Private e) ≃ (Σ e,W e) := {
    toFun := fun p => by
      rcases p with ⟨e | _,w⟩
      · exact ⟨e,w⟩
      · exact Empty.elim w
    invFun := fun p => ⟨.inl p.1,p.2⟩
    left_inv := by
      rintro ⟨e | _,w⟩
      · rfl
      · exact Empty.elim w
    right_inv := by rintro ⟨e,w⟩; rfl }
  let edgeIndex : (Σ e, Edges e) ≃ (Σ e,F e) ⊕ Unit := {
    toFun := fun p => by
      rcases p with ⟨e | u,f⟩
      · exact .inl ⟨e,f⟩
      · exact .inr u
    invFun := fun
      | .inl ⟨e,f⟩ => ⟨.inl e,f⟩
      | .inr u => ⟨.inr u,PUnit.unit⟩
    left_inv := by
      rintro ⟨e | _,f⟩
      · rfl
      · change PUnit at f
        cases f
        rfl
    right_inv := by rintro (⟨e,f⟩ | _) <;> rfl }
  let incidence : IncidenceEquiv ((G.withEdge u v).insertFamily kept)
      ((G.insertFamily H).withEdge (.inl u) (.inl v)) := {
    vertex := (Equiv.refl _).sumCongr privateIndex
    edge := edgeIndex
    src_eq := by
      rintro ⟨e | _,f⟩
      · rcases h : (H e).src f with b | w
        · cases b <;> simp [insertFamily,kept,edgeIndex,insertFamilyVertex,withEdge,h]
        · simp [insertFamily,kept,edgeIndex,insertFamilyVertex,withEdge,h,privateIndex]
      · rfl
    dst_eq := by
      rintro ⟨e | _,f⟩
      · rcases h : (H e).dst f with b | w
        · cases b <;> simp [insertFamily,kept,edgeIndex,insertFamilyVertex,withEdge,h]
        · simp [insertFamily,kept,edgeIndex,insertFamilyVertex,withEdge,h,privateIndex]
      · rfl }
  exact incidence.planar_iff.mp (marked.insertFamily kept keptPlane)

end SymPlGH
