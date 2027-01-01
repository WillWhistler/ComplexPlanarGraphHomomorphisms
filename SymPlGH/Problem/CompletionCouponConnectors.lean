module

public import PlanarHom.FisherRootedFamily
public import PlanarHom.PlanarFaces
public import SymPlGH.Algorithm.Pfaffian.FiniteGraphWalkConnectivity

/-!
# Joining components by phase coupons

A single coupon joins two fresh vertices on opposite shores. Each
component attaches to the opposite shore from its supplied root by
one further coupon. The indexing keeps all original vertices and edge
occurrences, including isolated vertices and parallel edges.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open PlanarHom
open PlanarHom.MultiGraph
open SymPlGH.Algorithm.Pfaffian (EndpointStep)

noncomputable section

variable {I : Type*} {V E : I → Type*}

/-- The central vertices are numbered by their shores. The coupon edge
`none` is central and the coupon edge `some i` joins component `i`. -/
def completionCouponGraph (components : ∀ i, MultiGraph (V i) (E i))
    (roots : ∀ i, V i) (rightShore : ∀ i, V i → Bool) :
    MultiGraph (Bool ⊕ Sigma V) (Option I ⊕ Sigma E) where
  src
    | .inl none => .inl false
    | .inl (some i) => if rightShore i (roots i) then .inl false else .inr ⟨i, roots i⟩
    | .inr ⟨i, e⟩ => .inr ⟨i, (components i).src e⟩
  dst
    | .inl none => .inl true
    | .inl (some i) => if rightShore i (roots i) then .inr ⟨i, roots i⟩ else .inl true
    | .inr ⟨i, e⟩ => .inr ⟨i, (components i).dst e⟩

private def centralEdge : MultiGraph Bool PUnit.{1} where
  src _ := false
  dst _ := true

private theorem centralEdge_planar : centralEdge.Planar := by
  let iso : IncidenceEquiv TwoTerminal.singleEdge centralEdge :=
    { vertex := sumEmptyEquiv Bool Empty
      edge := Equiv.refl _
      src_eq := fun _ => rfl
      dst_eq := fun _ => rfl }
  exact iso.planar_iff.mp TwoTerminal.StripDrawing.singleEdge_planarEdgeGadget.planar

private def rootedLink (rightRoot : Bool) : RootedGraph PUnit.{1} PUnit.{1} where
  src _ := if rightRoot then .inl PUnit.unit else .inr PUnit.unit
  dst _ := if rightRoot then .inr PUnit.unit else .inl PUnit.unit

private def rootedLinkVertexEquiv (rightRoot : Bool) : Bool ≃ (PUnit.{1} ⊕ PUnit.{1}) where
  toFun b := if b = rightRoot then .inr PUnit.unit else .inl PUnit.unit
  invFun := Sum.elim (fun _ => !rightRoot) (fun _ => rightRoot)
  left_inv := by intro b; cases rightRoot <;> cases b <;> rfl
  right_inv := by rintro (⟨⟩ | ⟨⟩) <;> cases rightRoot <;> rfl

private theorem rootedLink_planar (rightRoot : Bool) : (rootedLink rightRoot).Planar := by
  let iso : IncidenceEquiv centralEdge (rootedLink rightRoot) :=
    { vertex := rootedLinkVertexEquiv rightRoot
      edge := Equiv.refl _
      src_eq := by intro _; cases rightRoot <;> rfl
      dst_eq := by intro _; cases rightRoot <;> rfl }
  exact iso.planar_iff.mp centralEdge_planar

private def rootComplementEquiv {A : Type*} (root : A) :
    (PUnit ⊕ {v : A // v ≠ root}) ≃ A := by
  classical
  exact
    { toFun := Sum.elim (fun _ => root) Subtype.val
      invFun := fun v => if h : v = root then .inl PUnit.unit else .inr ⟨v, h⟩
      left_inv := by
        rintro (⟨⟩ | ⟨v, hv⟩)
        · simp
        · simp [hv]
      right_inv := by
        intro v
        by_cases hv : v = root
        · simp [hv]
        · simp [hv] }

private def componentWithCoupon {A B : Type*} (G : MultiGraph A B)
    (root : A) (rightRoot : Bool) : RootedGraph A (PUnit.{1} ⊕ B) where
  src
    | .inl _ => if rightRoot then .inl PUnit.unit else .inr root
    | .inr e => .inr (G.src e)
  dst
    | .inl _ => if rightRoot then .inr root else .inl PUnit.unit
    | .inr e => .inr (G.dst e)

private theorem componentWithCoupon_planar {A B : Type*} [Finite A] [Finite B]
    (G : MultiGraph A B) (plane : G.Planar) (root : A) (rightRoot : Bool) :
    (componentWithCoupon G root rightRoot).Planar := by
  let split := rootComplementEquiv root
  let rooted := G.reindex split.symm (Equiv.refl B)
  let vertex : ((PUnit ⊕ PUnit) ⊕ {v : A // v ≠ root}) ≃ (PUnit ⊕ A) :=
    (Equiv.sumAssoc _ _ _).trans (Equiv.sumCongr (Equiv.refl _) split)
  have identify (v : PUnit ⊕ {v : A // v ≠ root}) :
      vertex (attachRootedVertex (.inr PUnit.unit) v) = .inr (split v) := by
    rcases v with (⟨⟩ | ⟨v, hv⟩) <;> rfl
  let iso : IncidenceEquiv ((rootedLink rightRoot).attachRooted rooted (.inr PUnit.unit))
      (componentWithCoupon G root rightRoot) :=
    { vertex := vertex
      edge := Equiv.refl _
      src_eq := by
        rintro (⟨⟩ | e)
        · cases rightRoot <;> rfl
        · change .inr (G.src e) = vertex (attachRootedVertex (.inr PUnit.unit) (split.symm (G.src e)))
          rw [identify, split.apply_symm_apply]
      dst_eq := by
        rintro (⟨⟩ | e)
        · cases rightRoot <;> rfl
        · change .inr (G.dst e) = vertex (attachRootedVertex (.inr PUnit.unit) (split.symm (G.dst e)))
          rw [identify, split.apply_symm_apply] }
  exact iso.planar_iff.mp ((rootedLink_planar rightRoot).attachRooted
    ((G.reindexEquiv split.symm (Equiv.refl B)).planar_iff.mp plane) (.inr PUnit.unit))

private def completionCouponEdgeEquiv :
    (PUnit.{1} ⊕ (Σ i, PUnit.{1} ⊕ E i)) ≃ (Option I ⊕ Sigma E) where
  toFun
    | .inl _ => .inl none
    | .inr ⟨i, .inl _⟩ => .inl (some i)
    | .inr ⟨i, .inr e⟩ => .inr ⟨i, e⟩
  invFun
    | .inl none => .inl PUnit.unit
    | .inl (some i) => .inr ⟨i, .inl PUnit.unit⟩
    | .inr ⟨i, e⟩ => .inr ⟨i, .inr e⟩
  left_inv := by rintro (⟨⟩ | ⟨i, ⟨⟩ | e⟩) <;> rfl
  right_inv := by rintro ((_ | i) | ⟨i, e⟩) <;> rfl

/-- Each supplied planar component can be joined at any chosen vertex.
The proof uses finite rooted attachment and an incidence equivalence. -/
theorem completionCouponGraph_planar [Fintype I] [∀ i, Fintype (V i)] [∀ i, Fintype (E i)]
    (components : ∀ i, MultiGraph (V i) (E i)) (plane : ∀ i, (components i).Planar)
    (roots : ∀ i, V i) (rightShore : ∀ i, V i → Bool) :
    (completionCouponGraph components roots rightShore).Planar := by
  let attachAt (i : I) := !(rightShore i (roots i))
  let attached (i : I) := componentWithCoupon (components i) (roots i) (rightShore i (roots i))
  let iso : IncidenceEquiv (centralEdge.attachFamily attachAt attached)
      (completionCouponGraph components roots rightShore) :=
    { vertex := Equiv.refl _
      edge := completionCouponEdgeEquiv
      src_eq := by
        rintro (⟨⟩ | ⟨i, ⟨⟩ | e⟩)
        · rfl
        · cases h : rightShore i (roots i) <;>
            simp [completionCouponEdgeEquiv, completionCouponGraph, attachFamily,
              attachFamilyVertex, attached, componentWithCoupon, attachAt, h]
        · rfl
      dst_eq := by
        rintro (⟨⟩ | ⟨i, ⟨⟩ | e⟩)
        · rfl
        · cases h : rightShore i (roots i) <;>
            simp [completionCouponEdgeEquiv, completionCouponGraph, attachFamily,
              attachFamilyVertex, attached, componentWithCoupon, attachAt, h]
        · rfl }
  exact iso.planar_iff.mp (centralEdge_planar.attachFamily attachAt attached
    (fun i => componentWithCoupon_planar (components i) (plane i) (roots i) (rightShore i (roots i))))

private theorem completionCouponGraph_componentWalk
    (components : ∀ i, MultiGraph (V i) (E i))
    (roots : ∀ i, V i) (rightShore : ∀ i, V i → Bool)
    (i : I) {u v : V i}
    (walk : Relation.EqvGen (EndpointStep (components i).src (components i).dst) u v) :
    Relation.EqvGen (EndpointStep (completionCouponGraph components roots rightShore).src
      (completionCouponGraph components roots rightShore).dst) (.inr ⟨i, u⟩) (.inr ⟨i, v⟩) := by
  induction walk with
  | rel u v step =>
    obtain ⟨e, hs, ht⟩ := step
    exact .rel _ _ ⟨.inr ⟨i, e⟩, by simp [completionCouponGraph, hs], by simp [completionCouponGraph, ht]⟩
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- The coupon graph is connected whenever every component is
connected to its supplied root. This uses labelled edge occurrences. -/
theorem completionCouponGraph_connectedToCenter
    (components : ∀ i, MultiGraph (V i) (E i))
    (roots : ∀ i, V i) (rightShore : ∀ i, V i → Bool)
    (connected : ∀ i v, Relation.EqvGen
      (EndpointStep (components i).src (components i).dst) v (roots i))
    (v : Bool ⊕ Sigma V) :
    Relation.EqvGen (EndpointStep (completionCouponGraph components roots rightShore).src
      (completionCouponGraph components roots rightShore).dst) v (.inl false) := by
  let G := completionCouponGraph components roots rightShore
  have centers : Relation.EqvGen (EndpointStep G.src G.dst) (.inl true) (.inl false) :=
    .symm _ _ (.rel _ _ ⟨.inl none, rfl, rfl⟩)
  have rootPath (i : I) :
      Relation.EqvGen (EndpointStep G.src G.dst) (.inr ⟨i, roots i⟩) (.inl false) := by
    cases h : rightShore i (roots i)
    · exact .trans _ _ _ (.rel _ _ ⟨.inl (some i), by simp [G, completionCouponGraph, h],
        by simp [G, completionCouponGraph, h]⟩) centers
    · exact .symm _ _ (.rel _ _ ⟨.inl (some i), by simp [G, completionCouponGraph, h],
        by simp [G, completionCouponGraph, h]⟩)
  rcases v with (center | ⟨i, v⟩)
  · cases center
    · exact .refl _
    · exact centers
  · exact .trans _ _ _ (completionCouponGraph_componentWalk components roots rightShore i (connected i v))
      (rootPath i)

end
end SymPlGH.TwoSorted
