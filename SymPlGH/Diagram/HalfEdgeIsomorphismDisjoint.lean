module

public import SymPlGH.Diagram.Disjoint
public import SymPlGH.Diagram.Isomorphism

/-!
# Disjoint union of ordered half-edge isomorphisms

An isomorphism of each component induces an isomorphism of their
disjoint union, preserving signatures, local port order, both boundary
blocks, pairing and free circles.
-/

@[expose] public section

namespace SymPlGH.Diagram.HalfEdge.Isomorphism

universe u

variable {R : Type u} {d : ℕ}
variable {B₁ B₂ C₁ C₂ : Type}
variable [Fintype B₁] [DecidableEq B₁]
variable [Fintype B₂] [DecidableEq B₂]
variable [Fintype C₁] [DecidableEq C₁]
variable [Fintype C₂] [DecidableEq C₂]

/-- Identity ordered half-edge isomorphism. -/
def refl (diagram : HalfEdge R d B₁) : Isomorphism diagram diagram where
  flagEquiv := Equiv.refl _
  vertexEquiv := Equiv.refl _
  boundaryEquiv := Equiv.refl _
  attach_commutes := by
    intro flag
    cases h : diagram.attach flag <;> simp [h]
  pairing_commutes := by intro flag; rfl
  arity_eq := by intro vertex; rfl
  signature_eq := by intro vertex assignment; rfl
  portFlag_commutes := by intro vertex port; rfl
  boundaryFlag_commutes := by intro boundary; rfl
  circles_eq := rfl

/-- Componentwise isomorphisms combine under semantic disjoint union.
The component order is retained on flags, vertices and boundaries. -/
def disjointUnion
    {first₁ : HalfEdge R d B₁} {second₁ : HalfEdge R d B₂}
    {first₂ : HalfEdge R d C₁} {second₂ : HalfEdge R d C₂}
    (left : Isomorphism first₁ first₂)
    (right : Isomorphism second₁ second₂) :
    Isomorphism (first₁.disjointUnion second₁)
      (first₂.disjointUnion second₂) where
  flagEquiv := Equiv.sumCongr left.flagEquiv right.flagEquiv
  vertexEquiv := Equiv.sumCongr left.vertexEquiv right.vertexEquiv
  boundaryEquiv := Equiv.sumCongr left.boundaryEquiv right.boundaryEquiv
  attach_commutes := by
    intro flag
    cases flag with
    | inl flag =>
        cases hattach : first₁.attach flag with
        | inl vertex =>
            have h := left.attach_commutes flag
            simpa [HalfEdge.disjointUnion, hattach] using
              congrArg (fun value : first₂.Vertex ⊕ C₁ =>
                value.map
                  (Sum.inl : first₂.Vertex → first₂.Vertex ⊕ second₂.Vertex)
                  (Sum.inl : C₁ → C₁ ⊕ C₂)) h
        | inr boundary =>
            have h := left.attach_commutes flag
            simpa [HalfEdge.disjointUnion, hattach] using
              congrArg (fun value : first₂.Vertex ⊕ C₁ =>
                value.map
                  (Sum.inl : first₂.Vertex → first₂.Vertex ⊕ second₂.Vertex)
                  (Sum.inl : C₁ → C₁ ⊕ C₂)) h
    | inr flag =>
        cases hattach : second₁.attach flag with
        | inl vertex =>
            have h := right.attach_commutes flag
            simpa [HalfEdge.disjointUnion, hattach] using
              congrArg (fun value : second₂.Vertex ⊕ C₂ =>
                value.map
                  (Sum.inr : second₂.Vertex → first₂.Vertex ⊕ second₂.Vertex)
                  (Sum.inr : C₂ → C₁ ⊕ C₂)) h
        | inr boundary =>
            have h := right.attach_commutes flag
            simpa [HalfEdge.disjointUnion, hattach] using
              congrArg (fun value : second₂.Vertex ⊕ C₂ =>
                value.map
                  (Sum.inr : second₂.Vertex → first₂.Vertex ⊕ second₂.Vertex)
                  (Sum.inr : C₂ → C₁ ⊕ C₂)) h
  pairing_commutes := by
    intro flag
    cases flag with
    | inl flag => exact congrArg Sum.inl (left.pairing_commutes flag)
    | inr flag => exact congrArg Sum.inr (right.pairing_commutes flag)
  arity_eq := by
    intro vertex
    cases vertex with
    | inl vertex => exact left.arity_eq vertex
    | inr vertex => exact right.arity_eq vertex
  signature_eq := by
    intro vertex assignment
    cases vertex with
    | inl vertex => exact left.signature_eq vertex assignment
    | inr vertex => exact right.signature_eq vertex assignment
  portFlag_commutes := by
    intro vertex port
    cases vertex with
    | inl vertex => exact congrArg Sum.inl (left.portFlag_commutes vertex port)
    | inr vertex => exact congrArg Sum.inr (right.portFlag_commutes vertex port)
  boundaryFlag_commutes := by
    intro boundary
    cases boundary with
    | inl boundary =>
        exact congrArg Sum.inl (left.boundaryFlag_commutes boundary)
    | inr boundary =>
        exact congrArg Sum.inr (right.boundaryFlag_commutes boundary)
  circles_eq := by
    change first₂.circles + second₂.circles =
      first₁.circles + second₁.circles
    rw [left.circles_eq, right.circles_eq]

end SymPlGH.Diagram.HalfEdge.Isomorphism
