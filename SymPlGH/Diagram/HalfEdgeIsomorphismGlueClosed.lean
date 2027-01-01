module

public import SymPlGH.Diagram.HalfEdgeIsomorphismGlueCarriers

/-!
# Closed-edge gluing preserves ordered half-edge isomorphisms

When the two selected boundary flags already form an edge, gluing
removes it and adds one free circle. The survivor equivalences carry
the original isomorphism through this operation.
-/

@[expose] public section

namespace SymPlGH.Diagram.HalfEdge.Isomorphism

universe u

variable {R : Type u} {d : ℕ}
variable {B C : Type}
variable [Fintype B] [DecidableEq B]
variable [Fintype C] [DecidableEq C]
variable {first : HalfEdge R d B} {second : HalfEdge R d C}

/-- An isomorphism preserves whether the selected boundary flags
are paired to each other. -/
theorem closedPair_iff
    (iso : Isomorphism first second) (left right : B) :
    first.pairing (first.boundaryFlag left) =
        first.boundaryFlag right ↔
      second.pairing
          (second.boundaryFlag (iso.boundaryEquiv left)) =
        second.boundaryFlag (iso.boundaryEquiv right) := by
  rw [iso.boundaryFlag_commutes left,
    iso.boundaryFlag_commutes right,
    iso.pairing_commutes (first.boundaryFlag left)]
  exact iso.flagEquiv.injective.eq_iff.symm

/-- Gluing a boundary edge into a free circle preserves the complete
ordered half-edge isomorphism. -/
noncomputable def gluePairClosed
    (iso : Isomorphism first second) (left right : B)
    (hclosed : first.pairing (first.boundaryFlag left) =
      first.boundaryFlag right) :
    Isomorphism (first.gluePairClosed left right hclosed)
      (second.gluePairClosed
        (iso.boundaryEquiv left) (iso.boundaryEquiv right)
        ((iso.closedPair_iff left right).mp hclosed)) where
  flagEquiv := survivingFlagEquiv iso left right
  vertexEquiv := iso.vertexEquiv
  boundaryEquiv := survivingBoundaryEquiv iso left right
  attach_commutes := glueAttach_commutes iso left right
  pairing_commutes := by
    intro flag
    apply Subtype.ext
    exact iso.pairing_commutes flag.val
  arity_eq := iso.arity_eq
  signature_eq := iso.signature_eq
  portFlag_commutes := by
    intro vertex port
    apply Subtype.ext
    exact iso.portFlag_commutes vertex port
  boundaryFlag_commutes := by
    intro boundary
    exact (glueBoundaryFlag_commutes iso left right boundary).symm
  circles_eq := by
    change second.circles + 1 = first.circles + 1
    rw [iso.circles_eq]

end SymPlGH.Diagram.HalfEdge.Isomorphism
