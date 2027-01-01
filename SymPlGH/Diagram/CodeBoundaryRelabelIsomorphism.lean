module

public import SymPlGH.Diagram.CodeBoundaryRelabelDenotation

/-!
# Boundary relabelling as an ordered diagram isomorphism

Relabelling only the boundary positions fixes physical flags, vertices,
ordered ports, signatures, pairing and free circles. The boundary map is
exactly the supplied permutation.
-/

@[expose] public section

namespace SymPlGH.Diagram.ShapeCode

open SymPlGH.Diagram.HalfEdge

universe u

/-- Relabelling the boundary of a shape code by a permutation gives an isomorphism of the denoted
    diagrams, identity on flags and vertices. -/
noncomputable def denoteRelabelBoundaryIsomorphism
    {R : Type u} {d : ℕ}
    (code : ShapeCode) (hwell : code.WellFormed)
    (signature : (v : Fin code.vertexCount) →
      Signature R d (code.arity v))
    (permutation : Equiv.Perm (Fin code.boundaryCount)) :
    Isomorphism
      (code.denote hwell signature)
      ((code.relabelBoundary permutation).denote
        (code.relabelBoundary_wellFormed hwell permutation)
        signature) where
  flagEquiv := Equiv.refl _
  vertexEquiv := Equiv.refl _
  boundaryEquiv := permutation
  attach_commutes := by
    intro flag
    cases code.attach flag <;> rfl
  pairing_commutes := by intro flag; rfl
  arity_eq := by intro vertex; rfl
  signature_eq := by intro vertex assignment; rfl
  portFlag_commutes := by intro vertex port; rfl
  boundaryFlag_commutes := by
    intro boundary
    change code.boundaryFlag
      (permutation.symm (permutation boundary)) =
      code.boundaryFlag boundary
    rw [permutation.symm_apply_apply]
  circles_eq := rfl

/-- The relabel isomorphism acts on boundary points by the permutation. -/
@[simp] theorem denoteRelabelBoundaryIsomorphism_boundary
    {R : Type u} {d : ℕ}
    (code : ShapeCode) (hwell : code.WellFormed)
    (signature : (v : Fin code.vertexCount) →
      Signature R d (code.arity v))
    (permutation : Equiv.Perm (Fin code.boundaryCount))
    (boundary : Fin code.boundaryCount) :
    (denoteRelabelBoundaryIsomorphism
      code hwell signature permutation).boundaryEquiv boundary =
      permutation boundary :=
  rfl

end SymPlGH.Diagram.ShapeCode
