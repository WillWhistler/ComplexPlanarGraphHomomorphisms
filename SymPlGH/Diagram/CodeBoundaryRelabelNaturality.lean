module

public import SymPlGH.Diagram.CodeBoundaryRelabel
public import SymPlGH.Diagram.Isomorphism

/-!
# Naturality of ordered boundary relabelling

Relabelling the boundaries of two numeric diagrams transports an ordered
isomorphism by conjugating its boundary equivalence. In particular, reversing
both gadget boundaries preserves their ordered diagram isomorphism, which is
the boundary operation used before oriented vertex insertion.
-/

@[expose] public section

namespace SymPlGH.Diagram.ShapeCode

open SymPlGH.Diagram.HalfEdge

universe u

variable {R : Type u} {d : ℕ}

/-- Boundary relabelling transports an ordered diagram isomorphism. -/
noncomputable def denoteRelabelBoundaryNaturality
    (first second : ShapeCode)
    (hfirst : first.WellFormed) (hsecond : second.WellFormed)
    (firstSignature : (vertex : Fin first.vertexCount) →
      Signature R d (first.arity vertex))
    (secondSignature : (vertex : Fin second.vertexCount) →
      Signature R d (second.arity vertex))
    (iso : Isomorphism
      (first.denote hfirst firstSignature)
      (second.denote hsecond secondSignature))
    (firstPermutation : Equiv.Perm (Fin first.boundaryCount))
    (secondPermutation : Equiv.Perm (Fin second.boundaryCount)) :
    Isomorphism
      ((first.relabelBoundary firstPermutation).denote
        (first.relabelBoundary_wellFormed hfirst firstPermutation)
        firstSignature)
      ((second.relabelBoundary secondPermutation).denote
        (second.relabelBoundary_wellFormed hsecond secondPermutation)
        secondSignature) where
  flagEquiv := iso.flagEquiv
  vertexEquiv := iso.vertexEquiv
  boundaryEquiv :=
    firstPermutation.symm.trans iso.boundaryEquiv |>.trans secondPermutation
  attach_commutes := by
    intro flag
    have h := iso.attach_commutes flag
    change second.attach (iso.flagEquiv flag) =
      (first.attach flag).map iso.vertexEquiv iso.boundaryEquiv at h
    change (second.attach (iso.flagEquiv flag)).map id
        secondPermutation =
      ((first.attach flag).map id firstPermutation).map iso.vertexEquiv
        (firstPermutation.symm.trans iso.boundaryEquiv |>.trans secondPermutation)
    rw [h]
    cases first.attach flag <;> simp
  pairing_commutes := iso.pairing_commutes
  arity_eq := iso.arity_eq
  signature_eq := iso.signature_eq
  portFlag_commutes := iso.portFlag_commutes
  boundaryFlag_commutes := by
    intro boundary
    have h := iso.boundaryFlag_commutes
      (firstPermutation.symm boundary)
    change second.boundaryFlag
        (iso.boundaryEquiv (firstPermutation.symm boundary)) =
      iso.flagEquiv
        (first.boundaryFlag (firstPermutation.symm boundary)) at h
    change second.boundaryFlag
        (secondPermutation.symm
          (secondPermutation
            (iso.boundaryEquiv (firstPermutation.symm boundary)))) =
      iso.flagEquiv
        (first.boundaryFlag (firstPermutation.symm boundary))
    rw [secondPermutation.symm_apply_apply]
    exact h
  circles_eq := iso.circles_eq

/-- The transported boundary map sends a relabelled position through the
original map and then the target relabelling. -/
@[simp] theorem denoteRelabelBoundaryNaturality_boundary
    (first second : ShapeCode)
    (hfirst : first.WellFormed) (hsecond : second.WellFormed)
    (firstSignature : (vertex : Fin first.vertexCount) →
      Signature R d (first.arity vertex))
    (secondSignature : (vertex : Fin second.vertexCount) →
      Signature R d (second.arity vertex))
    (iso : Isomorphism
      (first.denote hfirst firstSignature)
      (second.denote hsecond secondSignature))
    (firstPermutation : Equiv.Perm (Fin first.boundaryCount))
    (secondPermutation : Equiv.Perm (Fin second.boundaryCount))
    (boundary : Fin first.boundaryCount) :
    (denoteRelabelBoundaryNaturality first second hfirst hsecond
      firstSignature secondSignature iso firstPermutation
      secondPermutation).boundaryEquiv
        (firstPermutation boundary) =
      secondPermutation (iso.boundaryEquiv boundary) := by
  change secondPermutation
      (iso.boundaryEquiv
        (firstPermutation.symm (firstPermutation boundary))) = _
  rw [firstPermutation.symm_apply_apply]

end SymPlGH.Diagram.ShapeCode
