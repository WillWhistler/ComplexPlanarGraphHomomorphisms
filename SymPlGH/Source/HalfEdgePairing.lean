module

public import SymPlGH.Diagram.HalfEdge

/-!
# Pairing permutations of semantic half-edge diagrams

Every semantic half-edge diagram carries a fixed-point-free involution on
its flags.  This narrow bridge packages that involution as a genuine finite
permutation.  It is intentionally independent of map construction, gluing,
substitution, face counting, and topology.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Diagram

namespace HalfEdge

universe u

variable {R : Type u} {domainCardinality : ℕ}
variable {Boundary : Type}
variable [Fintype Boundary] [DecidableEq Boundary]

/-- The edge pairing of a semantic half-edge diagram as a permutation. -/
def pairingPermutation
    (diagram : HalfEdge R domainCardinality Boundary) :
    Equiv.Perm diagram.Flag where
  toFun := diagram.pairing
  invFun := diagram.pairing
  left_inv := diagram.pairing_involutive
  right_inv := diagram.pairing_involutive

/-- The pairing permutation sends a flag to its paired flag. -/
@[simp]
theorem pairingPermutation_apply
    (diagram : HalfEdge R domainCardinality Boundary)
    (flag : diagram.Flag) :
    pairingPermutation diagram flag =
      diagram.pairing flag :=
  rfl

end HalfEdge

end SymPlGH.Source
