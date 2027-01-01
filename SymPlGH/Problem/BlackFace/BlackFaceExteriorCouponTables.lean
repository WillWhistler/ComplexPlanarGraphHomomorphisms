module

public import SymPlGH.Diagram.HalfEdge
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import SymPlGH.Diagram.HalfEdgePairedWireAssignment
public import SymPlGH.Problem.BlackFace.BlackFaceExteriorWires
/-!
# Local coupon reads on the marked exterior

A physical site contributes its field moment once and has one
COPY selector per incident signed arm and one leaf for every
incident face occurrence. A signed coupon pairs the two arm
indices. An unopened face coupon contracts its own ordered word.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Diagram
open scoped BigOperators
open Classical

variable {K : Type} [CommSemiring K] {d : ℕ}
variable {Boundary Site Edge Face Assignment : Type}
variable [Fintype Boundary] [DecidableEq Boundary] [Fintype Site] [Fintype Edge] [Fintype Face]
variable (diagram : HalfEdge K d Boundary) (width : Face → ℕ)
variable (number : diagram.PairedWireNumbering (CheckerboardExteriorWires Edge Face width))
variable (Choice : diagram.Vertex → Type)
variable (place : (∀ v, Choice v) ≃ Assignment)
variable (coupon : ∀ v : diagram.Vertex, Choice v → Signature K d (diagram.arity v))

/-- The leaves of the exterior: boundary points and face positions. -/
abbrev CheckerboardExteriorLeaf (Boundary Face : Type) (width : Face → ℕ) :=
  Boundary ⊕ (Σ f : Face, Fin (width f))

variable (siteOfLeaf : CheckerboardExteriorLeaf Boundary Face width → Site) (leftEnd rightEnd : Edge → Site)
variable (moment : Assignment → Site → K)
variable (leftCode rightCode : Assignment → Edge → Domain d)
variable (leaf : Assignment → CheckerboardExteriorLeaf Boundary Face width → Domain d → K)
variable (signedTable : Edge → Domain d → Domain d → K)
variable (trace : ∀ f : Face, (Fin (width f) → Domain d) → K)

def BlackFaceExteriorCouponTables.leafPin (inside : CheckerboardExteriorWires Edge Face width → Domain d) (boundary : Boundary → Domain d) : CheckerboardExteriorLeaf Boundary Face width → Domain d :=
  Sum.elim boundary (fun p => inside (.inr p))
open BlackFaceExteriorCouponTables

/-- The surviving tensor vertices are the original sites, the
negative-edge coupons, and the uncut face coupons. Their actual
ordered signatures at a fixed assignment supply these local tables. -/
def ExteriorLocalCouponReads (vertex : diagram.Vertex ≃ Site ⊕ (Edge ⊕ Face)) : Prop :=
  ∀ (choice : ∀ v, Choice v) (inside : CheckerboardExteriorWires Edge Face width → Domain d) (boundary : Boundary → Domain d)
    (role : Site ⊕ (Edge ⊕ Face)),
    let v := vertex.symm role
    let sigma := place choice
    coupon v (choice v) (diagram.vertexAssignment (number.assignment inside boundary) v) =
    role.elim (fun s =>
      moment sigma s *
      (∏ e : {e : Edge // leftEnd e = s}, if inside (.inl (.inl e.val)) = leftCode sigma e.val then 1 else 0) *
      (∏ e : {e : Edge // rightEnd e = s}, if inside (.inl (.inr e.val)) = rightCode sigma e.val then 1 else 0) *
      ∏ p : {p : CheckerboardExteriorLeaf Boundary Face width // siteOfLeaf p = s}, leaf sigma p.val (leafPin width inside boundary p.val))
      (Sum.elim (fun e => signedTable e (inside (.inl (.inl e))) (inside (.inl (.inr e))))
        (fun f => trace f (fun i => inside (.inr ⟨f,i⟩))))

variable [Fintype Assignment] [∀ v, Fintype (Choice v)]

end SymPlGH.Record
