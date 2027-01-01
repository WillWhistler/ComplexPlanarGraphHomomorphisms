module

public import SymPlGH.Problem.BlackFace.BlackFaceNativeCircleAssembly
public import SymPlGH.Problem.NativeSeam.NativeSeamCurrentCertification

/-!
# Legal original-palette query for a placed checkerboard

The layout retains every original native edge and mark. The
two socket currents at an old signed or face wire certify
the corresponding merged vertex of the numbered placement.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeOrderedRailPiece

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    {Socket : Type} {side : Socket → Bool} (G : NativeOrderedRailPiece R Socket side)

/-- A rail is legal off the sockets. -/
theorem legal_offSockets : R.LawOffBoundary G.gadget.input (Set.range G.ports) := by
  have same : Set.range G.ports = Set.range G.gadget.ports := by
    ext v
    constructor
    · rintro ⟨p,read⟩
      exact ⟨G.order.symm p,read⟩
    · rintro ⟨i,read⟩
      refine ⟨G.order i,?_⟩
      change G.gadget.ports (G.order.symm (G.order i)) = v
      rw [Equiv.symm_apply_apply]
      exact read
  rw [same]
  exact G.gadget.legal

end SymPlGH.TwoSorted.NativeOrderedRailPiece

namespace SymPlGH.Record

open SymPlGH.TwoSorted
open SymPlGH.Source SymPlGH.Complexity.Structured
open scoped Classical

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)
    (input : PlaneInput)
    (success : (numberedCheckerboardProgram.run (numericCheckerboardTables (publicBlockFaceMap input))).1 = true)
    (seed : PublicBlackDart input)
    (pieces : CheckerboardNativePieces input success seed R)

local notation "Wire" => CheckerboardNativeWire input success
local notation "Ends" => checkerboardNativeSocketEnds input success seed
local notation "Sewing" => checkerboardNativeSeamGraph input success seed R pieces

@[instance_reducible] def BlackFaceNativeCertifiedRail.couponFintype : Fintype (CheckerboardNativeCoupon input success seed) := by
  change Fintype ((Fin input.val.leftVertices ⊕ Fin input.val.rightVertices) ⊕
    ({e : Fin input.val.edges.length // computedPublicNegativeEdge input success e = true} ⊕
      Option (PublicCheckerboardTrace input seed)))
  infer_instance
open BlackFaceNativeCertifiedRail

@[instance_reducible] def BlackFaceNativeCertifiedRail.wireFintype : Fintype (CheckerboardNativeWire input success) := by
  change Fintype (({e : Fin input.val.edges.length // computedPublicNegativeEdge input success e = true} × Bool) ⊕
    ({d : Fin (publicBlockFaceMap input).dartCount //
      computedCheckerboardBit (publicBlockFaceMap input) d = true} × Fin 2))
  infer_instance

attribute [local instance] couponFintype wireFintype

/-- Original current at a named site, signed-coupon or face socket. -/
def checkerboardNativeEndCurrent (w : Wire) (bit : Bool) : R.PortCurrent :=
  (Sewing).endCurrent Ends R w bit

end SymPlGH.Record
