module

public import SymPlGH.Problem.DirectRailSeamTypedControls
public import SymPlGH.Problem.DirectRailSeamLayoutWriter

/-!
# Execute the actual marked interval seam

The certified input consists of two marked graphs and their port
rows. The emitted graph and remaining ordered ports use exactly
the shared address word of their marked seam.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.TwoSorted.NativeRailPiece

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.TwoSorted.NativeSeamGraph SymPlGH.TwoSorted.NativeRailPlacement
open SymPlGH.TwoSorted.MarkedRectangularOperator.CheckerboardSiteCouponMenu

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

/-- Certificate that the two printed graphs realize the paired cut. -/
def DirectRailSeamRequest.Legal (R : ResiduePalette P) (input : DirectRailSeamRequest P) : Prop :=
  ∃ (b : ℕ) (u : Fin (input.1.1+b) → Bool) (v : Fin (input.1.2+b) → Bool)
    (G : ResidueBoundaryGadget R u) (H : ResidueBoundaryGadget R v),
    (∀ j : Fin b, u (Fin.natAdd input.1.1 j) = v (Fin.natAdd input.1.2 j)) ∧
      G.MarkedSeamLaw H ∧ input.2 = (readCoupon G,readCoupon H)

/-- Legal seam requests. -/
abbrev LegalDirectRailSeamRequest (R : ResiduePalette P) :=
  {input : DirectRailSeamRequest P // DirectRailSeamRequest.Legal R input}

section Typed

variable {a b c : ℕ} {u : Fin (a+b) → Bool} {v : Fin (c+b) → Bool}
  (G : ResidueBoundaryGadget R u) (H : ResidueBoundaryGadget R v)
  (matched : ∀ j : Fin b, u (Fin.natAdd a j) = v (Fin.natAdd c j))
  (law : G.MarkedSeamLaw H)

local notation "wire" => directRailSeamWireNumber G H matched
local notation "shore" => directRailSeamWireNumber_side G H matched
local notation "made" => numberedDirectRailSeam G H matched (wire) (shore) law

end Typed

private abbrev Sockets := listBitEncoding templateSocketBits

section TypedProgram

variable {a b c : ℕ} {u : Fin (a+b) → Bool} {v : Fin (c+b) → Bool}
  (G : ResidueBoundaryGadget R u) (H : ResidueBoundaryGadget R v)
  (matched : ∀ j : Fin b, u (Fin.natAdd a j) = v (Fin.natAdd c j))
  (law : G.MarkedSeamLaw H)

private abbrev request : LegalDirectRailSeamRequest R :=
  ⟨((a,c),(readCoupon G,readCoupon H)),b,u,v,G,H,matched,law,rfl⟩

end TypedProgram
end SymPlGH.TwoSorted.NativeRailPiece
