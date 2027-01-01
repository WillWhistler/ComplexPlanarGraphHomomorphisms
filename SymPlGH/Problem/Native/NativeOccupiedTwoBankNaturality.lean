module

public import SymPlGH.Problem.Native.NativeOccupiedInversePassage
public import SymPlGH.Core.Physical.PhysicalPassage

/-!
# Read both shore equations on the actual current-marked bank objects

The two inverse coupons are the original marked adjoints. A
natural old-only map on their full cuts therefore satisfies both
forward equations in the coordinate types of the typed banks.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeOccupiedCut

open SymPlGH CategoryTheory MonoidalCategory SymPlGH.PhysicalPassage
open scoped Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I X Y : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {lc rc : I ↪ Fin l ⊕ Fin r} {S : Type} {one : S}
  {sources : S → PlacedCheckerboardSource R false true lc rc embed}
  (L : CheckerboardEncoderControl R false lc embed) (Q : CheckerboardEncoderControl R true rc embed)

local notation "C" => NativeOccupiedCut.Category R embed
local notation "J" => (1 : Matrix I I ℂ)

/-- The original two host strands at their occupied single-site cuts. -/
def checkerboardHosts : Bool → C
  | false => (chartOf (.site false) L.hostPacketCut).1
  | true => (chartOf (.site true) Q.hostPacketCut).1

variable {U V : MixedMatrixWord} (u : MarkedOwnerCut U) (v : MarkedOwnerCut V)
  {p : Fin u.length → R.PortCurrent} {q : Fin v.length → R.PortCurrent}
  (before : NativeMarkedSourcePacket sources one one u.shores p X)
  (after : NativeMarkedSourcePacket sources one one v.shores q Y)

/-- Read the actual two inverse gates at the same marked cut. -/
def bankPassages : Passages (checkerboardHosts L Q) (chartOf u before.cut).1
  | false => inversePassage u L before.left
  | true => inversePassage u Q before.right

/-- Naturality of the original cleared map implies its two
forward native equations, including when the banks carry different
coordinate sets and active currents. -/
theorem forward_bank_equations (f : (chartOf u before.cut).1 ⟶ (chartOf v after.cut).1)
    (naturality : Natural (bankPassages L Q u before) (bankPassages L Q v after) f) :
    let old := (chartOf u before.cut).2.read (chartOf v after.cut).2 f
    after.left.operator * (J ⊗ₖ old) = (old ⊗ₖ J) * before.left.operator ∧
    after.right.operator * (J ⊗ₖ old) = (old ⊗ₖ J) * before.right.operator := by
  dsimp only
  exact ⟨forward_bank_intertwiner u v L before.left after.left f (naturality false),
    forward_bank_intertwiner u v Q before.right after.right f (naturality true)⟩

end SymPlGH.TwoSorted.NativeOccupiedCut
