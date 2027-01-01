module

public import SymPlGH.Problem.NativePacket.NativePacketGenuinePair
public import SymPlGH.Problem.NativePacket.NativePacketAdjoint

/-!
# The two paid orientations of a signed native wire

The reverse order uses the paid adjoints of the original cap and cup
on their original marked cuts. Both inverse passage laws follow from
the same forward cap equation and the two unitary passage reads.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativePacketCut

open SymPlGH SymPlGH.NativeOwner
open scoped Matrix

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  {side : Bool} {colour : I ↪ Fin l ⊕ Fin r} {u : Fin n → Bool} {p : Fin n → R.PortCurrent}
  (A : NativePacketCut R embed u p X) (control : CheckerboardEncoderControl R side colour embed)

local notation "Empty" => empty R embed
local notation "Eval" => pairingRow (1 : Matrix X X ℂ)

/-- Opening the dual first uses the reflection of the paid original cap. -/
def oppositeGenuineCup : (Empty).PaidMap (A.dual.tensor A) Evalᴴ := by
  have gauge : embed (1 : P.field.K) =
      star ((((Empty).gauge / (A.dual.tensor A).gauge : ℂˣ) : ℂ)) *
        ((((Empty).gauge / (A.dual.tensor A).gauge : ℂˣ) : ℂ)) := by
    change embed 1 = star (↑((1 : ℂˣ) / (A.gauge⁻¹*A.gauge)) : ℂ) *
      (↑((1 : ℂˣ) / (A.gauge⁻¹*A.gauge)) : ℂ)
    simp
  exact (A.genuineCap control).adjointOfGauge control.mirror control.conjugate control.compatible
    control.edge control.left control.right 1 gauge

end SymPlGH.TwoSorted.NativePacketCut

namespace SymPlGH.TwoSorted.NativePacketPassage

open SymPlGH SymPlGH.CopyPartition SymPlGH.NativeOwner
open scoped Matrix Kronecker

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  {side : Bool} {colour : I ↪ Fin l ⊕ Fin r} {u : Fin n → Bool} {p : Fin n → R.PortCurrent}
  {A : NativePacketCut R embed u p X} (W : NativePacketPassage A side colour)

local notation "Eval" => pairingRow (1 : Matrix X X ℂ)
local notation "UnitPass" => (unitCarrierPassage (H := I))

end SymPlGH.TwoSorted.NativePacketPassage
