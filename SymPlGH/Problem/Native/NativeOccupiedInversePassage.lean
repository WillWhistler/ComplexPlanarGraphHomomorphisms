module

public import SymPlGH.Problem.Native.NativeOccupiedCutCategory
public import SymPlGH.Problem.NativePacket.NativePacketHostPayments

/-!
# Read the genuine inverse passages of a current-marked word

The left and right inverse passages are the actual conjugate
paid rectangles. Naturality of a cleared map for one inverse
passage gives the forward intertwiner on its occupied charts.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeOccupiedCut

open SymPlGH CategoryTheory MonoidalCategory
open scoped Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I X Y : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {side : Bool} {colour : I ↪ Fin l ⊕ Fin r}
  {U V : MixedMatrixWord} (u : MarkedOwnerCut U) (v : MarkedOwnerCut V)
  {p : Fin u.length → R.PortCurrent} {q : Fin v.length → R.PortCurrent}
  {A : NativePacketCut R embed u.shores p X} {B : NativePacketCut R embed v.shores q Y}
  (control : CheckerboardEncoderControl R side colour embed)

local notation "H" => MarkedOwnerCut.site side
local notation "Colour" => Fin l ⊕ Fin r
local notation "Host" => chartOf H (CheckerboardEncoderControl.hostPacketCut control)
local notation "IdHost" => (1 : Matrix I I ℂ)

/-- The original paid adjoint with its active current entries. -/
def inversePassage (pass : NativePacketPassage A side colour) :
    (chartOf u A).1 ⊗ (Host).1 ⟶ (Host).1 ⊗ (chartOf u A).1 :=
  paidHom (u.pair H) ((H).pair u) (pass.reversePaid control)

attribute [local irreducible] NativePacketPassage.reversePaid paidHom

set_option backward.isDefEq.respectTransparency.types false in
/-- Projection and current marks do not change the occupied
read of the inverse passage on the two ordered words. -/
theorem inversePassage_read (pass : NativePacketPassage A side colour) :
    ((chartOf u A).2.tensor (Host).2).read ((Host).2.tensor (chartOf u A).2)
      (inversePassage u control pass) = pass.operatorᴴ := by
  let a := (chartOf u A).2
  let h := (Host).2
  let input := u.pair H
  let output := (H).pair u
  let first := A.tensor control.hostPacketCut
  let last := control.hostPacketCut.tensor A
  have src : (a.tensor h).matrix = first.chart.submatrix (input.numbering Colour) id :=
    (MarkedOwnerCut.orderedProductChart_numbering u H A.chart control.hostPacketCut.chart).symm
  have tgt : (h.tensor a).matrix = last.chart.submatrix (output.numbering Colour) id :=
    (MarkedOwnerCut.orderedProductChart_numbering H u control.hostPacketCut.chart A.chart).symm
  let payment : first.PaidMap last pass.operatorᴴ := pass.reversePaid control
  change (a.tensor h).read (h.tensor a) (paidHom (S := first) (T := last) input output payment) = _
  exact paidHom_read (A := (chartOf u A).1 ⊗ (Host).1) (B := (Host).1 ⊗ (chartOf u A).1)
    (I := X × I) (J := I × X) (S := first) (T := last) input output payment (a.tensor h) (h.tensor a) src tgt

/-- The natural square of an old-only categorical map uses both
original inverse coupons. Reading and cancelling those unitaries
gives its forward intertwiner, with the same two current charts. -/
theorem forward_bank_intertwiner (first : NativePacketPassage A side colour) (last : NativePacketPassage B side colour)
    (old : (chartOf u A).1 ⟶ (chartOf v B).1)
    (square : (old ▷ (Host).1) ≫ inversePassage v control last = inversePassage u control first ≫ (Host).1 ◁ old) :
    let f := (chartOf u A).2.read (chartOf v B).2 old
    last.operator * (IdHost ⊗ₖ f) = (f ⊗ₖ IdHost) * first.operator := by
  intro f
  let a := (chartOf u A).2
  let b := (chartOf v B).2
  let h := (Host).2
  have read := congrArg (fun g => (a.tensor h).read (h.tensor b) g) square
  rw [Chart.read_comp _ (b.tensor h),Chart.read_comp _ (h.tensor a),← tensorHom_id,← id_tensorHom,
    Chart.read_tensor,Chart.read_tensor,Chart.read_id,inversePassage_read,inversePassage_read] at read
  change last.operatorᴴ * (f ⊗ₖ IdHost) = (IdHost ⊗ₖ f) * first.operatorᴴ at read
  calc
    _ = (last.operator * ((IdHost ⊗ₖ f) * first.operatorᴴ)) * first.operator := by
      rw [Matrix.mul_assoc last.operator,Matrix.mul_assoc (IdHost ⊗ₖ f),first.unitary.1,Matrix.mul_one]
    _ = _ := by rw [← read,← Matrix.mul_assoc last.operator last.operatorᴴ,last.unitary.2,Matrix.one_mul]

end SymPlGH.TwoSorted.NativeOccupiedCut
