module

public import SymPlGH.Problem.Native.NativeMarkedSourcePacket
public import SymPlGH.Problem.Checkerboard.CheckerboardPacketEndTables

/-!
# The literal host passages of a marked packet

Both directions keep the packet's current row and the original order
of the host and packet slots.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {embed : P.field.K →+* ℂ} {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  {side : Bool} {colour : I ↪ Fin l ⊕ Fin r} {u : Fin n → Bool} {p : Fin n → R.PortCurrent}

/-- The host occupied identity is the original encoder-control wire. -/
def CheckerboardEncoderControl.hostPacketCut (control : CheckerboardEncoderControl R side colour embed) :
    NativePacketCut R embed (fun _ : Fin 1 => side) 0 I where
  chart := physicalPinChart (singleHostNumbering colour)
  isometry := physicalPinChart_isometry _
  gauge := 1
  projector := control.wire
  projectorScale := control.wireScale
  projectorRead := control.table_map_wireProjection

namespace NativePacketPassage

variable {A : NativePacketCut R embed u p X} (W : NativePacketPassage A side colour)
  (control : CheckerboardEncoderControl R side colour embed)

/-- The exact old passage is a paid map between its two ordered cuts. -/
def paid : (control.hostPacketCut.tensor A).PaidMap (A.tensor control.hostPacketCut) W.operator where
  placed := W.placed
  scale := W.scale
  read := by
    have scale : (control.hostPacketCut.tensor A).multiplier (A.tensor control.hostPacketCut) W.scale =
        embed (W.scale : P.field.K) := by
      change embed (W.scale : P.field.K) * (((A.gauge * 1) / (1 * A.gauge) : ℂˣ) : ℂ) = _
      rw [one_mul, mul_one, div_self', Units.val_one, mul_one]
    rw [scale]
    exact W.read

/-- The reverse passage uses the genuine marked adjoint at the same
original current row and conjugates the field payment. -/
def reversePaid :
    (A.tensor control.hostPacketCut).PaidMap (control.hostPacketCut.tensor A) W.operatorᴴ where
  placed := W.placed.adjoint control.mirror
  scale := Units.map control.conjugate.toMonoidHom W.scale
  read := by
    rw [table_map_adjoint _ _ _ control.edge control.left control.right, W.read]
    change _ = (embed (control.conjugate (W.scale : P.field.K)) *
      (((1 * A.gauge) / (A.gauge * 1) : ℂˣ) : ℂ)) • _
    simp only [one_mul, mul_one, div_self', Units.val_one, control.compatible,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
    rfl

end NativePacketPassage
end SymPlGH.TwoSorted
