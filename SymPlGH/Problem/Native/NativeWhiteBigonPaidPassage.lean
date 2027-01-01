module

public import SymPlGH.Problem.Native.NativeSuccessiveSourcePacket
public import SymPlGH.Problem.NativePacket.NativePacketHostPayments

/-!
# The merged native host passage of the original signed packet

The two physical gate maps are sewn on their common old word.
The returned rectangle has the actual field payment and keeps
all port currents on that word.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeMarkedSourcePacket

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I X U : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  {lc rc : I ↪ Fin l ⊕ Fin r}
  {source : U → PlacedCheckerboardSource R false true lc rc embed} {a b : U}
  {u : Fin n → Bool} {p : Fin n → R.PortCurrent}
  (packet : NativeMarkedSourcePacket source a b u p X)
  (L : CheckerboardEncoderControl R false lc embed) (Q : CheckerboardEncoderControl R true rc embed)

theorem wire_action (Q : NativePacketCut R embed u p X) :
    Q.projector.table.map embed * Q.chart = embed (Q.projectorScale : P.field.K) •
      (Q.chart * (1 : Matrix X X ℂ)) :=
  table_map_onChart_of_supported Q.projector embed _ _ _ _ Q.isometry
    (by simpa only [Matrix.mul_one] using Q.projectorRead)

theorem reverse_gate_action {side : Bool} {colour : I ↪ Fin l ⊕ Fin r}
    {A : NativePacketCut R embed u p X} (pass : NativePacketPassage A side colour)
    (host : CheckerboardEncoderControl R side colour embed) :
    (pass.reversePaid host).placed.table.map embed * (A.tensor host.hostPacketCut).chart =
      embed ((pass.reversePaid host).scale : P.field.K) • ((host.hostPacketCut.tensor A).chart * pass.operatorᴴ) := by
  apply table_map_onChart_of_supported _ embed _ _ _ _ (A.tensor host.hostPacketCut).isometry
  have factor : (A.tensor host.hostPacketCut).multiplier (host.hostPacketCut.tensor A) (pass.reversePaid host).scale =
      embed ((pass.reversePaid host).scale : P.field.K) := by
    change embed ((pass.reversePaid host).scale : P.field.K) *
      (((1 * A.gauge) / (A.gauge * 1) : ℂˣ) : ℂ) = _
    simp only [mul_one,one_mul,div_self',Units.val_one]
  simpa only [factor] using (pass.reversePaid host).read

/-- The original left and right passages give the whole native
coupon on the merged host. The signed old packet cut is the same
on both sides of the rectangle. -/
def paidWhiteBigonHostPassage :
    ((L.hostPacketCut.tensor Q.hostPacketCut).tensor packet.cut).PaidMap
      (packet.cut.tensor (L.hostPacketCut.tensor Q.hostPacketCut))
      (successiveCablePassage packet.left.operator packet.right.operator) := by
  let A := packet.cut
  let left := L.hostPacketCut
  let right := Q.hostPacketCut
  let first := packet.left.reversePaid L
  let second := packet.right.reversePaid Q
  let src := A.tensor (left.tensor right)
  let dst := (left.tensor right).tensor A
  let sewn := placedLabelThroughTwoCarriers left.projector right.projector first.placed second.placed
  let paidScale : P.field.Kˣ :=
    src.projectorScale * ((left.projectorScale * second.scale) * (first.scale * right.projectorScale))
  let reverse := src.projector.series sewn
  have readSewn := table_map_placedLabelThroughTwoCarriers_onChart
    left.projector right.projector first.placed second.placed embed A.chart left.chart right.chart
    packet.left.operatorᴴ packet.right.operatorᴴ
    left.projectorScale right.projectorScale first.scale second.scale
    (wire_action left) (wire_action right) (reverse_gate_action packet.left L) (reverse_gate_action packet.right Q)
  have readReverse : reverse.table.map embed =
      embed (paidScale : P.field.K) • (dst.chart *
        successiveCarrierPassage packet.left.operatorᴴ packet.right.operatorᴴ * src.chartᴴ) :=
    table_map_inputProjection src.projector sewn embed src.chart dst.chart _ _ _ src.projectorRead readSewn
  refine ⟨reverse.adjoint L.mirror,Units.map L.conjugate.toMonoidHom paidScale,?_⟩
  rw [table_map_adjoint _ _ _ L.edge L.left L.right,readReverse]
  simp only [Matrix.conjTranspose_smul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    successiveCarrierPassage_adjoint,Matrix.mul_assoc]
  change star (embed (paidScale : P.field.K)) • _ = (embed (L.conjugate (paidScale : P.field.K)) *
    (((A.gauge * (1 * 1)) / ((1 * 1) * A.gauge) : ℂˣ) : ℂ)) • _
  rw [L.compatible]
  simp only [mul_one,one_mul,div_self',Units.val_one]
  rfl

end SymPlGH.TwoSorted.NativeMarkedSourcePacket
