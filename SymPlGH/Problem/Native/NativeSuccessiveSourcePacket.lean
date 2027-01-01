module

public import SymPlGH.Problem.Native.NativeMarkedSourceOneWrap
public import SymPlGH.Problem.Marked.MarkedCutProjection

/-!
# Successive marked packets with one intermediate source

The two carrier cuts remain in their original order. Their source
crossings meet at the middle unit and their supported spectator
wires contribute the recorded field factors.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix

variable {l r n m : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I X Y : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {u : Fin n → Bool} {v : Fin m → Bool} {p : Fin n → R.PortCurrent} {q : Fin m → R.PortCurrent}
  {A : NativePacketCut R embed u p X} {B : NativePacketCut R embed v q Y}

local notation "Colour" => Fin l ⊕ Fin r

/-- Move one physical probe across the actual two ordered packets. -/
def NativePacketPassage.successive {side : Bool} {colour : I ↪ Colour}
    (host : CheckerboardEncoderControl R side colour embed)
    (F : NativePacketPassage A side colour) (G : NativePacketPassage B side colour) :
    NativePacketPassage (A.tensor B) side colour := by
  let H := physicalPinChart (singleHostNumbering colour)
  let J := orderedProductChart A.chart B.chart
  let e := host.wireScale
  let x := A.projectorScale
  let y := B.projectorScale
  let f := F.scale
  let g := G.scale
  let input := MarkedRectangularOperator.parallel host.wire (A.projector.parallel B.projector)
  let sewn := placedLabelThroughTwoCarriers A.projector B.projector F.placed G.placed
  have readInput : input.table.map embed =
      embed (↑e * (↑x * ↑y)) • (orderedProductChart H J * (orderedProductChart H J)ᴴ) :=
    table_map_parallel_projection _ _ embed H J e (↑x * ↑y) host.table_map_wireProjection (A.tensor B).projectorRead
  have action {k : ℕ} {w : Fin k → Bool} {c : Fin k → R.PortCurrent} {Z : Type}
      [Fintype Z] [DecidableEq Z] (Q : NativePacketCut R embed w c Z) :
      Q.projector.table.map embed * Q.chart = embed (Q.projectorScale : P.field.K) •
        (Q.chart * (1 : Matrix Z Z ℂ)) :=
    table_map_onChart_of_supported Q.projector embed _ _ _ _ Q.isometry
        (by simpa only [Matrix.mul_one] using Q.projectorRead)
  have actionPass {k : ℕ} {w : Fin k → Bool} {c : Fin k → R.PortCurrent} {Z : Type}
      [Fintype Z] [DecidableEq Z] {Q : NativePacketCut R embed w c Z}
      (V : NativePacketPassage Q side colour) :
      V.placed.table.map embed * orderedProductChart H Q.chart = embed (V.scale : P.field.K) •
        (orderedProductChart Q.chart H * V.operator) :=
    table_map_onChart_of_supported V.placed embed _ _ _ _
      (orderedProductChart_isometry H Q.chart (physicalPinChart_isometry _) Q.isometry) V.read
  have readSewn := table_map_placedLabelThroughTwoCarriers_onChart A.projector B.projector F.placed G.placed
    embed H A.chart B.chart F.operator G.operator x y f g (action A) (action B) (actionPass F) (actionPass G)
  exact {
    operator := successiveCarrierPassage F.operator G.operator
    blocks := F.blocks.successiveCarrier G.blocks
    placed := input.series sewn
    scale := (e * (x*y)) * ((x*g)*(f*y))
    read := table_map_inputProjection input sewn embed _ _ _ _ _ readInput readSewn }

variable {U : Type} {leftColour rightColour : I ↪ (Fin l ⊕ Fin r)}
  {source : U → PlacedCheckerboardSource (P := P) (I := I) R false true leftColour rightColour embed}
  {a b c : U}

/-- The first packet ends at exactly the original source at which
its successor begins. Their composite retains the ordered cuts. -/
def NativeMarkedSourcePacket.successive :
    CheckerboardEncoderControl R false leftColour embed →
    CheckerboardEncoderControl R true rightColour embed →
    NativeMarkedSourcePacket source a b u p X → NativeMarkedSourcePacket source b c v q Y →
    NativeMarkedSourcePacket source a c (Fin.append u v) (Fin.append p q) (X × Y) :=
  fun leftHost rightHost first second =>
    let cut := first.cut.tensor second.cut
    let leftPass := NativePacketPassage.successive leftHost first.left second.left
    let rightPass := NativePacketPassage.successive rightHost first.right second.right
    let cube := checkerboardSourceCube_successive _ _ _ _ _ _ _ first.cube second.cube
    ⟨cut,leftPass,rightPass,cube⟩

end SymPlGH.TwoSorted
