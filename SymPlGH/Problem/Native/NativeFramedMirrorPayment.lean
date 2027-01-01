module

public import SymPlGH.Problem.FramedTranspose
public import SymPlGH.Problem.Native.NativePaidCutColourExchange

/-!
# Return a mirrored occupied cut to the original framed palette

Exchanging the order of the framed scalar factors leaves each
coefficient equal. The physical shore exchange then reads the
same paid rectangles in the original shore coordinates.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FramedProductData

open scoped Matrix
variable {l r n m : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  (D : FramedProductData P R)
  {I X Y : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {u : Fin n → Bool} {v : Fin m → Bool}
  {p : Fin n → D.transpose.residuePalette.PortCurrent}
  {q : Fin m → D.transpose.residuePalette.PortCurrent}

local notation "emb" => D.presentation.field.complexEmbedding

/-- Restore the original ordering of the framed scalar factors. -/
def untransverseCut (A : NativePacketCut D.transpose.residuePalette emb u p X) :
    NativePacketCut D.residuePalette.transpose emb u p X where
  chart := A.chart
  isometry := A.isometry
  gauge := A.gauge
  projector := D.untransverseRectangle A.projector
  projectorScale := A.projectorScale
  projectorRead := by rw [D.table_untransverseRectangle]; exact A.projectorRead

variable {A : NativePacketCut D.transpose.residuePalette D.presentation.field.complexEmbedding u p X}
  {B : NativePacketCut D.transpose.residuePalette D.presentation.field.complexEmbedding v q Y} {f : Matrix Y X ℂ}

/-- Restore the original framed palette of the paid rectangle. -/
def untransversePayment (F : A.PaidMap B f) :
    (D.untransverseCut A).PaidMap (D.untransverseCut B) f where
  placed := D.untransverseRectangle F.placed
  scale := F.scale
  read := by rw [D.table_untransverseRectangle]; exact F.read

/-- Restore the original framed palette of the full marked passage. -/
def untransversePassage {side : Bool} {colour : I ↪ Fin r ⊕ Fin l}
    (F : NativePacketPassage (I := I) (X := X) A side colour) :
    NativePacketPassage (I := I) (X := X) (D.untransverseCut A) side colour where
  operator := F.operator
  blocks := F.blocks
  placed := D.untransverseRectangle F.placed
  scale := F.scale
  read := (congrArg (fun M => M.map emb) (D.table_untransverseRectangle F.placed)).trans F.read

/-- Return the same mirrored chart to its original physical shores. -/
def unmirrorCut (A : NativePacketCut D.transpose.residuePalette emb u p X) :
    NativePacketCut D.residuePalette emb (Bool.not ∘ u) (Prod.swap ∘ p) X :=
  (D.untransverseCut A).swapShores

/-- Return the same paid graph to its original directed physical shores. -/
def unmirrorPayment (F : A.PaidMap B f) :
    (D.unmirrorCut A).PaidMap (D.unmirrorCut B) f :=
  (D.untransversePayment F).swapShores

/-- Return the same marked passage to its original directed physical shores. -/
def unmirrorPassage {side : Bool} {colour : I ↪ Fin r ⊕ Fin l}
    (F : NativePacketPassage (I := I) (X := X) A side colour) :
    NativePacketPassage (I := I) (X := X) (D.unmirrorCut A) (!side) (oppositePacketColour colour) :=
  (D.untransversePassage F).swapShores

end SymPlGH.TwoSorted.FramedProductData
