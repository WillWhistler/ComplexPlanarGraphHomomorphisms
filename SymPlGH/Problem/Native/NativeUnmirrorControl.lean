module

public import SymPlGH.Problem.Native.NativeFramedMirrorPacket
public import SymPlGH.Problem.NativePacket.NativePacketHostPayments

/-!
# Read the mirrored control on its original shore

The marked wire and the conjugate labels are those of the same
control after exchanging the physical colours. The exact scalar
and the occupied host numbering are carried with it.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FramedProductData

open SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  (D : FramedProductData P R)
  {I : Type} [Fintype I] [DecidableEq I] {side : Bool} {c : I ↪ Fin r ⊕ Fin l}

local notation "emb" => D.presentation.field.complexEmbedding

/-- Exchange the mirror's labels back to their original physical shores. -/
def unmirrorPlacement (M : MarkedMirrorPlacement D.transpose.residuePalette) :
    MarkedMirrorPlacement D.residuePalette where
  period := M.period
  positive := M.positive
  leftDivides := M.rightDivides
  rightDivides := M.leftDivides
  leftLabel := M.rightLabel
  rightLabel := M.leftLabel
  left_grade := M.right_grade
  right_grade := M.left_grade

/-- Exchange the original control wire and keep its exact occupied scalar. -/
def unmirrorControl (W : CheckerboardEncoderControl D.transpose.residuePalette side c emb) :
    CheckerboardEncoderControl D.residuePalette (!side) (oppositePacketColour c) emb where
  complete x typed := by
    have old : shoreSide (Sum.swap x) = side := by
      cases x <;> cases side <;> simp_all [shoreSide]
    obtain ⟨i,names⟩ := W.complete (Sum.swap x) old
    refine ⟨i,?_⟩
    change Sum.swap (c i) = x
    simpa only [Sum.swap_swap] using congrArg Sum.swap names
  wire := (D.untransverseRectangle W.wire).swapShores
  wireScale := W.wireScale
  readWire i j := by
    change (D.untransverseRectangle W.wire).swapShores.table
      (Sum.swap ∘ singleHostNumbering c i) (Sum.swap ∘ singleHostNumbering c j) = _
    calc
      _ = (D.untransverseRectangle W.wire).table (singleHostNumbering c i) (singleHostNumbering c j) :=
        (D.untransverseRectangle W.wire).table_swapShores _ _
      _ = _ := by
        rw [D.table_untransverseRectangle]
        exact W.readWire i j
  mirror := D.unmirrorPlacement W.mirror
  conjugate := W.conjugate
  compatible := W.compatible
  edge i j := by
    have h := W.edge j i
    change emb (D.transpose.presentation.block j i ^ (W.mirror.period-1)) =
      star (emb (D.transpose.presentation.block j i)) at h
    simp only [D.transpose_block] at h
    exact h
  left := W.right
  right := W.left

end SymPlGH.TwoSorted.FramedProductData
