module

public import SymPlGH.Problem.Marked.MarkedRectangularOperator
public import SymPlGH.Problem.Marked.MarkedBoundaryRotate

/-!
# Rotate the cut of a neutral four-port channel

All four ports lie on one shore. Moving the first port to
the end changes which contiguous pair is an input. Its marked
graph and its neutral port currents are preserved.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open scoped Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}

/-- Two consecutive copies of the same one-site ordinary code. -/
abbrev neutralChannelWord (side : Bool) : Fin 2 → Bool :=
  Fin.append (fun _ : Fin 1 => side) (fun _ : Fin 1 => side)

abbrev channelContour (side : Bool) : Fin 4 → Bool :=
  operatorContour (neutralChannelWord side) (neutralChannelWord side)

variable (T : MarkedRectangularOperator R (neutralChannelWord side) (neutralChannelWord side)
  (fun _ => 0) (fun _ => 0))

theorem rotate_channel_tags (side : Bool) :
    channelContour side ∘ (finAddFlip : Fin (1+3) ≃ Fin (3+1)).symm = channelContour side := by
  funext i
  fin_cases i <;> rfl

private theorem neutral_channel_contour (i : Fin 4) :
    R.CurrentNeutral (channelContour side i) (T.gadget.portCurrent i) := by
  refine Fin.addCases (m := 2) (n := 2)
    (motive := fun k => R.CurrentNeutral (channelContour side k) (T.gadget.portCurrent k)) ?_ ?_ i
  · intro j
    simpa only [channelContour,operatorContour,Fin.append_left,Function.comp_apply,Fin.rev_rev,add_zero] using T.entry j.rev
  · intro j
    simpa only [channelContour,operatorContour,Fin.append_right,sub_zero] using T.exit j

def reorientedChannel : ResidueBoundaryGadget R (channelContour side) :=
  (rotate_channel_tags side) ▸ (T.gadget.rotateMarkedBoundary (a := 1) (b := 3))

theorem reorientedChannel_neutral (i : Fin 4) :
    R.CurrentNeutral (channelContour side i) (T.reorientedChannel.portCurrent i) := by
  unfold reorientedChannel
  rw [ResidueBoundaryGadget.castMarkedWord_current,ResidueBoundaryGadget.rotateMarkedBoundary_current,
    ← rotate_channel_tags]
  exact T.neutral_channel_contour _

/-- Rotate the four-port channel by one boundary position. -/
def rotateNeutralChannel : MarkedRectangularOperator R (neutralChannelWord side) (neutralChannelWord side) (fun _ => 0) (fun _ => 0) where
  gadget := T.reorientedChannel
  entry j := by
    change R.CurrentNeutral (neutralChannelWord side j) (T.reorientedChannel.portCurrent (Fin.castAdd 2 j.rev) + 0)
    simpa only [channelContour,operatorContour,Fin.append_left,Function.comp_apply,Fin.rev_rev,add_zero] using
      T.reorientedChannel_neutral (Fin.castAdd 2 j.rev)
  exit j := by
    change R.CurrentNeutral (neutralChannelWord side j) (T.reorientedChannel.portCurrent (Fin.natAdd 2 j) - 0)
    simpa only [channelContour,operatorContour,Fin.append_right,sub_zero] using
      T.reorientedChannel_neutral (Fin.natAdd 2 j)

/-- The original contour order is read through a cyclic rotation,
with the original input and output assignment roles visible. -/
theorem table_rotateNeutralChannel (a b c d : Fin l ⊕ Fin r) :
    T.rotateNeutralChannel.table ![a,b] ![c,d] = T.table ![c,a] ![d,b] := by
  change T.reorientedChannel.tensor (operatorContour ![c,d] ![a,b]) =
    T.gadget.tensor (operatorContour ![d,b] ![c,a])
  unfold reorientedChannel
  rw [ResidueBoundaryGadget.castMarkedWord_tensor,ResidueBoundaryGadget.rotateMarkedBoundary_tensor]
  congr 1
  funext i
  fin_cases i <;> rfl

end SymPlGH.TwoSorted.MarkedRectangularOperator
