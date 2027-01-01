module

public import SymPlGH.Problem.Marked.MarkedChannelRotation

/-!
# The ordered cut of a two-sort Gram

A neutral boundary with cyclic word `T,S,S,T` has two cuts.
The Gram has ordered source and target `S,T`. Moving the first
port to the end makes a channel from `S,S` to `T,T`. The
rotation keeps the marked graph and all its port currents.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open scoped Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

/-- Two ordinary sites in their indicated boundary order. -/
abbrev mixedChannelWord (s t : Bool) : Fin 2 → Bool :=
  Fin.append (fun _ : Fin 1 => s) (fun _ : Fin 1 => t)

variable {s t : Bool}
  (G : MarkedRectangularOperator R (mixedChannelWord s t) (mixedChannelWord s t)
    (fun _ => 0) (fun _ => 0))

local notation "oldWord[" a "," b "]" => operatorContour (mixedChannelWord a b) (mixedChannelWord a b)
local notation "newWord[" a "," b "]" => operatorContour (neutralChannelWord a) (neutralChannelWord b)
theorem mixedChannelTags (s t : Bool) :
    oldWord[s,t] ∘ (finAddFlip : Fin (1+3) ≃ Fin (3+1)).symm = newWord[s,t] := by
  funext i
  fin_cases i <;> rfl

theorem mixedChannelCurrent (i : Fin 4) :
    R.CurrentNeutral (oldWord[s,t] i) (G.gadget.portCurrent i) := by
  refine Fin.addCases (m := 2) (n := 2)
    (motive := fun k => R.CurrentNeutral (oldWord[s,t] k) (G.gadget.portCurrent k)) ?_ ?_ i
  · intro j
    simpa only [operatorContour,Fin.append_left,Function.comp_apply,Fin.rev_rev,add_zero] using G.entry j.rev
  · intro j
    simpa only [operatorContour,Fin.append_right,sub_zero] using G.exit j

def mixedChannelAtCut : ResidueBoundaryGadget R newWord[s,t] :=
  (mixedChannelTags s t) ▸ (G.gadget.rotateMarkedBoundary (a := 1) (b := 3))

theorem mixedChannelAtCut_neutral (i : Fin 4) :
    R.CurrentNeutral (newWord[s,t] i) (G.mixedChannelAtCut.portCurrent i) := by
  unfold mixedChannelAtCut
  rw [ResidueBoundaryGadget.castMarkedWord_current,ResidueBoundaryGadget.rotateMarkedBoundary_current,
    ← mixedChannelTags]
  exact G.mixedChannelCurrent _


/-- The native rotation from the Gram cut to the channel cut. -/
def rotateNeutralMixedChannel :
    MarkedRectangularOperator R (neutralChannelWord s) (neutralChannelWord t)
      (fun _ => 0) (fun _ => 0) where
  gadget := G.mixedChannelAtCut
  entry j := by
    simpa only [operatorContour,Fin.append_left,Function.comp_apply,Fin.rev_rev,add_zero] using
      G.mixedChannelAtCut_neutral (Fin.castAdd 2 j.rev)
  exit j := by
    simpa only [operatorContour,Fin.append_right,sub_zero] using G.mixedChannelAtCut_neutral (Fin.natAdd 2 j)

/-- Read the rotated table at the original ordered pins. -/
theorem table_rotateNeutralMixedChannel (a b c d : Fin l ⊕ Fin r) :
    G.rotateNeutralMixedChannel.table ![a,b] ![c,d] = G.table ![c,a] ![d,b] := by
  change G.mixedChannelAtCut.tensor (operatorContour ![c,d] ![a,b]) =
    G.gadget.tensor (operatorContour ![d,b] ![c,a])
  unfold mixedChannelAtCut
  rw [ResidueBoundaryGadget.castMarkedWord_tensor,ResidueBoundaryGadget.rotateMarkedBoundary_tensor]
  congr 1
  funext i
  fin_cases i <;> rfl

end SymPlGH.TwoSorted.MarkedRectangularOperator
