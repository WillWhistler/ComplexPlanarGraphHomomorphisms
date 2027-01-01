module

public import SymPlGH.Problem.Marked.MarkedPortSplice
public import SymPlGH.Problem.Marked.MarkedDiscControlledSeries

/-!
# Replace one output of an ordered marked operator

The host input joins the interval before the replaced site.
At that site the two old currents cancel. The ordered patch
adds its own output interval between the two retained words.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open SymPlGH.TwoSorted.ResidueBoundaryGadget
open scoped BigOperators Classical

variable {l r m a b c : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    {input : Fin m → Bool} {before : Fin a → Bool} {after : Fin b → Bool}
    {patch : Fin c → Bool} {side : Bool} {charge : R.PortCurrent}
    {incoming : Fin m → R.PortCurrent} {first : Fin a → R.PortCurrent}
    {last : Fin b → R.PortCurrent} {outgoing : Fin c → R.PortCurrent}

local notation "one[" value "]" => (fun _ : Fin 1 => value)

variable (G : MarkedRectangularOperator R input
    (Fin.append before (Fin.append (fun _ : Fin 1 => side) after))
    incoming (Fin.append first (Fin.append (fun _ : Fin 1 => charge) last)))
  (H : MarkedRectangularOperator R (fun _ : Fin 1 => side) patch (fun _ : Fin 1 => charge) outgoing)

private theorem outputSplice_associate {T : Type} {k : ℕ}
    (x : Fin m → T) (y : Fin a → T) (z : Fin k → T) :
    Fin.append (Fin.append x y) z ∘ Fin.cast (Nat.add_assoc m a k).symm = Fin.append x (Fin.append y z) := by
  rw [Fin.append_assoc]
  funext i
  simp only [Function.comp_apply,Fin.cast_cast,Fin.cast_eq_self]

theorem outputSpliceHost_word :
    operatorContour input (Fin.append before (Fin.append one[side] after)) ∘
      Fin.cast (Nat.add_assoc m a (1+b)) =
      Fin.append (Fin.append (input ∘ Fin.rev) before) (Fin.append one[side] after) :=
  (Fin.append_assoc (input ∘ Fin.rev) before (Fin.append one[side] after)).symm

def outputSpliceHost :
    ResidueBoundaryGadget R (Fin.append (Fin.append (input ∘ Fin.rev) before) (Fin.append one[side] after)) :=
  G.gadget.retypeMarkedBoundary (Nat.add_assoc m a (1+b)) outputSpliceHost_word

def outputSplicePatch : ResidueBoundaryGadget R (Fin.append (patch ∘ Fin.rev) one[side]) :=
  H.gadget.turnOperatorCut

theorem output_splice_balance :
    R.CurrentNeutral side
      (G.outputSpliceHost.portCurrent (Fin.natAdd (m+a) (Fin.castAdd b (0 : Fin 1))) +
        H.outputSplicePatch.portCurrent (Fin.natAdd c (0 : Fin 1))) := by
  let active := Fin.natAdd a (Fin.castAdd b (0 : Fin 1))
  have host : R.CurrentNeutral side (G.gadget.portCurrent (Fin.natAdd m active) - charge) := by
    simpa only [active,Fin.append_right,Fin.append_left] using G.exit active
  have insert : R.CurrentNeutral side
      (H.outputSplicePatch.portCurrent (Fin.natAdd c (0 : Fin 1)) + charge) := by
    change R.CurrentNeutral side (H.gadget.turnOperatorCut.portCurrent (Fin.natAdd c (0 : Fin 1)) + charge)
    rw [H.gadget.turnOperatorCut_exitCurrent]
    exact H.entry 0
  have address : Fin.cast (Nat.add_assoc m a (1+b)) (Fin.natAdd (m+a) (Fin.castAdd b (0 : Fin 1))) =
      Fin.natAdd m active := by
    apply Fin.ext
    simp only [Fin.val_cast,Fin.val_natAdd,Fin.val_castAdd,active,Nat.add_assoc]
  rw [outputSpliceHost,retypeMarkedBoundary_current,Function.comp_apply,address]
  convert R.currentNeutral_add side host insert using 1
  abel

theorem outputSpliceGadget_word :
    Fin.append (Fin.append (input ∘ Fin.rev) before) (Fin.append patch after) ∘
      Fin.cast (Nat.add_assoc m a (c+b)).symm =
      operatorContour input (Fin.append before (Fin.append patch after)) :=
  outputSplice_associate (input ∘ Fin.rev) before (Fin.append patch after)

def outputSpliceGadget :
    ResidueBoundaryGadget R (operatorContour input (Fin.append before (Fin.append patch after))) :=
  (G.outputSpliceHost.spliceMarkedPort H.outputSplicePatch (G.output_splice_balance H)).retypeMarkedBoundary
    (Nat.add_assoc m a (c+b)).symm outputSpliceGadget_word

/-- Replace the active output with the full original patch. Both
retained intervals and every original input keep their currents. -/
def spliceOutput :
    MarkedRectangularOperator R input (Fin.append before (Fin.append patch after))
      incoming (Fin.append first (Fin.append outgoing last)) where
  gadget := G.outputSpliceGadget H
  entry i := by
    rw [outputSpliceGadget,retypeMarkedBoundary_current,Function.comp_apply]
    have address : Fin.cast (Nat.add_assoc m a (c+b)).symm (Fin.castAdd (a+(c+b)) i.rev) =
        Fin.castAdd (c+b) (Fin.castAdd a i.rev) := rfl
    rw [address,spliceMarkedPort_leftCurrent,outputSpliceHost,retypeMarkedBoundary_current,
      Function.comp_apply]
    exact G.entry i
  exit j := by
    rw [outputSpliceGadget,retypeMarkedBoundary_current,Function.comp_apply]
    refine Fin.addCases (fun i => ?_) (fun rest => ?_) j
    · have address : Fin.cast (Nat.add_assoc m a (c+b)).symm
          (Fin.natAdd m (Fin.castAdd (c+b) i)) = Fin.castAdd (c+b) (Fin.natAdd m i) := rfl
      rw [address,spliceMarkedPort_leftCurrent,outputSpliceHost,retypeMarkedBoundary_current,
        Function.comp_apply]
      have original : Fin.cast (Nat.add_assoc m a (1+b)) (Fin.castAdd (1+b) (Fin.natAdd m i)) =
          Fin.natAdd m (Fin.castAdd (1+b) i) := rfl
      rw [original]
      simpa only [Fin.append_left] using G.exit (Fin.castAdd (1+b) i)
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) rest
      · have address : Fin.cast (Nat.add_assoc m a (c+b)).symm
            (Fin.natAdd m (Fin.natAdd a (Fin.castAdd b i))) = Fin.natAdd (m+a) (Fin.castAdd b i) := by
          apply Fin.ext
          simp only [Fin.val_cast,Fin.val_natAdd,Fin.val_castAdd,Nat.add_assoc]
        rw [address,spliceMarkedPort_patchCurrent]
        simp only [Fin.append_right,Fin.append_left]
        change R.CurrentNeutral (patch i) (H.gadget.turnOperatorCut.portCurrent (Fin.castAdd 1 i.rev) - outgoing i)
        rw [ResidueBoundaryGadget.turnOperatorCut_entryCurrent]
        exact H.exit i
      · have address : Fin.cast (Nat.add_assoc m a (c+b)).symm
            (Fin.natAdd m (Fin.natAdd a (Fin.natAdd c i))) = Fin.natAdd (m+a) (Fin.natAdd c i) := by
          apply Fin.ext
          simp only [Fin.val_cast,Fin.val_natAdd,Nat.add_assoc]
        rw [address,spliceMarkedPort_rightCurrent,outputSpliceHost,retypeMarkedBoundary_current,
          Function.comp_apply]
        have original : Fin.cast (Nat.add_assoc m a (1+b)) (Fin.natAdd (m+a) (Fin.natAdd 1 i)) =
            Fin.natAdd m (Fin.natAdd a (Fin.natAdd 1 i)) := by
          apply Fin.ext
          simp only [Fin.val_cast,Fin.val_natAdd,Nat.add_assoc]
        rw [original]
        simpa only [Fin.append_right] using G.exit (Fin.natAdd a (Fin.natAdd 1 i))

local notation "Colour" => Fin l ⊕ Fin r

/-- The new splice sums the original common site and preserves
every original input and retained output coordinate. -/
theorem table_spliceOutput (x : Fin m → Colour) (u : Fin a → Colour)
    (v : Fin c → Colour) (w : Fin b → Colour) :
    (G.spliceOutput H).table (Fin.append u (Fin.append v w)) x =
      ∑ z : Colour, G.table (Fin.append u (Fin.append one[z] w)) x * H.table v one[z] := by
  change (G.outputSpliceGadget H).tensor (Fin.append (x ∘ Fin.rev) (Fin.append u (Fin.append v w))) = _
  rw [outputSpliceGadget,← outputSplice_associate (x ∘ Fin.rev) u (Fin.append v w),
    retypeMarkedBoundary_tensor,spliceMarkedPort_tensor]
  apply Finset.sum_congr rfl
  intro z _
  rw [outputSpliceHost,Fin.append_assoc (x ∘ Fin.rev) u (Fin.append one[z] w),retypeMarkedBoundary_tensor]
  exact congrArg (_ * ·) (H.gadget.turnOperatorCut_tensor one[z] v)

end SymPlGH.TwoSorted.MarkedRectangularOperator
