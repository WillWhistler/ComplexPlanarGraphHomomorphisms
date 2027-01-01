module

public import SymPlGH.Problem.Marked.MarkedUnaryCurrent
public import SymPlGH.Problem.Marked.MarkedRectangularParallel
public import SymPlGH.Problem.Marked.MarkedCopyGatheringValue
public import SymPlGH.Problem.Marked.MarkedOpenSiteArc

/-!
# Pointwise product of two actual decoder maps

The two input intervals remain in ordered parallel. The two
outputs of the same shore meet at one terminal. All incident edges
and their marks are retained, and the output carries their sum current.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open SymPlGH (copyGatherPins)
open SymPlGH.TwoSorted.ResidueBoundaryGadget
open scoped Classical BigOperators

variable {l r a b n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}
  {u : Fin a → Bool} {v : Fin b → Bool} {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}

local notation "One" => (fun _ : Fin 1 => side)
local notation "Two" => (Fin.append (fun _ : Fin 1 => side) (fun _ : Fin 1 => side))
local notation "Colour" => Fin l ⊕ Fin r

theorem tail_same (w : Fin n → Bool) (i : Fin 2) :
    operatorContour w Two (Fin.natAdd n i) = side := by
  rw [operatorContour,Fin.append_right]
  fin_cases i <;> rfl

theorem product_contour (w : Fin n → Bool) :
    copyGatherWord (operatorContour w Two) side = operatorContour w One := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp only [copyGatherWord,operatorContour,Fin.append_left,Fin.append_right,Function.comp_apply]

private theorem product_pins (w : Fin n → Colour) (y : Fin 1 → Colour) :
    copyGatherPins (b := 1) (operatorContour w y) = operatorContour w (Fin.append y y) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [copyGatherPins,operatorContour,Fin.append_left,Function.comp_apply]
  · have last : Fin.last n = Fin.natAdd n (0 : Fin 1) := rfl
    simp only [copyGatherPins,operatorContour,Fin.append_right,last]
    fin_cases j <;> rfl

variable {currentL currentR : R.PortCurrent}

set_option backward.isDefEq.respectTransparency false in
/-- Merge two adjacent outputs, retaining the concatenated input
word and the sum current at the shared output vertex. -/
def mergeMarkedOutputs (G : MarkedRectangularOperator R u One p (fun _ => currentL))
    (H : MarkedRectangularOperator R v One q (fun _ => currentR)) :
    MarkedRectangularOperator R (Fin.append u v) One (Fin.append p q) (fun _ => currentL + currentR) where
  gadget := product_contour (Fin.append u v) ▸
    (G.parallel H).gadget.gatherMarkedCopy side (tail_same (Fin.append u v))
  entry i := by
    rw [castMarkedWord_current,gatherMarkedCopy_keptCurrent]
    exact (G.parallel H).entry i
  exit i := by
    have only : i = 0 := Subsingleton.elim _ _
    subst i
    rw [castMarkedWord_current]
    let whole := (G.parallel H).gadget
    let tail : Fin 2 → R.PortCurrent := fun j => whole.portCurrent (Fin.natAdd (a+b) j)
    let root := (whole.gatherMarkedCopy side (tail_same (Fin.append u v))).portCurrent (Fin.last (a+b))
    change R.CurrentNeutral side (root - (currentL + currentR))
    have merged := whole.gatherMarkedCopy_current_sum side (tail_same (Fin.append u v))
    change R.CurrentNeutral side (root - ∑ i : Fin 2, tail i) at merged
    rw [Fin.sum_univ_two] at merged
    have first : R.CurrentNeutral side (tail 0 - currentL) := by
      dsimp only [tail,whole]
      rw [show Fin.natAdd (a+b) (0 : Fin 2) = Fin.natAdd (a+b) (Fin.castAdd 1 (0 : Fin 1)) by rfl,
        G.parallel_exit_left_current H]
      exact G.exit 0
    have second : R.CurrentNeutral side (tail 1 - currentR) := by
      dsimp only [tail,whole]
      rw [show Fin.natAdd (a+b) (1 : Fin 2) = Fin.natAdd (a+b) (Fin.natAdd 1 (0 : Fin 1)) by rfl,
        G.parallel_exit_right_current H]
      exact H.exit 0
    have joined := R.currentNeutral_add side merged (R.currentNeutral_add side first second)
    have cancel : (root - (tail 0+tail 1)) + ((tail 0-currentL)+(tail 1-currentR)) =
        root - (currentL+currentR) := by abel
    rwa [cancel] at joined

/-- The shared output is the common pin of the two actual tables. -/
theorem table_mergeMarkedOutputs (G : MarkedRectangularOperator R u One p (fun _ => currentL))
    (H : MarkedRectangularOperator R v One q (fun _ => currentR)) (x : Fin a → Colour)
    (z : Fin b → Colour) (y : Fin 1 → Colour) :
    (G.mergeMarkedOutputs H).table y (Fin.append x z) = G.table y x * H.table y z := by
  change (product_contour (Fin.append u v) ▸
    (G.parallel H).gadget.gatherMarkedCopy side (tail_same (Fin.append u v)) :
      ResidueBoundaryGadget R (operatorContour (Fin.append u v) One)).tensor
    (operatorContour (Fin.append x z) y) = _
  rw [castMarkedWord_tensor,gatherMarkedCopy_tensor,product_pins]
  exact G.table_parallel H x z y y

/-- Merge neutral decoder outputs at the same ordered placement. -/
def decoderProduct (G : MarkedRectangularOperator R u One p 0)
    (H : MarkedRectangularOperator R v One q 0) : MarkedRectangularOperator R (Fin.append u v) One (Fin.append p q) 0 where
  gadget := (G.mergeMarkedOutputs H).gadget
  entry := (G.mergeMarkedOutputs H).entry
  exit i := by
    have exit := (G.mergeMarkedOutputs H).exit i
    change R.CurrentNeutral side ((G.mergeMarkedOutputs H).gadget.portCurrent (Fin.natAdd (a+b) i) -
      ((0 : R.PortCurrent)+0)) at exit
    rw [add_zero] at exit
    exact exit

/-- The product is the actual table read at a common output colour. -/
theorem decoderProduct_table (G : MarkedRectangularOperator R u One p 0)
    (H : MarkedRectangularOperator R v One q 0) (x : Fin a → Colour) (z : Fin b → Colour)
    (y : Fin 1 → Colour) :
    (G.decoderProduct H).table y (Fin.append x z) = G.table y x * H.table y z :=
  G.table_mergeMarkedOutputs H x z y

end SymPlGH.TwoSorted.MarkedRectangularOperator
