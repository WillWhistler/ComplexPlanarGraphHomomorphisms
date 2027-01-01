module

public import SymPlGH.Problem.Marked.MarkedOrderedReindex
public import SymPlGH.Problem.Marked.MarkedReflectionDrawing
public import SymPlGH.Problem.Marked.MarkedSeamCurrent
public import SymPlGH.Problem.Marked.MarkedBoundarySeamValue

/-!
# Actual two-sided marked returns in series

The incoming interval of a planar operator is read in reverse
contour order. Its outgoing interval is read in forward contour
order. Both represent the same ordered wire.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped Classical BigOperators

variable {l r b : ℕ} {P : Presentation l r} {R : ResiduePalette P}

/-- The sum of two neutral currents is neutral. -/
theorem ResiduePalette.currentNeutral_add (R : ResiduePalette P) (side : Bool)
    {x y : R.PortCurrent} (hx : R.CurrentNeutral side x) (hy : R.CurrentNeutral side y) :
    R.CurrentNeutral side (x+y) := by
  cases side <;> simp_all [CurrentNeutral]

namespace ResidueBoundaryGadget

variable {n : ℕ} {word : Fin n → Bool} (G : ResidueBoundaryGadget R word)

/-- Reverse only the physical order of the cut, retaining all
weight labels. -/
def reverseOrderedMarked : ResidueBoundaryGadget R (word ∘ Fin.rev) :=
  G.reindexMarkedPorts Fin.revPerm G.ordered.reverse_order

/-- Reversing the boundary reverses the tensor arguments. -/
theorem reverseOrderedMarked_tensor (pins : Fin n → Fin l ⊕ Fin r) :
    G.reverseOrderedMarked.tensor pins = G.tensor (pins ∘ Fin.rev) :=
  G.reindexMarkedPorts_tensor _ _ _

/-- Reversing the boundary reverses the currents. -/
theorem reverseOrderedMarked_current (i : Fin n) :
    G.reverseOrderedMarked.portCurrent i = G.portCurrent i.rev := rfl

end ResidueBoundaryGadget

/-- The colour word of a return: the reversed wire followed by the wire. -/
def orderedReturnWord (wire : Fin b → Bool) : Fin (b+b) → Bool :=
  Fin.append (wire ∘ Fin.rev) wire

/-- A placed return carries the two signed current words on
opposite contour intervals. The palette's test reads the component
of the actual shore. -/
structure MarkedTwoSidedReturn (R : ResiduePalette P)
    (wire : Fin b → Bool) (outgoing : Fin b → R.PortCurrent) where
  gadget : ResidueBoundaryGadget R (orderedReturnWord wire)
  entry : ∀ j, R.CurrentNeutral (wire j) (gadget.portCurrent (Fin.castAdd b j.rev) + outgoing j)
  exit : ∀ j, R.CurrentNeutral (wire j) (gadget.portCurrent (Fin.natAdd b j) - outgoing j)

namespace MarkedTwoSidedReturn

variable {wire : Fin b → Bool} {current : Fin b → R.PortCurrent}
  (G H : MarkedTwoSidedReturn R wire current)

private theorem rev_natAdd_same (j : Fin b) :
    (Fin.natAdd b j).rev = Fin.castAdd b j.rev := by
  apply Fin.ext
  simp only [Fin.val_rev,Fin.val_natAdd,Fin.val_castAdd]
  omega

theorem rev_castAdd_rev_same (j : Fin b) :
    (Fin.castAdd b j.rev).rev = Fin.natAdd b j := by
  rw [← rev_natAdd_same,Fin.rev_rev]

private theorem contourReverse_append {S : Type} (x y : Fin b → S) :
    Fin.append (x ∘ Fin.rev) y ∘ Fin.rev = Fin.append (y ∘ Fin.rev) x := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · have reverse : (Fin.castAdd b j).rev = Fin.natAdd b j.rev := by
      simpa only [Fin.rev_rev] using rev_castAdd_rev_same j.rev
    simp only [Function.comp_apply,reverse,Fin.append_right,Fin.append_left]
  · simp only [Function.comp_apply,rev_natAdd_same,Fin.append_left,Fin.append_right,Fin.rev_rev]

theorem MarkedMarkedTwoSidedReturn.seriesTags :
    ∀ j : Fin b, orderedReturnWord wire (Fin.natAdd b j) =
      (orderedReturnWord wire ∘ Fin.rev) (Fin.natAdd b j) := by
  intro j
  simp only [orderedReturnWord,Function.comp_apply,Fin.append_right,rev_natAdd_same,Fin.append_left,Fin.rev_rev]
open MarkedMarkedTwoSidedReturn

theorem seriesLaw : G.gadget.MarkedSeamLaw H.gadget.reverseOrderedMarked :=
  G.gadget.markedSeamLaw_of_portCurrents H.gadget.reverseOrderedMarked (by
    intro j
    simp only [orderedReturnWord,Fin.append_right]
    change R.CurrentNeutral (wire j) (G.gadget.portCurrent (Fin.natAdd b j) +
      H.gadget.portCurrent (Fin.natAdd b j).rev)
    rw [rev_natAdd_same]
    have both := R.currentNeutral_add (wire j) (G.exit j) (H.entry j)
    have sum :
        (G.gadget.portCurrent (Fin.natAdd b j) - current j) +
          (H.gadget.portCurrent (Fin.castAdd b j.rev) + current j) =
        G.gadget.portCurrent (Fin.natAdd b j) + H.gadget.portCurrent (Fin.castAdd b j.rev) := by abel
    rwa [sum] at both)

theorem series_word :
    boundarySeamWord (orderedReturnWord wire) (orderedReturnWord wire ∘ Fin.rev) =
      orderedReturnWord wire := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [boundarySeamWord,Fin.append_left]
  · simp only [boundarySeamWord,Fin.append_right,Function.comp_apply,rev_castAdd_rev_same,orderedReturnWord]

def seriesGadget : ResidueBoundaryGadget R (orderedReturnWord wire) :=
  series_word ▸ G.gadget.joinMarkedSeam H.gadget.reverseOrderedMarked seriesTags (G.seriesLaw H)

theorem seriesGadget_current (i : Fin (b+b)) :
    (G.seriesGadget H).portCurrent i =
      boundarySeamWord G.gadget.portCurrent H.gadget.reverseOrderedMarked.portCurrent i := by
  let J := G.gadget.joinMarkedSeam H.gadget.reverseOrderedMarked seriesTags (G.seriesLaw H)
  exact (ResidueBoundaryGadget.castMarkedWord_current series_word J i).trans
    (congrFun (G.gadget.joinMarkedSeam_portCurrent H.gadget.reverseOrderedMarked seriesTags
      (G.seriesLaw H)) i)

/-- Join the outgoing interval to the incoming interval and retain
both exterior sides with their original current words. -/
def series : MarkedTwoSidedReturn R wire current where
  gadget := G.seriesGadget H
  entry j := by
    rw [G.seriesGadget_current H]
    simpa only [boundarySeamWord,Fin.append_left] using G.entry j
  exit j := by
    rw [G.seriesGadget_current H]
    simpa only [boundarySeamWord,Fin.append_right,ResidueBoundaryGadget.reverseOrderedMarked_current,
      rev_castAdd_rev_same] using H.exit j

/-- The matrix read uses one ordered set of colours on each rail. -/
def table : Matrix (Fin b → Fin l ⊕ Fin r) (Fin b → Fin l ⊕ Fin r) P.field.K :=
  Matrix.of fun x y => G.gadget.tensor (Fin.append (x ∘ Fin.rev) y)

/-- The table of a series composite is the product of the tables. -/
theorem table_series :
    (G.series H).table = G.table * H.table := by
  ext x y
  let J := G.gadget.joinMarkedSeam H.gadget.reverseOrderedMarked seriesTags (G.seriesLaw H)
  let pins := Fin.append (x ∘ Fin.rev) y
  have read := (ResidueBoundaryGadget.castMarkedWord_tensor series_word J pins).trans
    (congrFun (G.gadget.joinMarkedSeam_tensor H.gadget.reverseOrderedMarked seriesTags (G.seriesLaw H)) pins)
  change (series_word ▸ J : ResidueBoundaryGadget R (orderedReturnWord wire)).tensor pins = _
  rw [read,Matrix.mul_apply,boundarySeamContraction]
  apply Finset.sum_congr (by ext; simp)
  intro z _
  simp only [pins,Fin.append_left,Fin.append_right,table,Matrix.of_apply,
    ResidueBoundaryGadget.reverseOrderedMarked_tensor]
  congr 1
  have order : (fun j : Fin b => y j.rev) = y ∘ Fin.rev := rfl
  rw [order,contourReverse_append]

end MarkedTwoSidedReturn
end SymPlGH.TwoSorted
