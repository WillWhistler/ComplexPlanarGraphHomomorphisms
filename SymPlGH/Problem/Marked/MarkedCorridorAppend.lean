module

public import SymPlGH.Problem.Marked.MarkedOrderedReindex
public import SymPlGH.Problem.Marked.MarkedSeamCurrent
public import SymPlGH.Problem.Marked.MarkedBoundarySeamValue

/-!
# Extend an ordered marked corridor by one child

The child is placed with the reversed outgoing interval followed by
the common seam. Sewing retains the old exterior interval, then
the child's data, then its outgoing seam in their carrier order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped Classical

variable {a b c l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

/-- The child contour with its outgoing block reversed and its
incoming seam last. -/
def corridorChildWord (datum : Fin c → Bool) (outgoing incoming : Fin b → Bool) :
    Fin ((c+b)+b) → Bool :=
  Fin.append (Fin.append datum outgoing ∘ Fin.rev) incoming

/-- The compiled exterior row after the relative graft,
including its next whole seam. -/
def corridorAppendRow {S : Type} (left : Fin (a+b) → S) (right : Fin ((c+b)+b) → S) :
    Fin ((a+c)+b) → S :=
  boundarySeamWord left right ∘ Fin.cast (Nat.add_assoc a c b)

/-- Appending a child row replaces the incoming word by the child datum and outgoing word. -/
theorem corridorAppendRow_word (outside : Fin a → Bool) (datum : Fin c → Bool)
    (outgoing incoming : Fin b → Bool) :
    corridorAppendRow (Fin.append outside incoming) (corridorChildWord datum outgoing incoming) =
      Fin.append (Fin.append outside datum) outgoing := by
  have grouped : boundarySeamWord (Fin.append outside incoming) (corridorChildWord datum outgoing incoming) =
      Fin.append outside (Fin.append datum outgoing) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp only [boundarySeamWord,corridorChildWord,Fin.append_left,Fin.append_right,
        Function.comp_apply,Fin.rev_rev]
  rw [corridorAppendRow,grouped]
  exact (Fin.append_assoc outside datum outgoing).symm

namespace ResidueBoundaryGadget

variable {outside : Fin a → Bool} {datum : Fin c → Bool} {outgoing incoming : Fin b → Bool}
  (G : ResidueBoundaryGadget R (Fin.append outside incoming))
  (H : ResidueBoundaryGadget R (corridorChildWord datum outgoing incoming))
  (neutral : ∀ j : Fin b, R.CurrentNeutral (incoming j)
    (G.portCurrent (Fin.natAdd a j) + H.portCurrent (Fin.natAdd (c+b) j)))

theorem corridorPorts_match :
    ∀ j : Fin b, Fin.append outside incoming (Fin.natAdd a j) =
      corridorChildWord datum outgoing incoming (Fin.natAdd (c+b) j) := by
  intro j
  simp only [corridorChildWord,Fin.append_right]

include neutral in
theorem corridorSeam_legal : G.MarkedSeamLaw H :=
  G.markedSeamLaw_of_portCurrents H (by
    intro j
    simpa only [Fin.append_right] using neutral j)

/-- Attach one already placed child in the same marked language,
retaining the inherited carrier order at the new exterior. -/
def appendMarkedCorridor :
    ResidueBoundaryGadget R (Fin.append (Fin.append outside datum) outgoing) :=
  corridorAppendRow_word outside datum outgoing incoming ▸
    (G.joinMarkedSeam H (corridorPorts_match (outside := outside) (datum := datum) (outgoing := outgoing))
      (corridorSeam_legal G H neutral)).castMarkedBoundary (Nat.add_assoc a c b)

/-- All surviving currents are pulled back from the original
pieces, in the complete outgoing carrier row. -/
theorem appendMarkedCorridor_current :
    (G.appendMarkedCorridor H neutral).portCurrent = corridorAppendRow G.portCurrent H.portCurrent := by
  funext i
  let matched := corridorPorts_match (outside := outside) (datum := datum) (outgoing := outgoing) (incoming := incoming)
  let law := corridorSeam_legal G H neutral
  let J := G.joinMarkedSeam H matched law
  let casted : ResidueBoundaryGadget R (corridorAppendRow (Fin.append outside incoming)
      (corridorChildWord datum outgoing incoming)) := J.castMarkedBoundary (Nat.add_assoc a c b)
  exact (castMarkedWord_current (corridorAppendRow_word outside datum outgoing incoming) casted i).trans
    ((J.castMarkedBoundary_current (Nat.add_assoc a c b) i).trans
      (congrFun (G.joinMarkedSeam_portCurrent H matched law) (Fin.cast (Nat.add_assoc a c b) i)))

/-- Appending a marked corridor gives the tensor that is the boundary seam contraction of the two
    tensors, after reassociating the pins. -/
theorem appendMarkedCorridor_tensor (pins : Fin ((a+c)+b) → Fin l ⊕ Fin r) :
    (G.appendMarkedCorridor H neutral).tensor pins =
      boundarySeamContraction G.tensor H.tensor (pins ∘ Fin.cast (Nat.add_assoc a c b).symm) := by
  let matched := corridorPorts_match (outside := outside) (datum := datum) (outgoing := outgoing) (incoming := incoming)
  let law := corridorSeam_legal G H neutral
  let J := G.joinMarkedSeam H matched law
  let casted : ResidueBoundaryGadget R (corridorAppendRow (Fin.append outside incoming)
      (corridorChildWord datum outgoing incoming)) := J.castMarkedBoundary (Nat.add_assoc a c b)
  exact (castMarkedWord_tensor (corridorAppendRow_word outside datum outgoing incoming) casted pins).trans
    ((J.castMarkedBoundary_tensor (Nat.add_assoc a c b) pins).trans
      (congrFun (G.joinMarkedSeam_tensor H matched law) (pins ∘ Fin.cast (Nat.add_assoc a c b).symm)))

end ResidueBoundaryGadget
end SymPlGH.TwoSorted
