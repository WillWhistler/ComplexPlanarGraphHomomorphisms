module

public import SymPlGH.Problem.Marked.MarkedChannelRotation

/-!
# Bend an input packet at the same marked cut

Move the final input interval round the disc to the end of
the output. Its port order reverses and its currents change
sign. The remaining vertices keep their original assignments.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open SymPlGH.TwoSorted.ResidueBoundaryGadget

variable {l r a b c : ℕ} {P : Presentation l r} {R : ResiduePalette P}

theorem tail_before (a b c : ℕ) : b + (a+c) = (a+b)+c := by omega

def tailOldIndex (j : Fin (a+(c+b))) : Fin ((a+b)+c) :=
  Fin.cast (tail_before a b c) ((finAddFlip (m := b) (n := a+c)).symm
    (Fin.cast (Nat.add_assoc a c b).symm j))

private theorem tailOldIndex_front (j : Fin (a+(c+b))) (early : j.val < a+c) :
    (tailOldIndex (b := b) j).val = b + j.val := by
  let headPort : Fin (a+c) := ⟨j.val,early⟩
  have atPrefix : finAddFlip (Fin.natAdd b headPort) = Fin.cast (Nat.add_assoc a c b).symm j := by
    rw [finAddFlip_apply_natAdd]
    rfl
  have old := (Equiv.symm_apply_eq (finAddFlip (m := b) (n := a+c))).mpr atPrefix.symm
  rw [tailOldIndex,old]
  rfl

private theorem tailOldIndex_back (j : Fin (a+(c+b))) (late : a+c ≤ j.val) :
    (tailOldIndex (b := b) j).val = j.val - (a+c) := by
  let finalPort : Fin b := ⟨j.val - (a+c),by have bound := j.isLt; omega⟩
  have atSuffix : finAddFlip (Fin.castAdd (a+c) finalPort) = Fin.cast (Nat.add_assoc a c b).symm j := by
    rw [finAddFlip_apply_castAdd]
    apply Fin.ext
    simp only [Fin.val_natAdd,Fin.val_cast,finalPort]
    omega
  have old := (Equiv.symm_apply_eq (finAddFlip (m := b) (n := a+c))).mpr atSuffix.symm
  rw [tailOldIndex,old]
  rfl

theorem tailOldIndex_entry (i : Fin a) :
    tailOldIndex (Fin.castAdd (c+b) i.rev) = Fin.castAdd c (Fin.castAdd b i).rev := by
  apply Fin.ext
  rw [tailOldIndex_front]
  · simp only [Fin.val_rev,Fin.val_castAdd]
    have bound := i.isLt
    omega
  · have bound := i.rev.isLt
    simp only [Fin.val_castAdd]
    omega

theorem tailOldIndex_output (i : Fin c) :
    tailOldIndex (Fin.natAdd a (Fin.castAdd b i)) = Fin.natAdd (a+b) i := by
  apply Fin.ext
  rw [tailOldIndex_front]
  · simp only [Fin.val_natAdd,Fin.val_castAdd]
    omega
  · have bound := i.isLt
    simp only [Fin.val_natAdd,Fin.val_castAdd]
    omega

theorem tailOldIndex_bent (i : Fin b) :
    tailOldIndex (Fin.natAdd a (Fin.natAdd c i)) = Fin.castAdd c (Fin.natAdd a i.rev).rev := by
  apply Fin.ext
  rw [tailOldIndex_back]
  · simp only [Fin.val_natAdd,Fin.val_castAdd,Fin.val_rev]
    have bound := i.isLt
    omega
  · simp only [Fin.val_natAdd]
    omega

private theorem tail_contour {S : Type} (u : Fin a → S) (v : Fin c → S) (w : Fin b → S) :
    operatorContour (Fin.append u w) v ∘ tailOldIndex =
      operatorContour u (Fin.append v (w ∘ Fin.rev)) := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun k => ?_) j
  · have index := tailOldIndex_entry (c := c) (b := b) i.rev
    simp only [Fin.rev_rev] at index
    simp only [Function.comp_apply,index,operatorContour,Fin.append_left,Fin.rev_rev]
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · simp only [Function.comp_apply,tailOldIndex_output,operatorContour,Fin.append_right,Fin.append_left]
    · simp only [Function.comp_apply,tailOldIndex_bent,operatorContour,Fin.append_left,Fin.append_right,Fin.rev_rev]

variable {u : Fin a → Bool} {v : Fin c → Bool} {w : Fin b → Bool}
    {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent} {s : Fin c → R.PortCurrent}
    (G : MarkedRectangularOperator R (Fin.append u w) v (Fin.append p q) s)

theorem bent_tail_word :
    (((operatorContour (Fin.append u w) v ∘ Fin.cast (tail_before a b c)) ∘
      (finAddFlip (m := b) (n := a+c)).symm) ∘ Fin.cast (Nat.add_assoc a c b).symm) =
      operatorContour u (Fin.append v (w ∘ Fin.rev)) :=
  tail_contour u v w

def bentTailGadget : ResidueBoundaryGadget R (operatorContour u (Fin.append v (w ∘ Fin.rev))) :=
  bent_tail_word ▸ ((G.gadget.castMarkedBoundary (tail_before a b c)).rotateMarkedBoundary
    (a := b) (b := a+c)).castMarkedBoundary (Nat.add_assoc a c b).symm

theorem bentTailGadget_current (i : Fin (a+(c+b))) :
    G.bentTailGadget.portCurrent i = G.gadget.portCurrent (tailOldIndex i) := by
  unfold bentTailGadget tailOldIndex
  rw [castMarkedWord_current,castMarkedBoundary_current,rotateMarkedBoundary_current,castMarkedBoundary_current]

/-- Keep the first input interval and bend the final one after
the old outputs. The new output has the negated reverse currents. -/
def bendTail :
    MarkedRectangularOperator R u (Fin.append v (w ∘ Fin.rev)) p (Fin.append s (fun i => -q i.rev)) where
  gadget := G.bentTailGadget
  entry i := by
    rw [G.bentTailGadget_current,tailOldIndex_entry]
    simpa only [Fin.append_left] using G.entry (Fin.castAdd b i)
  exit j := Fin.addCases
    (fun i => by
      rw [G.bentTailGadget_current,tailOldIndex_output]
      simpa only [Fin.append_left] using G.exit i)
    (fun i => by
      rw [G.bentTailGadget_current,tailOldIndex_bent]
      simpa only [Fin.append_right,Function.comp_apply,sub_neg_eq_add] using G.entry (Fin.natAdd a i.rev)) j

/-- The bent coordinate reads the same original coefficient on
the original two cuts. -/
theorem table_bendTail (input : Fin a → Fin l ⊕ Fin r) (output : Fin c → Fin l ⊕ Fin r)
    (bent : Fin b → Fin l ⊕ Fin r) :
    G.bendTail.table (Fin.append output (bent ∘ Fin.rev)) input =
      G.table output (Fin.append input bent) := by
  change G.bentTailGadget.tensor (operatorContour input (Fin.append output (bent ∘ Fin.rev))) =
    G.gadget.tensor (operatorContour (Fin.append input bent) output)
  unfold bentTailGadget
  rw [castMarkedWord_tensor,castMarkedBoundary_tensor,rotateMarkedBoundary_tensor,castMarkedBoundary_tensor]
  congr 1
  funext i
  have read := congrFun (tail_contour input output bent)
    (Fin.cast (Nat.add_assoc a c b) (finAddFlip (Fin.cast (tail_before a b c).symm i)))
  simpa only [Function.comp_apply,tailOldIndex,Fin.cast_cast,Fin.cast_eq_self,Equiv.symm_apply_apply] using read.symm

end SymPlGH.TwoSorted.MarkedRectangularOperator
