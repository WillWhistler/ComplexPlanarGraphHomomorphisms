module

public import SymPlGH.Problem.Marked.MarkedRectangularOperator
public import SymPlGH.Problem.Marked.MarkedBoundaryRotate

/-!
# Bend the input of a placed marked map into a cup

Opening the old input as a second output reverses its current
and contour order. The cut rotates around the same marked graph
and retains every literal edge occurrence and vertex label.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped Classical

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P}

/-- The rectangular view of a two-sided native return, with rows
indexed by its outputs. -/
def MarkedTwoSidedReturn.asRectangular {u : Fin a → Bool} {p : Fin a → R.PortCurrent}
    (T : MarkedTwoSidedReturn R u p) : MarkedRectangularOperator R u u p p :=
  ⟨T.gadget,T.entry,T.exit⟩

/-- Casting the marked word keeps the input. -/
theorem ResidueBoundaryGadget.castMarkedWord_input {n : ℕ} {s t : Fin n → Bool} (same : s = t)
    (G : ResidueBoundaryGadget R s) : (same ▸ G : ResidueBoundaryGadget R t).input = G.input := by
  subst t
  rfl

namespace MarkedRectangularOperator

variable {u : Fin a → Bool} {v : Fin b → Bool} {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}
  (T : MarkedRectangularOperator R u v p q)

private theorem cup_rotate_word {S : Type} (x : Fin a → S) (y : Fin b → S) :
    operatorContour x y ∘ (finAddFlip : Fin (a+b) ≃ Fin (b+a)).symm = Fin.append y (x ∘ Fin.rev) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · have pos : (finAddFlip : Fin (a+b) ≃ Fin (b+a)).symm (Fin.castAdd a j) = Fin.natAdd a j :=
      (Equiv.symm_apply_eq _).mpr (finAddFlip_apply_natAdd j a).symm
    simp only [Function.comp_apply,pos,operatorContour,Fin.append_right,Fin.append_left]
  · have pos : (finAddFlip : Fin (a+b) ≃ Fin (b+a)).symm (Fin.natAdd b j) = Fin.castAdd b j :=
      (Equiv.symm_apply_eq _).mpr (finAddFlip_apply_castAdd j b).symm
    simp only [Function.comp_apply,pos,operatorContour,Fin.append_left,Fin.append_right]

private theorem nullaryContour {S : Type} (x : Fin b → S) :
    operatorContour Fin.elim0 x = x ∘ Fin.cast (Nat.zero_add b) := by
  unfold operatorContour
  have empty : (Fin.elim0 : Fin 0 → S) ∘ Fin.rev = Fin.elim0 := funext fun i => i.elim0
  rw [empty,Fin.elim0_append]

theorem cup_contour :
    (operatorContour u v ∘ (finAddFlip : Fin (a+b) ≃ Fin (b+a)).symm) ∘ Fin.cast (Nat.zero_add (b+a)) =
      operatorContour Fin.elim0 (Fin.append v (u ∘ Fin.rev)) := by
  rw [cup_rotate_word,nullaryContour]

def cupAtCut : ResidueBoundaryGadget R (operatorContour Fin.elim0 (Fin.append v (u ∘ Fin.rev))) :=
  cup_contour ▸ T.gadget.rotateMarkedBoundary.castMarkedBoundary (Nat.zero_add (b+a))

theorem cupAtCut_current (i : Fin (b+a)) :
    T.cupAtCut.portCurrent (Fin.natAdd 0 i) =
      T.gadget.portCurrent ((finAddFlip : Fin (a+b) ≃ Fin (b+a)).symm i) := by
  unfold cupAtCut
  rw [ResidueBoundaryGadget.castMarkedWord_current,ResidueBoundaryGadget.castMarkedBoundary_current,
    ResidueBoundaryGadget.rotateMarkedBoundary_current]
  have index : Fin.cast (Nat.zero_add (b+a)) (Fin.natAdd 0 i) = i := Fin.ext (Nat.zero_add _)
  rw [index]

/-- Place the old output first and its reversed input second, as
a nullary operator. The two exposed current words are opposite
on an original return. -/
def bendInput : MarkedRectangularOperator R Fin.elim0 (Fin.append v (u ∘ Fin.rev))
    Fin.elim0 (Fin.append q (fun i => -p i.rev)) where
  gadget := T.cupAtCut
  entry i := i.elim0
  exit i := by
    rw [T.cupAtCut_current]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · have pos : (finAddFlip : Fin (a+b) ≃ Fin (b+a)).symm (Fin.castAdd a j) = Fin.natAdd a j :=
        (Equiv.symm_apply_eq _).mpr (finAddFlip_apply_natAdd j a).symm
      rw [pos,Fin.append_left,Fin.append_left]
      exact T.exit j
    · have pos : (finAddFlip : Fin (a+b) ≃ Fin (b+a)).symm (Fin.natAdd b j) = Fin.castAdd b j :=
        (Equiv.symm_apply_eq _).mpr (finAddFlip_apply_castAdd j b).symm
      rw [pos,Fin.append_right,Fin.append_right,sub_neg_eq_add]
      simpa only [Function.comp_apply,Fin.rev_rev] using T.entry j.rev

/-- The bent tensor reads the same matrix entries at the two
consecutive intervals, with the dual coordinates reversed. -/
theorem table_bendInput (x : Fin a → Fin l ⊕ Fin r) (y : Fin b → Fin l ⊕ Fin r) :
    T.bendInput.table (Fin.append y (x ∘ Fin.rev)) Fin.elim0 = T.table y x := by
  change T.cupAtCut.tensor (operatorContour Fin.elim0 (Fin.append y (x ∘ Fin.rev))) = _
  unfold cupAtCut
  rw [ResidueBoundaryGadget.castMarkedWord_tensor,ResidueBoundaryGadget.castMarkedBoundary_tensor,
    nullaryContour]
  have pins : (Fin.append y (x ∘ Fin.rev) ∘ Fin.cast (Nat.zero_add (b+a))) ∘
      Fin.cast (Nat.zero_add (b+a)).symm = Fin.append y (x ∘ Fin.rev) := by
    funext i
    rfl
  rw [pins,T.gadget.rotateMarkedBoundary_tensor]
  change T.gadget.tensor (Fin.append y (x ∘ Fin.rev) ∘ finAddFlip) = _
  congr 1
  rw [← cup_rotate_word x y]
  funext i
  simp only [Function.comp_apply,Equiv.symm_apply_apply]

theorem dual_contour {S : Type} (x : Fin a → S) (y : Fin b → S) :
    operatorContour x y ∘ (finAddFlip : Fin (a+b) ≃ Fin (b+a)).symm =
      operatorContour (y ∘ Fin.rev) (x ∘ Fin.rev) := by
  rw [cup_rotate_word]
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp only [operatorContour,Fin.append_left,Fin.append_right,Function.comp_apply,Fin.rev_rev]

def rotatedDual : ResidueBoundaryGadget R (operatorContour (v ∘ Fin.rev) (u ∘ Fin.rev)) :=
  dual_contour u v ▸ T.gadget.rotateMarkedBoundary

theorem rotatedDual_current (i : Fin (b+a)) :
    T.rotatedDual.portCurrent i = T.gadget.portCurrent ((finAddFlip : Fin (a+b) ≃ Fin (b+a)).symm i) := by
  unfold rotatedDual
  rw [ResidueBoundaryGadget.castMarkedWord_current,ResidueBoundaryGadget.rotateMarkedBoundary_current]

/-- Turning the two intervals exchanges input and output and
uses the reversed dual word for each. The literal graph and marks
stay the same. -/
def dualTranspose : MarkedRectangularOperator R (v ∘ Fin.rev) (u ∘ Fin.rev)
    (fun i => -q i.rev) (fun i => -p i.rev) where
  gadget := T.rotatedDual
  entry i := by
    rw [T.rotatedDual_current]
    have pos : (finAddFlip : Fin (a+b) ≃ Fin (b+a)).symm (Fin.castAdd a i.rev) = Fin.natAdd a i.rev :=
      (Equiv.symm_apply_eq _).mpr (finAddFlip_apply_natAdd i.rev a).symm
    rw [pos,← sub_eq_add_neg]
    exact T.exit i.rev
  exit i := by
    rw [T.rotatedDual_current]
    have pos : (finAddFlip : Fin (a+b) ≃ Fin (b+a)).symm (Fin.natAdd b i) = Fin.castAdd b i :=
      (Equiv.symm_apply_eq _).mpr (finAddFlip_apply_castAdd i b).symm
    rw [pos,sub_neg_eq_add]
    simpa only [Function.comp_apply,Fin.rev_rev] using T.entry i.rev

/-- The table of the dual transpose at reversed arguments is the original table with the arguments
    exchanged. -/
theorem table_dualTranspose (x : Fin a → Fin l ⊕ Fin r) (y : Fin b → Fin l ⊕ Fin r) :
    T.dualTranspose.table (x ∘ Fin.rev) (y ∘ Fin.rev) = T.table y x := by
  change T.rotatedDual.tensor (operatorContour (y ∘ Fin.rev) (x ∘ Fin.rev)) = _
  unfold rotatedDual
  rw [ResidueBoundaryGadget.castMarkedWord_tensor,T.gadget.rotateMarkedBoundary_tensor]
  congr 1
  rw [← dual_contour x y]
  funext i
  simp only [Function.comp_apply,Equiv.symm_apply_apply]

end MarkedRectangularOperator
end SymPlGH.TwoSorted
