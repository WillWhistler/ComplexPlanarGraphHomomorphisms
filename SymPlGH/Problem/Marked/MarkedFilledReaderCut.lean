module

public import SymPlGH.Problem.Marked.MarkedChannelRotation
/-!
# The original filled passage turned into its reader

Reverse the disc and move the last original host output to the
end of the contour. Its two original host ports are the Choi
outputs and the original occupied word is the reader input.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open SymPlGH.TwoSorted.ResidueBoundaryGadget

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P}

abbrev readerFlip (n : ℕ) : Fin (1 + (n + 1)) ≃ Fin (n + 2) :=
  finAddFlip

def readerOldPort (i : Fin (n + 2)) : Fin (1 + (n + 1)) :=
  ((readerFlip n).symm i).rev

private theorem readerOldPort_prefix (i : Fin (n + 2)) (early : i.val < n + 1) :
    (readerOldPort i).val = n - i.val := by
  let j : Fin (n + 1) := ⟨i.val,early⟩
  have forward : readerFlip n (Fin.natAdd 1 j) = i := by
    rw [finAddFlip_apply_natAdd]
    rfl
  have back : (readerFlip n).symm i = Fin.natAdd 1 j := (Equiv.symm_apply_eq _).mpr forward.symm
  rw [readerOldPort,back]
  simp only [Fin.val_rev,Fin.val_natAdd,j]
  omega

theorem readerOldPort_word (j : Fin n) :
    readerOldPort (Fin.castAdd 2 j.rev) = Fin.natAdd 1 j.castSucc := by
  apply Fin.ext
  have bound := j.isLt
  rw [readerOldPort_prefix]
  · simp only [Fin.val_castAdd,Fin.val_rev,Fin.val_natAdd,Fin.val_castSucc]
    omega
  · simp only [Fin.val_castAdd,Fin.val_rev]
    omega

theorem readerOldPort_input :
    readerOldPort (Fin.natAdd n (0 : Fin 2)) = Fin.castAdd (n + 1) (0 : Fin 1).rev := by
  apply Fin.ext
  rw [readerOldPort_prefix]
  · simp [Fin.val_natAdd]
  · simp [Fin.val_natAdd]

theorem readerOldPort_output :
    readerOldPort (Fin.natAdd n (1 : Fin 2)) = Fin.natAdd 1 (Fin.last n) := by
  have forward : readerFlip n (Fin.castAdd (n + 1) (0 : Fin 1)) = Fin.natAdd n (1 : Fin 2) := by
    rw [finAddFlip_apply_castAdd]
    exact Fin.ext (by simp [Fin.val_natAdd])
  have back : (readerFlip n).symm (Fin.natAdd n (1 : Fin 2)) = Fin.castAdd (n + 1) (0 : Fin 1) :=
    (Equiv.symm_apply_eq _).mpr forward.symm
  rw [readerOldPort,back]
  apply Fin.ext
  simp [Fin.val_rev,Nat.add_comm 1 n]

private theorem readerContour {S : Type} (input output : S) (word : Fin n → S) :
    operatorContour (fun _ : Fin 1 => input) (Fin.snoc word output) ∘ readerOldPort =
      operatorContour word ![input,output] := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · have atInput := readerOldPort_word j.rev
    simp only [Fin.rev_rev] at atInput
    simp only [Function.comp_apply,atInput,operatorContour,Fin.append_left,Fin.append_right,
      Fin.snoc_castSucc]
  · fin_cases j
    · change operatorContour (fun _ : Fin 1 => input) (Fin.snoc word output)
        (readerOldPort (Fin.natAdd n (0 : Fin 2))) = _
      rw [readerOldPort_input]
      simp [operatorContour]
    · change operatorContour (fun _ : Fin 1 => input) (Fin.snoc word output)
        (readerOldPort (Fin.natAdd n (1 : Fin 2))) = _
      rw [readerOldPort_output,operatorContour,Fin.append_right,Fin.snoc_last]
      simp only [operatorContour,Fin.append_right]
      rfl

variable {side : Bool} {word : Fin n → Bool} {currents : Fin (n + 1) → R.PortCurrent}
  (G : MarkedRectangularOperator R (fun _ : Fin 1 => side) (Fin.snoc word side) 0 currents)

theorem MarkedFilledReaderCut.readerWord :
    ((operatorContour (fun _ : Fin 1 => side) (Fin.snoc word side)) ∘ Fin.rev) ∘ (readerFlip n).symm =
      operatorContour word (neutralChannelWord side) := by
  have tags : (![side,side] : Fin 2 → Bool) = neutralChannelWord side := by
    funext i
    fin_cases i <;> rfl
  rw [← tags]
  exact readerContour side side word
open MarkedFilledReaderCut

def filledReaderGadget : ResidueBoundaryGadget R (operatorContour word (neutralChannelWord side)) :=
  readerWord ▸ G.gadget.reverseOrderedMarked.rotateMarkedBoundary (a := 1) (b := n + 1)

theorem filledReaderGadget_current (i : Fin (n + 2)) :
    G.filledReaderGadget.portCurrent i = G.gadget.portCurrent (readerOldPort i) := by
  unfold filledReaderGadget
  rw [castMarkedWord_current,rotateMarkedBoundary_current,reverseOrderedMarked_current]
  rfl

/-- Move the original word to the reader input while retaining
the physical input and output on its two ordered host ports. -/
def filledReaderCutWithCurrents (input : Fin n → R.PortCurrent)
    (prior : ∀ j : Fin n, currents j.castSucc = -input j)
    (host : currents (Fin.last n) = 0) :
    MarkedRectangularOperator R word (neutralChannelWord side) input 0 where
  gadget := G.filledReaderGadget
  entry j := by
    rw [G.filledReaderGadget_current,readerOldPort_word]
    simpa only [Fin.snoc_castSucc,prior j,sub_neg_eq_add] using G.exit j.castSucc
  exit j := by
    rw [G.filledReaderGadget_current]
    fin_cases j
    · change R.CurrentNeutral side
        (G.gadget.portCurrent (readerOldPort (Fin.natAdd n (0 : Fin 2))) - 0)
      rw [readerOldPort_input]
      simpa only [Pi.zero_apply,add_zero,sub_zero] using G.entry 0
    · change R.CurrentNeutral side
        (G.gadget.portCurrent (readerOldPort (Fin.natAdd n (1 : Fin 2))) - 0)
      rw [readerOldPort_output]
      simpa only [Fin.snoc_last,host,sub_zero] using G.exit (Fin.last n)

/-- No field coefficient is changed when turning the original
filled state into the finite reader table. -/
theorem table_filledReaderCutWithCurrents (input : Fin n → R.PortCurrent)
    (prior : ∀ j : Fin n, currents j.castSucc = -input j)
    (host : currents (Fin.last n) = 0) (x z : Fin l ⊕ Fin r) (p : Fin n → Fin l ⊕ Fin r) :
    (G.filledReaderCutWithCurrents input prior host).table ![x,z] p =
      G.table (Fin.snoc p z) (fun _ => x) := by
  change G.filledReaderGadget.tensor (operatorContour p ![x,z]) =
    G.gadget.tensor (operatorContour (fun _ : Fin 1 => x) (Fin.snoc p z))
  unfold filledReaderGadget
  rw [castMarkedWord_tensor,rotateMarkedBoundary_tensor,reverseOrderedMarked_tensor]
  congr 1
  funext i
  have same := congrFun (readerContour x z p) (readerFlip n i.rev)
  simpa only [Function.comp_apply,readerOldPort,Equiv.symm_apply_apply,Fin.rev_rev] using same.symm

end SymPlGH.TwoSorted.MarkedRectangularOperator
