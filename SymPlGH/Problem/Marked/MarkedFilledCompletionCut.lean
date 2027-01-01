module

public import SymPlGH.Problem.Marked.MarkedUnbendTail

/-!
# The paid cut of a filled completion
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {side : Bool} {word : Fin n → Bool} {currents : Fin n → R.PortCurrent}

local notation "Colour" => Fin l ⊕ Fin r
local notation "site" => (fun _ : Fin 1 => side)

theorem single_trailing_word : Fin.append word (site ∘ Fin.rev) = Fin.snoc word side :=
  Fin.append_right_eq_snoc _ _

theorem single_trailing_current :
    Fin.append currents (fun i : Fin 1 => -(0 : Fin 1 → R.PortCurrent) i.rev) = Fin.snoc currents 0 := by
  have zeroTail : (fun i : Fin 1 => -(0 : Fin 1 → R.PortCurrent) i.rev) = fun _ => 0 := by
    funext i
    simp only [Pi.zero_apply, neg_zero]
  rw [zeroTail, Fin.append_right_eq_snoc]

def filledTail (A : MarkedRectangularOperator R (fun _ : Fin 1 => side) (Fin.snoc word side)
    0 (Fin.snoc currents 0)) :
    MarkedRectangularOperator R (fun _ : Fin 1 => side) (Fin.append word ((fun _ : Fin 1 => side) ∘ Fin.rev)) 0
      (Fin.append currents (fun i => -(0 : Fin 1 → R.PortCurrent) i.rev)) :=
  A.castWordsAndCurrents rfl (single_trailing_word (side := side) (word := word)).symm rfl
    (single_trailing_current (currents := currents)).symm

theorem completion_host_word : Fin.append site site = neutralChannelWord side := by
  funext i
  fin_cases i <;> rfl

theorem completion_host_current :
    Fin.append (0 : Fin 1 → R.PortCurrent) (0 : Fin 1 → R.PortCurrent) = 0 := by
  funext i
  fin_cases i <;> rfl

/-- Turn the final host leg of the original response to the
input. The two host slots retain their original input/output
order, and the old carrier word remains the output. -/
def filledCompletionCutWithCurrents
    (A : MarkedRectangularOperator R (fun _ : Fin 1 => side) (Fin.snoc word side) 0 (Fin.snoc currents 0))
    (mirror : MarkedMirrorPlacement R) :
    MarkedRectangularOperator R (neutralChannelWord side) word 0 currents :=
  let turned := (filledTail A).unbendTail (w := fun _ : Fin 1 => side) (q := (0 : Fin 1 → R.PortCurrent)) mirror
  turned.castWordsAndCurrents (completion_host_word (side := side)) rfl (completion_host_current (R := R)) rfl

/-- The paid cut still reads exactly the original response:
no colour is identified or summed by turning its final site. -/
theorem table_filledCompletionCutWithCurrents
    (G : MarkedRectangularOperator R (fun _ : Fin 1 => side) (Fin.snoc word side) 0 (Fin.snoc currents 0))
    (mirror : MarkedMirrorPlacement R) (embed : P.field.K →+* ℂ)
    (edges : ∀ x y, embed (P.block x y ^ (mirror.period - 1)) = star (embed (P.block x y)))
    (left : ∀ m x, embed (P.leftFields.get (mirror.leftLabel m) x) = star (embed (P.leftFields.get m x)))
    (right : ∀ m x, embed (P.rightFields.get (mirror.rightLabel m) x) = star (embed (P.rightFields.get m x)))
    (x z : Colour) (p : Fin n → Colour) :
    (G.filledCompletionCutWithCurrents mirror).table p ![x,z] = G.table (Fin.snoc p z) (fun _ => x) := by
  unfold filledCompletionCutWithCurrents
  rw [table_castWordsAndCurrents]
  have pair : (![x,z] : Fin 2 → Colour) = Fin.append (fun _ : Fin 1 => x) (fun _ : Fin 1 => z) := by
    funext i
    fin_cases i <;> rfl
  rw [pair]
  calc
    _ = (filledTail G).table (Fin.append p ((fun _ : Fin 1 => z) ∘ Fin.rev)) (fun _ => x) :=
      table_unbendTail (q := (0 : Fin 1 → R.PortCurrent)) (filledTail G) mirror embed edges left right _ _ _
    _ = _ := by
      rw [filledTail,table_castWordsAndCurrents,Fin.append_right_eq_snoc]
      rfl

end SymPlGH.TwoSorted.MarkedRectangularOperator
