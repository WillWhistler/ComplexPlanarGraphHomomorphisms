module

public import SymPlGH.Problem.Marked.MarkedOneInputGathering
public import SymPlGH.Problem.Marked.MarkedOperatorCup
public import SymPlGH.Problem.Marked.MarkedSourceBundle
public import SymPlGH.Problem.Native.NativeMatrixHostProduct
public import SymPlGH.Problem.Marked.MarkedMirror

/-!
# The signed two-arm source with its centre exposed

The centre is a single left input. The ordered right outputs
carry the positive and negative charges of the same source edge.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical BigOperators Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} (M : MarkedMirrorPlacement R)

def bracketPowers : Fin 2 → R.PortCurrent :=
  Fin.append (fun _ : Fin 1 => 1) (fun _ : Fin 1 => ((M.period - 1 : ℕ) : R.PortCurrent))

theorem bracket_pair_shore (b : Bool) :
    Fin.append (fun _ : Fin 1 => b) (fun _ : Fin 1 => b) = fun _ : Fin 2 => b := by
  funext i
  fin_cases i <;> rfl

def bracketSourcePair : MarkedRectangularOperator R
    (fun _ : Fin 2 => false) (fun _ : Fin 2 => true) (fun i => -bracketPowers M i) (bracketPowers M) :=
  (((markedSourceTurnBundle R 1).dualTranspose).parallel
    ((markedSourceTurnBundle R (M.period - 1)).dualTranspose)).castWordsAndCurrents
    (bracket_pair_shore false) (bracket_pair_shore true)
    (by
      funext i
      fin_cases i
      · change -(↑(1 : ℕ) : R.PortCurrent) = -1
        rw [Nat.cast_one]
      · rfl)
    (by
      funext i
      fin_cases i
      · change - -(↑(1 : ℕ) : R.PortCurrent) = 1
        rw [neg_neg, Nat.cast_one]
      · change - -((M.period - 1 : ℕ) : R.PortCurrent) = _
        rw [neg_neg]
        rfl)

private theorem bracketSourcePair_table (x : Fin l) (u v : Fin r) :
    (bracketSourcePair M).table
      (Fin.append (fun _ : Fin 1 => Sum.inr u) (fun _ : Fin 1 => Sum.inr v)) (fun _ => Sum.inl x) =
      P.block x u * P.block x v ^ (M.period - 1) := by
  have inputPins : (fun _ : Fin 2 => Sum.inl (β := Fin r) x) =
      Fin.append (fun _ : Fin 1 => Sum.inl x) (fun _ : Fin 1 => Sum.inl x) := by
    funext i
    fin_cases i <;> rfl
  rw [bracketSourcePair, table_castWordsAndCurrents, inputPins, MarkedRectangularOperator.table_parallel]
  have arm (n : ℕ) (y : Fin r) : (markedSourceTurnBundle R n).dualTranspose.table
      (fun _ => Sum.inr y) (fun _ => Sum.inl x) = P.block x y ^ n :=
    ((markedSourceTurnBundle R n).table_dualTranspose (fun _ => Sum.inr y) (fun _ => Sum.inl x)).trans
      (markedSourceTurnBundle_table R n x y)
  rw [arm, arm, pow_one]

theorem bracketPower_cast {k : ℕ} (dvd : k ∣ M.period) :
    ((M.period - 1 : ℕ) : ZMod k) + 1 = 0 := by
  rw [← Nat.cast_one (R := ZMod k), ← Nat.cast_add,
    Nat.sub_add_cancel (Nat.one_le_of_lt M.positive)]
  exact (ZMod.natCast_eq_zero_iff M.period k).mpr dvd

theorem bracket_centre_current : (∑ i, -bracketPowers M i) = 0 := by
  rw [Fin.sum_univ_two, ← neg_add]
  apply neg_eq_zero.mpr
  apply Prod.ext
  · exact (add_comm _ _).trans (bracketPower_cast M M.leftDivides)
  · exact (add_comm _ _).trans (bracketPower_cast M M.rightDivides)

def markedFineSourceStarUniform (p : R.PortCurrent) (grade : p.2 = 1) :
    MarkedRectangularOperator R (fun _ : Fin 1 => false) (fun _ : Fin 2 => true) (fun _ => 0)
      (Fin.append (fun _ : Fin 1 => p) (fun _ : Fin 1 => -p)) where
  gadget := (bracketSourcePair M).gatherToSingleInput.gadget
  entry i := by simpa only [bracket_centre_current M] using (bracketSourcePair M).gatherToSingleInput.entry i
  exit i := by
    have same : (bracketPowers M i).2 = (Fin.append (fun _ : Fin 1 => p) (fun _ : Fin 1 => -p) i).2 := by
      fin_cases i
      · change (1 : ZMod R.rightOrder) = p.2
        exact grade.symm
      · change ((M.period - 1 : ℕ) : ZMod R.rightOrder) = -p.2
        rw [grade]
        exact eq_neg_of_add_eq_zero_left (bracketPower_cast M M.rightDivides)
    have old := (bracketSourcePair M).gatherToSingleInput.exit i
    change ((bracketSourcePair M).gatherToSingleInput.gadget.portCurrent (Fin.natAdd 1 i)).2 - _ = 0
    rw [← same]
    exact old

/-- A signed bundle and a single edge meet at one exposed neutral input.
The requested output charge agrees with the physical grade on the right shore. -/
def markedFineSourceStar (p : R.PortCurrent) (grade : p.2 = 1) :
    MarkedRectangularOperator R (fun _ : Fin 1 => false)
      (Fin.append (fun _ : Fin 1 => true) (fun _ : Fin 1 => true)) (fun _ => 0)
      (Fin.append (fun _ : Fin 1 => p) (fun _ : Fin 1 => -p)) :=
  (markedFineSourceStarUniform M p grade).castWordsAndCurrents rfl (bracket_pair_shore true).symm rfl rfl

/-- For a port current of grade `1`, the marked fine source star from `x` to `(u, v)` is `P.block x
    u * P.block x v ^ (period - 1)`. -/
theorem markedFineSourceStar_table (p : R.PortCurrent) (grade : p.2 = 1) (x : Fin l) (u v : Fin r) :
    (markedFineSourceStar M p grade).table
      (Fin.append (fun _ : Fin 1 => Sum.inr u) (fun _ : Fin 1 => Sum.inr v)) (fun _ => Sum.inl x) =
      P.block x u * P.block x v ^ (M.period - 1) := by
  rw [markedFineSourceStar, table_castWordsAndCurrents]
  change (bracketSourcePair M).gatherToSingleInput.table _ _ = _
  rw [gatherToSingleInput_table]
  exact bracketSourcePair_table M x u v

end SymPlGH.TwoSorted
