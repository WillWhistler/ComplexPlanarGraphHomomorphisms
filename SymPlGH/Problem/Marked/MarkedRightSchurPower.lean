module

public import SymPlGH.Problem.Placed.PlacedFieldReader
public import SymPlGH.Problem.Marked.MarkedBinaryPower
public import SymPlGH.Problem.Marked.MarkedRightParallelCurrent

/-!
# Positive parallel powers with their right currents

Each copy retains both literal endpoint words. Parallel joins
multiply the values and add the right currents. These powers
can be used at their resulting signed right cut.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH.TwoSorted.ResidueBoundaryGadget
open scoped Matrix Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {p q : Fin 1 → R.PortCurrent}

abbrev rightLineWord := operatorContour rightControl rightControl

private theorem rightLineWord_right (i : Fin 2) : rightLineWord i = true := by
  fin_cases i <;> rfl

def MarkedRightSchurPower.schurGadget (G : ResidueBoundaryGadget R rightLineWord) :
    ℕ → ResidueBoundaryGadget R rightLineWord
  | 0 => G
  | n+1 => (MarkedRightSchurPower.schurGadget G n).joinParallel G
open MarkedRightSchurPower

theorem schurGadget_current (G : ResidueBoundaryGadget R rightLineWord)
    (n : ℕ) (i : Fin 2) :
    ((schurGadget G n).portCurrent i).2 = (n+1) • (G.portCurrent i).2 := by
  induction n with
  | zero => simp only [schurGadget,Nat.zero_add,one_nsmul]
  | succ n ih =>
    rw [schurGadget,joinParallel_rightCurrent _ _ i (rightLineWord_right i),ih,succ_nsmul _ (n+1)]

private theorem schurGadget_tensor (G : ResidueBoundaryGadget R rightLineWord)
    (n : ℕ) (pins : Fin 2 → Fin l ⊕ Fin r) :
    (schurGadget G n).tensor pins = G.tensor pins ^ (n+1) := by
  induction n with
  | zero => simp only [schurGadget,Nat.zero_add,pow_one]
  | succ n ih => rw [schurGadget,joinParallel_tensor,ih,pow_succ _ (n+1)]

/-- The positive parallel power scales both signed right currents
by the number of retained copies. -/
def rightLineSchurPower (G : MarkedRectangularOperator R rightControl rightControl p p)
    (n : ℕ) : MarkedRectangularOperator R rightControl rightControl ((n+1) • p) ((n+1) • p) where
  gadget := schurGadget G.gadget n
  entry i := by
    have base := G.entry i
    change (G.gadget.portCurrent (Fin.castAdd 1 i.rev)).2 + (p i).2 = 0 at base
    change ((schurGadget G.gadget n).portCurrent (Fin.castAdd 1 i.rev)).2 +
      ((n+1) • (p i).2) = 0
    rw [schurGadget_current,← nsmul_add,base,nsmul_zero]
  exit i := by
    have base := G.exit i
    change (G.gadget.portCurrent (Fin.natAdd 1 i)).2 - (p i).2 = 0 at base
    change ((schurGadget G.gadget n).portCurrent (Fin.natAdd 1 i)).2 -
      ((n+1) • (p i).2) = 0
    rw [schurGadget_current,← nsmul_sub,base,nsmul_zero]

/-- The `n`-th right line Schur power has the table of `G` raised to `n + 1` entrywise. -/
theorem rightLineSchurPower_table (G : MarkedRectangularOperator R rightControl rightControl p p)
    (n : ℕ) (y z : Fin 1 → Fin l ⊕ Fin r) :
    (rightLineSchurPower G n).table y z = G.table y z ^ (n+1) :=
  schurGadget_tensor G.gadget n (operatorContour z y)

/-- Only the right component of a current is read at this cut. -/
def retagRightLine (G : MarkedRectangularOperator R rightControl rightControl p p)
    (same : ∀ i, (p i).2 = (q i).2) :
    MarkedRectangularOperator R rightControl rightControl q q where
  gadget := G.gadget
  entry i := by
    change (G.gadget.portCurrent (Fin.castAdd 1 i.rev)).2 + (q i).2 = 0
    rw [← same i]
    exact G.entry i
  exit i := by
    change (G.gadget.portCurrent (Fin.natAdd 1 i)).2 - (q i).2 = 0
    rw [← same i]
    exact G.exit i

/-- Retagging the right line, when the second components of the tags agree, leaves the table
    unchanged. -/
theorem retagRightLine_table (G : MarkedRectangularOperator R rightControl rightControl p p)
    (same : ∀ i, (p i).2 = (q i).2) : (retagRightLine G same).table = G.table := rfl

end SymPlGH.TwoSorted.FieldReaderCycle
