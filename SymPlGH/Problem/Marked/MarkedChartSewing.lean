module

public import SymPlGH.Problem.Marked.MarkedChartSupport
public import SymPlGH.Problem.NeutralCodeMapBankAssociator

/-!
# Sew and reassociate complete marked tables

Sewing cancels the common chart by isometry. Reassociating
output intervals changes the chart columns in the same order
as the displayed table, with the field coefficient preserved.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open scoped Matrix Classical

variable {l r a b c d : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {u : Fin a → Bool} {v : Fin b → Bool} {w : Fin c → Bool} {t : Fin d → Bool}
  {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}
  {s : Fin c → R.PortCurrent} {z : Fin d → R.PortCurrent}
  {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

local notation "Colour" => Fin l ⊕ Fin r

/-- The full placed series reads ordinary matrix composition
on its common supported chart. -/
theorem table_map_series_supported [DecidableEq J]
    (G : MarkedRectangularOperator R u v p q) (H : MarkedRectangularOperator R v w q s)
    (embed : P.field.K →+* ℂ) (A : Matrix (Fin a → Colour) I ℂ)
    (B : Matrix (Fin b → Colour) J ℂ) (C : Matrix (Fin c → Colour) K ℂ)
    (F : Matrix J I ℂ) (T : Matrix K J ℂ) (x y : P.field.K)
    (iso : Bᴴ * B = 1)
    (first : G.table.map embed = embed x • (B * F * Aᴴ))
    (second : H.table.map embed = embed y • (C * T * Bᴴ)) :
    (G.series H).table.map embed = embed (y*x) • (C * (T * F) * Aᴴ) := by
  rw [table_map_series, first, second, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← map_mul]
  congr 1
  calc
    _ = C * (T * ((Bᴴ * B) * (F * Aᴴ))) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [iso, Matrix.one_mul]; simp only [Matrix.mul_assoc]

end SymPlGH.TwoSorted.MarkedRectangularOperator
