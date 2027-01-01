module

public import SymPlGH.Problem.Marked.MarkedCutAction

/-!
# Exact recovery and genuine mates on marked charts

A placed projection restricts the input to the selected chart.
The original field records the multiplier of the recovered whole
table. The reflected placement reads the genuine adjoint when
the palette provides conjugate labels.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open scoped Classical Matrix

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {u : Fin a → Bool} {v : Fin b → Bool}
  {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}
  {X Y : Type} [Fintype X] [Fintype Y]

local notation "Colour" => Fin l ⊕ Fin r

/-- Place the actual input projection before an operator with a
chart action. This recovers its table on all assignments. -/
theorem table_map_inputProjection
    (Q : MarkedRectangularOperator R u u p p) (G : MarkedRectangularOperator R u v p q)
    (embed : P.field.K →+* ℂ)
    (A : Matrix (Fin a → Colour) X ℂ) (B : Matrix (Fin b → Colour) Y ℂ)
    (M : Matrix Y X ℂ) (h g : P.field.K)
    (readQ : Q.table.map embed = embed h • (A * Aᴴ))
    (readG : G.table.map embed * A = embed g • (B * M)) :
    (Q.series G).table.map embed = embed (h * g) • (B * M * Aᴴ) := by
  rw [Q.table_map_series G, readQ, Matrix.mul_smul, ← Matrix.mul_assoc, readG,
    Matrix.smul_mul, smul_smul, ← map_mul]

end SymPlGH.TwoSorted.MarkedRectangularOperator

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open scoped Classical Matrix

variable {l r a b c d : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {u : Fin a → Bool} {v : Fin b → Bool} {x : Fin c → Bool} {y : Fin d → Bool}
  {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}
  {s : Fin c → R.PortCurrent} {t : Fin d → R.PortCurrent}
  {U V X Y : Type} [Fintype U] [Fintype V] [Fintype Y]

local notation "Colour" => Fin l ⊕ Fin r

end SymPlGH.TwoSorted.MarkedRectangularOperator
