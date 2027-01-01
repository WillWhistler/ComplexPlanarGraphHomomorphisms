module

public import SymPlGH.Problem.Marked.MarkedParallelSupportedCut
public import SymPlGH.Problem.Marked.MarkedProbeChoiRead
public import SymPlGH.Problem.Marked.MarkedRectangularAdjoint

/-!
# Action on physical charts at marked cuts

The series law only uses the action on the specified columns of each
table. Parallel placement retains the original order of the two cuts.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open scoped Matrix Classical Kronecker

variable {l r a b c d : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {u : Fin a → Bool} {v : Fin b → Bool} {x : Fin c → Bool} {y : Fin d → Bool}
  {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}
  {s : Fin c → R.PortCurrent} {t : Fin d → R.PortCurrent}
  {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

local notation "Colour" => Fin l ⊕ Fin r

omit [Fintype I] [Fintype L] in
/-- Gluing on the given cut composes two chart actions, with the exact
product of their multipliers in the coefficient field. -/
theorem table_map_series_onChart
    (G : MarkedRectangularOperator R u v p q) (H : MarkedRectangularOperator R v x q s)
    (embed : P.field.K →+* ℂ)
    (A : Matrix (Fin a → Colour) I ℂ) (B : Matrix (Fin b → Colour) J ℂ)
    (C : Matrix (Fin c → Colour) K ℂ) (M : Matrix J I ℂ) (N : Matrix K J ℂ)
    (g h : P.field.K)
    (readG : G.table.map embed * A = embed g • (B * M))
    (readH : H.table.map embed * B = embed h • (C * N)) :
    (G.series H).table.map embed * A = embed (h * g) • (C * (N * M)) := by
  rw [G.table_map_series H, Matrix.mul_assoc, readG, Matrix.mul_smul,
    ← Matrix.mul_assoc, readH, Matrix.smul_mul, smul_smul, map_mul, mul_comm (embed h),
    Matrix.mul_assoc]

/-- The full parallel table uses the two consecutive assignment intervals. -/
theorem table_map_parallel
    (G : MarkedRectangularOperator R u v p q) (H : MarkedRectangularOperator R x y s t)
    (embed : P.field.K →+* ℂ) :
    (G.parallel H).table.map embed =
      (G.table.map embed ⊗ₖ H.table.map embed).submatrix
        (Fin.appendEquiv b d).symm (Fin.appendEquiv a c).symm := by
  ext j i
  obtain ⟨⟨j₀,j₁⟩,rfl⟩ := (Fin.appendEquiv b d).surjective j
  obtain ⟨⟨i₀,i₁⟩,rfl⟩ := (Fin.appendEquiv a c).surjective i
  change embed ((G.parallel H).table
    (Fin.append j₀ j₁) (Fin.append i₀ i₁)) =
    (G.table.map embed ⊗ₖ H.table.map embed)
      ((Fin.appendEquiv b d).symm (Fin.appendEquiv b d (j₀,j₁)))
      ((Fin.appendEquiv a c).symm (Fin.appendEquiv a c (i₀,i₁)))
  rw [table_parallel, Equiv.symm_apply_apply, Equiv.symm_apply_apply, Matrix.kronecker_apply,
    map_mul]
  rfl

omit [Fintype I] [Fintype K] in
/-- Actions in parallel combine by the ordered Kronecker product
on the original physical assignment intervals. -/
theorem table_map_parallel_onChart
    (G : MarkedRectangularOperator R u v p q) (H : MarkedRectangularOperator R x y s t)
    (embed : P.field.K →+* ℂ)
    (A : Matrix (Fin a → Colour) I ℂ) (B : Matrix (Fin b → Colour) J ℂ)
    (C : Matrix (Fin c → Colour) K ℂ) (D : Matrix (Fin d → Colour) L ℂ)
    (M : Matrix J I ℂ) (N : Matrix L K ℂ) (g h : P.field.K)
    (readG : G.table.map embed * A = embed g • (B * M))
    (readH : H.table.map embed * C = embed h • (D * N)) :
    (G.parallel H).table.map embed * orderedProductChart A C =
      embed (g * h) • (orderedProductChart B D * (M ⊗ₖ N)) := by
  rw [table_map_parallel]
  unfold orderedProductChart
  change (G.table.map embed ⊗ₖ H.table.map embed).submatrix
      (Fin.appendEquiv b d).symm (Fin.appendEquiv a c).symm *
    (A ⊗ₖ C).submatrix (Fin.appendEquiv a c).symm (Equiv.refl (I × K)) =
    embed (g * h) •
      ((B ⊗ₖ D).submatrix (Fin.appendEquiv b d).symm (Equiv.refl (J × L)) *
        (M ⊗ₖ N).submatrix (Equiv.refl (J × L)) (Equiv.refl (I × K)))
  rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, readG, readH,
    Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, ← map_mul,
    Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul]
  rfl

end SymPlGH.TwoSorted.MarkedRectangularOperator
