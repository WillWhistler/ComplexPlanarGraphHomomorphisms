module

public import SymPlGH.Problem.Marked.MarkedCutAction

/-!
# Exact column actions of parallel marked rectangles

The physical indexes are the original assignment intervals of
the two rectangles. Their shared field factors multiply.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open scoped Matrix Kronecker BigOperators

variable {l r a b c d : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {u : Fin a → Bool} {v : Fin b → Bool} {w : Fin c → Bool} {z : Fin d → Bool}
  {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}
  {s : Fin c → R.PortCurrent} {t : Fin d → R.PortCurrent}

local notation "Colour" => Fin l ⊕ Fin r

/-- The tensor of two columns on the original consecutive
physical assignment intervals. -/
def orderedColumn {A : Type*} {a b : ℕ}
    (f : (Fin a → A) → ℂ) (g : (Fin b → A) → ℂ) :
    (Fin (a+b) → A) → ℂ :=
  fun pin => f ((Fin.appendEquiv a b).symm pin).1 * g ((Fin.appendEquiv a b).symm pin).2

/-- The ordered column of scaled factors is the scaled column. -/
theorem orderedColumn_smul {A : Type*} {a b : ℕ}
    (f : (Fin a → A) → ℂ) (g : (Fin b → A) → ℂ) (c e : ℂ) :
    orderedColumn (c • f) (e • g) = (c*e) • orderedColumn f g := by
  funext pin
  change (c * _) * (e * _) = (c*e) * _
  unfold orderedColumn
  ring

/-- The column of the ordered product chart at `(i, j)` is the ordered column of the `i`-th column
    of `U` and the `j`-th column of `V`. -/
theorem orderedProductChart_col {X Y : Type*} {m n : ℕ}
    (U : Matrix (Fin m → Colour) X ℂ) (V : Matrix (Fin n → Colour) Y ℂ) (i : X) (j : Y) :
    (orderedProductChart U V).col (i,j) = orderedColumn (U.col i) (V.col j) := rfl

/-- The full physical parallel table acts on the original two
ordered columns by the two constituent matrices. -/
theorem table_map_parallel_mulVec
    (G : MarkedRectangularOperator R u v p q) (H : MarkedRectangularOperator R w z s t)
    (embed : P.field.K →+* ℂ)
    (x : (Fin a → Colour) → ℂ) (y : (Fin c → Colour) → ℂ) :
    (G.parallel H).table.map embed *ᵥ orderedColumn x y =
      orderedColumn (G.table.map embed *ᵥ x) (H.table.map embed *ᵥ y) := by
  funext pin
  obtain ⟨⟨j,k⟩,rfl⟩ := (Fin.appendEquiv b d).surjective pin
  rw [table_map_parallel]
  let e := Fin.appendEquiv (α := Colour) a c
  let M := G.table.map embed
  let N := H.table.map embed
  rw [Matrix.mulVec_apply,dotProduct,← e.sum_comp]
  simp only [Matrix.row,e,Matrix.submatrix_apply,orderedColumn,Equiv.symm_apply_apply]
  change (∑ i : (Fin a → Colour) × (Fin c → Colour),
      (M j i.1 * N k i.2) * (x i.1 * y i.2)) = (M *ᵥ x) j * (N *ᵥ y) k
  rw [Matrix.mulVec_apply,Matrix.mulVec_apply,dotProduct,dotProduct,Fintype.sum_prod_type,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun h _ => by
    dsimp only [Matrix.row]
    ring

end SymPlGH.TwoSorted.MarkedRectangularOperator
