module

public import SymPlGH.Problem.Marked.MarkedCutAction
public import SymPlGH.Problem.NeutralCodeMapBankParallel
public import SymPlGH.Problem.Native.NativePhysicalHostChart

/-!
# Full marked tables on the chosen charts

The supported table reads the whole physical assignment interval.
The same expression gives its action on the occupied chart and
is preserved by disjoint placement.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open scoped Matrix Kronecker Classical

variable {l r a b c d : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {u : Fin a → Bool} {v : Fin b → Bool} {w : Fin c → Bool} {z : Fin d → Bool}
  {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}
  {s : Fin c → R.PortCurrent} {t : Fin d → R.PortCurrent}

local notation "Colour" => Fin l ⊕ Fin r

/-- A full supported table acts by its normalized matrix on the occupied input chart. -/
theorem table_map_onChart_of_supported {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    (G : MarkedRectangularOperator R u v p q) (embed : P.field.K →+* ℂ)
    (A : Matrix (Fin a → Colour) I ℂ) (B : Matrix (Fin b → Colour) J ℂ)
    (M : Matrix J I ℂ) (h : P.field.K) (iso : Aᴴ * A = 1)
    (entry : G.table.map embed = embed h • (B * M * Aᴴ)) :
    G.table.map embed * A = embed h • (B * M) := by
  rw [entry, Matrix.smul_mul, Matrix.mul_assoc (B * M), iso, Matrix.mul_one]

/-- Actual disjoint placement preserves the whole supported table. -/
theorem table_map_parallel_supported
    {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    (G : MarkedRectangularOperator R u v p q) (H : MarkedRectangularOperator R w z s t)
    (embed : P.field.K →+* ℂ)
    (A : Matrix (Fin a → Colour) I ℂ) (B : Matrix (Fin b → Colour) J ℂ)
    (C : Matrix (Fin c → Colour) K ℂ) (D : Matrix (Fin d → Colour) L ℂ)
    (M : Matrix J I ℂ) (N : Matrix L K ℂ) (g h : P.field.K)
    (readG : G.table.map embed = embed g • (B * M * Aᴴ))
    (readH : H.table.map embed = embed h • (D * N * Cᴴ)) :
    (G.parallel H).table.map embed = embed (g * h) •
      (orderedProductChart B D * (M ⊗ₖ N) * (orderedProductChart A C)ᴴ) := by
  rw [table_map_parallel, readG, readH, orderedProductChart_kronecker,
    Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, ← map_mul]
  rfl

/-- The disjoint product of two placed projections projects onto
the ordered product chart with the product of their field scales. -/
theorem table_map_parallel_projection
    {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (G : MarkedRectangularOperator R u u p p) (H : MarkedRectangularOperator R w w s s)
    (embed : P.field.K →+* ℂ)
    (A : Matrix (Fin a → Colour) I ℂ) (B : Matrix (Fin c → Colour) J ℂ)
    (g h : P.field.K)
    (readG : G.table.map embed = embed g • (A * Aᴴ))
    (readH : H.table.map embed = embed h • (B * Bᴴ)) :
    (G.parallel H).table.map embed = embed (g * h) •
      (orderedProductChart A B * (orderedProductChart A B)ᴴ) := by
  simpa only [Matrix.mul_one, Matrix.one_kronecker_one] using
    table_map_parallel_supported G H embed A A B B (1 : Matrix I I ℂ) (1 : Matrix J J ℂ) g h
      (by simpa only [Matrix.mul_one] using readG) (by simpa only [Matrix.mul_one] using readH)

/-- Lifting from a complete physical numbering composes the
numbering inclusion with each occupied chart. -/
theorem table_map_numberedCode
    {I J X Y : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y]
    (G : MarkedRectangularOperator R u v p q)
    (input : I ↪ (Fin a → Colour)) (output : J ↪ (Fin b → Colour))
    (completeIn : ∀ x, (∀ j, shoreSide (x j) = u j) → x ∈ Set.range input)
    (completeOut : ∀ y, (∀ j, shoreSide (y j) = v j) → y ∈ Set.range output)
    (embed : P.field.K →+* ℂ) (A : Matrix I X ℂ) (B : Matrix J Y ℂ)
    (M : Matrix Y X ℂ) (f : P.field.K)
    (read : (G.table.submatrix output input).map embed = embed f • (B * M * Aᴴ)) :
    G.table.map embed = embed f • ((physicalPinChart output * B) * M * (physicalPinChart input * A)ᴴ) := by
  rw [G.table_map_numberedSupport input output completeIn completeOut embed _ f read]
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

end SymPlGH.TwoSorted.MarkedRectangularOperator
