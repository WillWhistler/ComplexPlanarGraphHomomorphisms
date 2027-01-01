module

public import SymPlGH.Problem.Cyclic.CyclicInverseSquareOwnPassage
public import SymPlGH.Problem.SingletonSquareColours

/-!
# Matched blocks of the inverse square passage

The own passage factors into rank-one blocks on the literal right
colour frame. The diagonal block for a colour keeps precisely its
corresponding carrier label, while the other blocks in its row and
column annihilate that label.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FramedCyclicPresentation

open SymPlGH.Envelope SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical Matrix BigOperators

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R} {entry : ℕ} (C : FramedCyclicPresentation D entry)

local notation "Local" => localPalette D entry
local notation "K" => D.presentation.field.K
local notation "H" => D.presentation.block

include C in
private theorem column_orthogonality (positive : 0 < q) (conj : K →+* K)
    (compatible : ∀ z, D.presentation.field.complexEmbedding (conj z) =
      star (D.presentation.field.complexEmbedding z)) (y z : Fin q) :
    (∑ a : Fin q, conj (H a y) * H a z) = if y = z then (q : K) else 0 := by
  let A : Matrix (Fin q) (Fin q) ℂ := fun a b => D.presentation.field.complexEmbedding (H a b)
  apply D.presentation.field.complexEmbedding.injective
  have rhs : D.presentation.field.complexEmbedding (if y = z then (q : K) else 0) =
      if y = z then (q : ℂ) else 0 := by split_ifs <;> simp
  rw [rhs]
  simp only [map_sum,map_mul,compatible]
  change (Aᴴ * A) y z = if y = z then (q : ℂ) else 0
  have gram : Aᴴ * A = (Fintype.card (Fin q) : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ) :=
    (C.local_isHadamard positive).conjTranspose_mul
  rw [gram]
  simp only [Fintype.card_fin, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]

include C in
private theorem entryUnit (conj : K →+* K)
    (compatible : ∀ z, D.presentation.field.complexEmbedding (conj z) =
      star (D.presentation.field.complexEmbedding z)) (a b : Fin q) :
    conj (H a b) * H a b = 1 := by
  apply D.presentation.field.complexEmbedding.injective
  simp only [map_mul,compatible,map_one]
  exact (Unitary.mem_iff.mp ((C.local_isHadamard (Fin.pos a)).apply_mem a b)).1

end SymPlGH.TwoSorted.FramedCyclicPresentation
