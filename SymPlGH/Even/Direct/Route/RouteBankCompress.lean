module

public import SymPlGH.Problem.CurrentCodeMapBank

/-!
# The compression of an actual gadget by placed charts is a bank member

Theorem 14.1 (every generator is realised at a fixed boundary by retaining
the range projections), Lemmas 14.21 and 14.35 (an old coupon is a multiple of the compression of an actual placed
gadget between the physical words of its type).

Let `A` and `B` be charts on two physical words whose range projections are bank members, read as maps from the
chart to the colourings (`A ∈ bank(A, 1)`) and back (`Bᴴ ∈ bank(1, B)`). Then the compression `Bᴴ M A` of every
bank member `M` between the colourings of the two words is a bank member at the charts (`compress_mem`): two
series joins through the identity chart of the colourings.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted

open Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {a b : ℕ} {I J : Type} [Fintype I] [Fintype J]
  {u : Fin a → Bool} {v : Fin b → Bool} {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}
  {A : Matrix (Fin a → Fin l ⊕ Fin r) I ℂ} {B : Matrix (Fin b → Fin l ⊕ Fin r) J ℂ}

/-- **The compression of a bank member between colourings is a bank member at placed charts** (Lemma 14.35). -/
theorem ResiduePalette.compress_mem
    (hA : A ∈ R.currentCodeMapBank u u p p A (1 : Matrix (Fin a → Fin l ⊕ Fin r) (Fin a → Fin l ⊕ Fin r) ℂ))
    (hB : Bᴴ ∈ R.currentCodeMapBank v v q q (1 : Matrix (Fin b → Fin l ⊕ Fin r) (Fin b → Fin l ⊕ Fin r) ℂ) B)
    {M : Matrix (Fin b → Fin l ⊕ Fin r) (Fin a → Fin l ⊕ Fin r) ℂ}
    (hM : M ∈ R.currentCodeMapBank u v p q 1 1) :
    Bᴴ * M * A ∈ R.currentCodeMapBank u v p q A B := by
  have h1 : M * A ∈ R.currentCodeMapBank u v p q A 1 :=
    R.currentCodeMapBank_series (by simp; congr; exact Subsingleton.elim _ _) hA hM
  rw [Matrix.mul_assoc]
  exact R.currentCodeMapBank_series (by simp; congr; exact Subsingleton.elim _ _) h1 hB

/-- **A gadget is a bank member between the colourings of its words**, with scalar `1`. -/
theorem ResiduePalette.table_mem (G : MarkedRectangularOperator R u v p q) :
    G.table.map P.field.complexEmbedding ∈ R.currentCodeMapBank u v p q 1 1 :=
  ⟨G, 1, one_ne_zero, by simp⟩

/-- **A chart whose range projection is a gadget up to a scalar is a bank member from the chart to the colourings**
and, adjoint, **from the colourings to the chart**. -/
theorem ResiduePalette.chart_mem_of_projection (G : MarkedRectangularOperator R u u p p) (s : P.field.K) (hs : s ≠ 0)
    (proj : G.table.map P.field.complexEmbedding = P.field.complexEmbedding s • (A * Aᴴ)) :
    A ∈ R.currentCodeMapBank u u p p A 1 ∧ Aᴴ ∈ R.currentCodeMapBank u u p p 1 A :=
  ⟨⟨G, s, hs, by rw [proj, Matrix.one_mul]⟩, ⟨G, s, hs, by rw [proj, Matrix.conjTranspose_one, Matrix.mul_one]⟩⟩

end SymPlGH.TwoSorted
