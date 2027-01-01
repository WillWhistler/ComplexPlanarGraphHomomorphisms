module

public import SymPlGH.Decision.Even.Reading
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Decompositions of concatenated intervals

Section 42 (the old letters of a piece are decomposed independently and their names concatenated with the
children's interval names in contour order; each concatenation is compressed by
successive `d^*`, with every intermediate name and multiplicity; a word may be decomposed
by any binary bracketing).

Two decompositions `Δ_a` of `Y_a` and `Δ_b` of `Y_b`, and a decomposition `d_{ij}` of every product
of names, give a decomposition of the concatenation `Y_a × Y_b` (`Decomposition.prod`): its
summands are the triples `(b, c, e)` with `e` a summand of `d_{name b, name c}`, its columns
`(col_b ⊗ col_c) · dcol_e` and its rows `drow_e · (row_b ⊗ row_c)`. The component of a state at a
summand of the product is the compression by `drow_e` of the components at `b` and `c`
(`prod_component`).
-/

@[expose] public section

namespace SymPlGH.Decision.Even

open Matrix
open scoped Kronecker

variable {K : Type*} [CommRing K] {ι : Type*} {Hc : ι → Type*} [∀ i, Fintype (Hc i)]
  [∀ i, DecidableEq (Hc i)]

/-- **The decomposition of a concatenation** by the two decompositions and the decompositions of
the products of names. -/
def Decomposition.prod {Ya Yb : Type*} [Fintype Ya] [DecidableEq Ya] [Fintype Yb] [DecidableEq Yb]
    (Δa : Decomposition (K := K) Hc Ya) (Δb : Decomposition (K := K) Hc Yb)
    (dec : ∀ i j, Decomposition (K := K) Hc (Hc i × Hc j)) :
    Decomposition (K := K) Hc (Ya × Yb) where
  β := Σ p : Δa.β × Δb.β, (dec (Δa.name p.1) (Δb.name p.2)).β
  name q := (dec _ _).name q.2
  col q := (Δa.col q.1.1 ⊗ₖ Δb.col q.1.2) * (dec _ _).col q.2
  row q := (dec _ _).row q.2 * (Δa.row q.1.1 ⊗ₖ Δb.row q.1.2)
  resolve := by
    rw [Fintype.sum_sigma]
    have step : ∀ p : Δa.β × Δb.β, ∑ e, (Δa.col p.1 ⊗ₖ Δb.col p.2) *
        (dec (Δa.name p.1) (Δb.name p.2)).col e *
        ((dec (Δa.name p.1) (Δb.name p.2)).row e * (Δa.row p.1 ⊗ₖ Δb.row p.2)) =
        (Δa.col p.1 * Δa.row p.1) ⊗ₖ (Δb.col p.2 * Δb.row p.2) := by
      intro p
      calc ∑ e, (Δa.col p.1 ⊗ₖ Δb.col p.2) * (dec (Δa.name p.1) (Δb.name p.2)).col e *
            ((dec (Δa.name p.1) (Δb.name p.2)).row e * (Δa.row p.1 ⊗ₖ Δb.row p.2))
          = (Δa.col p.1 ⊗ₖ Δb.col p.2) * (∑ e, (dec (Δa.name p.1) (Δb.name p.2)).col e *
              (dec (Δa.name p.1) (Δb.name p.2)).row e) * (Δa.row p.1 ⊗ₖ Δb.row p.2) := by
            rw [Matrix.mul_sum, Matrix.sum_mul]
            exact Finset.sum_congr rfl fun e _ => by simp only [Matrix.mul_assoc]
        _ = _ := by rw [(dec _ _).resolve, Matrix.mul_one, mul_kronecker_mul]
    rw [Fintype.sum_congr _ _ step, Fintype.sum_prod_type]
    have kron_sum : ∀ (b : Δa.β), ∑ c, (Δa.col b * Δa.row b) ⊗ₖ (Δb.col c * Δb.row c) =
        (Δa.col b * Δa.row b) ⊗ₖ (∑ c, Δb.col c * Δb.row c) := by
      intro b; ext ⟨x, y⟩ ⟨x', y'⟩
      simp [Matrix.sum_apply, Finset.mul_sum]
    simp only [kron_sum, Δb.resolve]
    have kron_sum' : ∑ b, (Δa.col b * Δa.row b) ⊗ₖ (1 : Matrix Yb Yb K) =
        (∑ b, Δa.col b * Δa.row b) ⊗ₖ (1 : Matrix Yb Yb K) := by
      ext ⟨x, y⟩ ⟨x', y'⟩
      simp [Matrix.sum_apply, Finset.sum_mul]
    rw [kron_sum', Δa.resolve, one_kronecker_one]

/-- **The component at a summand of the product** (Section 42: each concatenation is compressed by
successive `d^*`): the compression by the row of `d` of the components at the two summands. -/
theorem prod_component {M Ya Yb : Type*} [Fintype Ya] [DecidableEq Ya] [Fintype Yb]
    [DecidableEq Yb] (Δa : Decomposition (K := K) Hc Ya) (Δb : Decomposition (K := K) Hc Yb)
    (dec : ∀ i j, Decomposition (K := K) Hc (Hc i × Hc j)) (S : Matrix M (Ya × Yb) K)
    (q : (Δa.prod Δb dec).β) :
    S * ((Δa.prod Δb dec).row q)ᵀ =
      (S * (Δa.row q.1.1 ⊗ₖ Δb.row q.1.2)ᵀ) * ((dec (Δa.name q.1.1) (Δb.name q.1.2)).row q.2)ᵀ := by
  show S * ((dec _ _).row q.2 * (Δa.row q.1.1 ⊗ₖ Δb.row q.1.2))ᵀ = _
  rw [transpose_mul, Matrix.mul_assoc]

end SymPlGH.Decision.Even
