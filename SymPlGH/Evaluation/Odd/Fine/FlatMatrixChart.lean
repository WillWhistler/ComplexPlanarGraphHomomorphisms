module

public import SymPlGH.Algebra.SuperStar.MatrixChartTrivial
public import SymPlGH.Algebra.SuperStar.Chart
public import SymPlGH.Algebra.SuperStar.FrobeniusReading
public import SymPlGH.Evaluation.Symmetric.FrobeniusStandard
public import SymPlGH.Evaluation.Odd.Fine.FrobeniusCompress

/-!
# A simple special dagger Frobenius matrix algebra with unit of squared norm its dimension is `End(ℂ^s)`

Lemma 15.16 (`C := S Sᵛ`, with the product contracting the adjacent `Sᵛ S` by `m^(-1/2) ev`, is a special dagger
Frobenius algebra; in matrix units its product is matrix multiplication divided by `m^(1/2)`, with the unit
`m^(1/2)` times the identity), Lemma 15.17 and its proof (the squared norm of the unit is the dimension, so the
form is `n Tr` on every ungraded simple block, in `ω` too; the standardness lemma).

Let `(M, u)` be a special dagger Frobenius product on `ℂ^ι` with `‖u‖² = |ι|` whose centre is `ℂ u`
(an element `z` with `M (z ⊗ y) = M (y ⊗ z)` for all `y` is a multiple of `u`). Then there are `s`, a
unitary `c : ℂ^(s × s) → ℂ^ι` and `κ > 0` with `M (c ⊗ c) = κ c m_s` and `c 1 = κ u`, where `m_s` is the
matrix multiplication of `End(ℂ^s)` in the coordinates `X_{ab}` (`matMulTensor`) and `1` its identity
(`matOneCol`): the product is `κ` times matrix multiplication (`exists_flatMatrixChart`).

Proof: reindex `ι` by `Fin n` through a unitary (`compress_specialDaggerFrobenius`); the counit is a trace
by the standardness lemma (`frob_trace_of_unitNorm`), so the algebra is a finite `*`-algebra with the
trivial parity (`flatAlgebra`, an instance of `ofFrobenius`), simple since its centre is `ℂ u`
(`gradedSimple_iff_supercentreScalar`); rescaled to the standard trace it has a matrix chart
(`exists_matrixChart_of_trivialParity`), and `κ` is the scale of the standard trace.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition SymPlGH.Algebra.SuperStar SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra
open scoped Kronecker

/-- **The matrix multiplication of `End(ℂ^s)`** in the coordinates `X_{ab}`: the entry at
`((a, b), ((a', g), (g', b')))` is `[a = a' ∧ g = g' ∧ b = b']`. -/
def matMulTensor (s : ℕ) : Matrix (Fin s × Fin s) ((Fin s × Fin s) × (Fin s × Fin s)) ℂ :=
  Matrix.of fun p q => if p.1 = q.1.1 ∧ q.1.2 = q.2.1 ∧ p.2 = q.2.2 then 1 else 0

/-- The coordinates of a matrix unit are an indicator vector. -/
theorem matCoords_single {s : ℕ} (a b : Fin s) :
    matCoords (single a b (1 : ℂ)) = Pi.single (a, b) 1 := by
  funext ⟨i, j⟩
  rcases eq_or_ne i a with rfl | hi
  · rcases eq_or_ne j b with rfl | hj
    · simp [matCoords]
    · simp [matCoords, single, hj, Ne.symm hj]
  · simp [matCoords, single, hi, Ne.symm hi]

/-! ### Reindexing by a unitary -/

section Reindex

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The unitary of a bijection `ι ≃ Fin n`. -/
def equivUnitary {n : ℕ} (e : ι ≃ Fin n) : Matrix ι (Fin n) ℂ :=
  Matrix.of fun i j => if e i = j then 1 else 0

/-- The permutation unitary of an equivalence is an isometry. -/
theorem equivUnitary_iso {n : ℕ} (e : ι ≃ Fin n) : (equivUnitary e)ᴴ * equivUnitary e = 1 := by
  ext j j'
  simp only [equivUnitary, Matrix.mul_apply, conjTranspose_apply, of_apply, apply_ite star, star_one,
    star_zero, ite_mul, one_mul]
  rw [Finset.sum_eq_single (e.symm j)]
  · simp only [Equiv.apply_symm_apply, ite_true]
    by_cases h : j = j' <;> simp [h, Matrix.one_apply]
  · intro i _ hi
    have : e i ≠ j := fun h => hi (by rw [← h, Equiv.symm_apply_apply])
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The permutation unitary of an equivalence is a coisometry. -/
theorem equivUnitary_coiso {n : ℕ} (e : ι ≃ Fin n) : equivUnitary e * (equivUnitary e)ᴴ = 1 := by
  ext i i'
  simp only [equivUnitary, Matrix.mul_apply, conjTranspose_apply, of_apply, apply_ite star, star_one,
    star_zero, mul_ite, mul_one]
  rw [Finset.sum_eq_single (e i)]
  · by_cases h : i = i'
    · subst h; simp
    · have : e i' ≠ e i := fun h' => h (e.injective h').symm
      simp [h, this, Matrix.one_apply]
  · intro j _ hj
    simp [Ne.symm hj]
  · intro h; exact absurd (Finset.mem_univ _) h

end Reindex

/-! ### The flat chart in the coordinates `Fin n` -/

section Fin

variable {n : ℕ} (M : Matrix (Fin n) (Fin n × Fin n) ℂ) (u : Fin n → ℂ)
  (laws : SpecialDaggerFrobeniusMatrix M (colOf u) 1)
  (htr : ∀ x y, star u ⬝ᵥ (M *ᵥ vecTensor x y) = star u ⬝ᵥ (M *ᵥ vecTensor y x))

variable {M u}

end Fin

/-! ### The flat chart -/

section Flat

variable {ι : Type} [Fintype ι] [DecidableEq ι]

end Flat

end SymPlGH.Evaluation.Odd.Fine
