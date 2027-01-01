module

public import SymPlGH.Paper.Section15PiecesChartGramCore
public import SymPlGH.Paper.Section15StepsLiftsOfMaps

/-!
# Naturality of the closed chart Gram on the numbering wire
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Kronecker Matrix

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option autoImplicit false

variable {U U' H Y : Type} [Fintype U] [DecidableEq U] [Fintype Y]

/-- Taking adjoints commutes with closing the doubled wire. -/
theorem chartClosedGram_adj (B : Matrix Y (H × Y) ℂ) (F : Matrix (U × Y) (U × Y) ℂ) :
    chartClosedGram B Fᴴ = (chartClosedGram B F)ᴴ := by
  have ht (A : Matrix ((U × H) × Y) ((U × H) × Y) ℂ) : ptrR Aᴴ = (ptrR A)ᴴ := by
    ext i j
    simp only [ptrR, Matrix.of_apply, Matrix.conjTranspose_apply, star_sum]
  change ptrR _ = (ptrR ((chartActBeside U B)ᴴ * F * chartActBeside U B))ᴴ
  rw [← ht, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    ← Matrix.mul_assoc]

variable [Fintype U'] [DecidableEq U'] [Fintype H] [DecidableEq H] [DecidableEq Y]

/-- A rectangular map on the numbering wire passes the action beside it. -/
theorem chartActBeside_intertwine (B : Matrix Y (H × Y) ℂ) (f : Matrix U' U ℂ) :
    (f ⊗ₖ (1 : Matrix Y Y ℂ)) * chartActBeside U B =
      chartActBeside U' B * ((f ⊗ₖ (1 : Matrix H H ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  ext ⟨i,v⟩ ⟨⟨j,h⟩,w⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, chartActBeside_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, mul_ite, ite_mul, mul_zero, mul_one, zero_mul, Finset.sum_ite_eq',
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [mul_comm]

/-- Closing the doubled wire preserves an intertwiner on the numbering
wire, including one between numberings of different sizes. -/
theorem chartClosedGram_intertwine (B : Matrix Y (H × Y) ℂ) (f : Matrix U' U ℂ)
    (F : Matrix (U × Y) (U × Y) ℂ) (F' : Matrix (U' × Y) (U' × Y) ℂ)
    (h : (f ⊗ₖ (1 : Matrix Y Y ℂ)) * F = F' * (f ⊗ₖ (1 : Matrix Y Y ℂ))) :
    (f ⊗ₖ (1 : Matrix H H ℂ)) * chartClosedGram B F =
      chartClosedGram B F' * (f ⊗ₖ (1 : Matrix H H ℂ)) := by
  have hf := chartActBeside_intertwine B f
  have hg := congrArg Matrix.conjTranspose (chartActBeside_intertwine B fᴴ)
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    Matrix.conjTranspose_conjTranspose] at hg
  change _ * ptrR ((chartActBeside U B)ᴴ * F * chartActBeside U B) =
    ptrR ((chartActBeside U' B)ᴴ * F' * chartActBeside U' B) * _
  rw [← ptrR_kron_one_mul, ← ptrR_mul_kron_one]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hg, Matrix.mul_assoc _ _ F, h, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ _ (chartActBeside U B), hf, ← Matrix.mul_assoc]

end SymPlGH.Paper.Section15Steps
