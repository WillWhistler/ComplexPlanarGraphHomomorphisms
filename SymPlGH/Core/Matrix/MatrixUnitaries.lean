module

public import SymPlGH.Core.MixedMatrixWord
public import Mathlib.Data.Matrix.Block

/-!
# Unitary permutation matrices and unitary block diagonal matrices

A permutation matrix is unitary (`ofEquiv_adj_mul`, `mul_ofEquiv_adj`), and a block diagonal matrix of unitary blocks
is unitary (`blockDiagonal'_unitary`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH

open Matrix
open scoped Matrix

namespace OrderedCoordinateMatrix

/-- A permutation matrix is an isometry: `Pᴴ P = 1`. -/
theorem ofEquiv_adj_mul {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (e : α ≃ β) :
    (ofEquiv e)ᴴ * ofEquiv e = 1 := by
  rw [ofEquiv_adj, ofEquiv_trans, Equiv.self_trans_symm, ofEquiv_refl]

/-- A permutation matrix is a coisometry: `P Pᴴ = 1`. -/
theorem mul_ofEquiv_adj {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (e : α ≃ β) :
    ofEquiv e * (ofEquiv e)ᴴ = 1 := by
  rw [ofEquiv_adj, ofEquiv_trans, Equiv.symm_trans_self, ofEquiv_refl]

end OrderedCoordinateMatrix

/-- A block diagonal matrix of unitary blocks is unitary. -/
theorem blockDiagonal'_unitary {ι : Type*} [Fintype ι] [DecidableEq ι] {a b : ι → Type*}
    [∀ i, Fintype (a i)] [∀ i, Fintype (b i)] [∀ i, DecidableEq (a i)] [∀ i, DecidableEq (b i)]
    (J : ∀ i, Matrix (a i) (b i) ℂ) (hJ : ∀ i, (J i)ᴴ * J i = 1) (hJ' : ∀ i, J i * (J i)ᴴ = 1) :
    (blockDiagonal' J)ᴴ * blockDiagonal' J = 1 ∧ blockDiagonal' J * (blockDiagonal' J)ᴴ = 1 := by
  rw [blockDiagonal'_conjTranspose, ← blockDiagonal'_mul, ← blockDiagonal'_mul]
  simp only [hJ, hJ']
  exact ⟨blockDiagonal'_one, blockDiagonal'_one⟩

end SymPlGH
