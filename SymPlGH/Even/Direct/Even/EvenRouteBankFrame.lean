module

public import SymPlGH.Problem.CurrentCodeMapBank

/-!
# Changing the charts of a bank member by fixed maps

Lemma 14.35 (every member is a fixed linear reading of an actual
tensor at a fixed boundary), Lemma 17.24.

A map is a bank member at charts `A U`, `B V` exactly when `V M Uᴴ` is one at `A`, `B`
(`currentCodeMapBank_rechart`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.ResiduePalette

open scoped Matrix Kronecker

variable {l r a b : ℕ} {P : Presentation l r} (R : ResiduePalette P)
  {I J I' J' : Type} [Fintype I] [Fintype J] [Fintype I'] [Fintype J']
  {u : Fin a → Bool} {v : Fin b → Bool} {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}

/-- **Changing the charts by fixed maps**: `M` is a member at `A U`, `B V` exactly when `V M Uᴴ` is a member
at `A`, `B`. -/
theorem currentCodeMapBank_rechart (A : Matrix (Fin a → Fin l ⊕ Fin r) I ℂ) (B : Matrix (Fin b → Fin l ⊕ Fin r) J ℂ)
    (U : Matrix I I' ℂ) (V : Matrix J J' ℂ) (M : Matrix J' I' ℂ) :
    M ∈ R.currentCodeMapBank u v p q (A * U) (B * V) ↔ V * M * Uᴴ ∈ R.currentCodeMapBank u v p q A B := by
  have e : B * V * M * (A * U)ᴴ = B * (V * M * Uᴴ) * Aᴴ := by
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  simp only [currentCodeMapBank, Set.mem_ofPred_eq, e]

end SymPlGH.TwoSorted.ResiduePalette
