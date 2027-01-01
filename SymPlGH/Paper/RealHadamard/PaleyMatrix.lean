module

public import SymPlGH.Paper.Example.Defs

@[expose] public section

attribute [local simp] Function.swap

/-!
# The Paley sign matrix of order twelve

Index `0` is distinguished; an index `k` with `1 ≤ k ≤ 11` stands for the residue `k - 1` of
`𝔽₁₁`. The distinguished row and column are all ones. Between finite indices the entry is `1`
when the difference of the column residue and the row residue is a nonzero square of `𝔽₁₁`,
that is lies in `{1, 3, 4, 5, 9}`, and `-1` otherwise (also on the diagonal). This is Paley's
construction from the quadratic character of `𝔽₁₁`; it is a real Hadamard matrix of order twelve.
-/

namespace SymPlGH.Paper.RealHadamard

open SymPlGH.Paper.Example

/-- The nonzero squares of `𝔽₁₁`, as residues in `0, …, 10`. -/
def paleySquares : Finset ℕ := {1, 3, 4, 5, 9}

/-- **The Paley sign matrix of order twelve.** -/
def paley : Matrix (Fin 12) (Fin 12) ℤ := fun i j =>
  if i = 0 ∨ j = 0 then 1 else if (j.val + 11 - i.val) % 11 ∈ paleySquares then 1 else -1

theorem paley_entry (a b : Fin 12) : paley a b = 1 ∨ paley a b = -1 := by
  unfold paley
  split_ifs <;> simp

/-- The rows of the Paley matrix are pairwise orthogonal of squared length twelve. -/
theorem paley_mul_transpose :
    paley * paley.transpose = (12 : ℤ) • (1 : Matrix (Fin 12) (Fin 12) ℤ) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  revert i j
  decide

/-- The Paley matrix of order twelve is a real Hadamard matrix. -/
theorem paley_isRealHadamard : IsRealHadamard paley :=
  ⟨paley_entry, by simpa using paley_mul_transpose⟩

end SymPlGH.Paper.RealHadamard
