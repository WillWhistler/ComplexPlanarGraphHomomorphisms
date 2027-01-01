module

public import SymPlGH.Paper.RealHadamard.PaleyCube

@[expose] public section

attribute [local simp] Function.swap

/-!
# The cube table of the Paley matrix in full

For the Paley matrix `H` of order twelve the cube table is

  `P = 20736 ⊕ 6144 (J₁₁ - I₁₁)`,

with the distinguished index first: `P₀₀ = 12⁴`, `P₀ⱼ = Pⱼⱼ = 0` for `j ≠ 0`, and all entries
at distinct finite indices equal `6144`. Hence `P Pᵀ = P²` has the three distinct positive
eigenvalues `20736²` (on the distinguished index), `(10 · 6144)²` (on the all-ones vector of the
finite indices) and `6144²` (on differences of two finite indices).
-/

namespace SymPlGH.Paper.RealHadamard

open Matrix

/-- The entries of the block matrix `20736 ⊕ 6144 (J₁₁ - I₁₁)`. -/
def paleyCubeEntry (i j : Fin 12) : ℤ :=
  if i = 0 ∧ j = 0 then 20736 else if i ≠ 0 ∧ j ≠ 0 ∧ i ≠ j then 6144 else 0

/-- The block matrix `20736 ⊕ 6144 (J₁₁ - I₁₁)`. -/
def paleyCubeBlock : Matrix (Fin 12) (Fin 12) ℤ := Matrix.of paleyCubeEntry

/-- **The cube table of the Paley matrix**: `P = 20736 ⊕ 6144 (J₁₁ - I₁₁)`. -/
theorem cubeTable_paley (i j : Fin 12) : cubeTable paley i j = paleyCubeEntry i j := by
  revert i j
  decide

/-- The cube table as a matrix. -/
def paleyCubeMatrix : Matrix (Fin 12) (Fin 12) ℤ := Matrix.of fun i j => cubeTable paley i j

theorem paleyCubeMatrix_eq : paleyCubeMatrix = paleyCubeBlock := by
  ext i j
  exact cubeTable_paley i j

/-- The distinguished basis vector. -/
def cubeVecZero : Fin 12 → ℤ := fun i => if i = 0 then 1 else 0

/-- The all-ones vector on the finite indices. -/
def cubeVecOnes : Fin 12 → ℤ := fun i => if i = 0 then 0 else 1

/-- The difference of the basis vectors of the finite indices `1` and `2`. -/
def cubeVecDiff : Fin 12 → ℤ := fun i => if i = 1 then 1 else if i = 2 then -1 else 0

theorem paleyCubeBlock_gram_zero :
    (paleyCubeBlock * paleyCubeBlockᵀ) *ᵥ cubeVecZero = (20736 ^ 2 : ℤ) • cubeVecZero := by
  funext i
  revert i
  decide

theorem paleyCubeBlock_gram_ones :
    (paleyCubeBlock * paleyCubeBlockᵀ) *ᵥ cubeVecOnes = ((10 * 6144) ^ 2 : ℤ) • cubeVecOnes := by
  funext i
  revert i
  decide

theorem paleyCubeBlock_gram_diff :
    (paleyCubeBlock * paleyCubeBlockᵀ) *ᵥ cubeVecDiff = (6144 ^ 2 : ℤ) • cubeVecDiff := by
  funext i
  revert i
  decide

/-- **`P Pᵀ` has three distinct positive eigenvalues.** For the cube table `P` of the Paley
matrix, `20736²`, `(10 · 6144)²` and `6144²` are eigenvalues of `P Pᵀ`, with nonzero
eigenvectors the distinguished basis vector, the all-ones vector of the finite indices, and
the difference of two finite basis vectors. -/
theorem paleyCube_gram_three_eigenvalues :
    ∃ (μ : Fin 3 → ℤ) (v : Fin 3 → Fin 12 → ℤ), Function.Injective μ ∧ (∀ k, 0 < μ k) ∧
      (∀ k, v k ≠ 0) ∧
        ∀ k, (paleyCubeMatrix * paleyCubeMatrixᵀ) *ᵥ v k = μ k • v k := by
  refine ⟨![20736 ^ 2, (10 * 6144) ^ 2, 6144 ^ 2], ![cubeVecZero, cubeVecOnes, cubeVecDiff],
    by decide, by decide, ?_, ?_⟩
  · intro k
    fin_cases k
    · exact fun h => by simpa [cubeVecZero] using congrFun h 0
    · exact fun h => by simpa [cubeVecOnes] using congrFun h 1
    · exact fun h => by simpa [cubeVecDiff] using congrFun h 1
  · intro k
    rw [paleyCubeMatrix_eq]
    fin_cases k
    · exact paleyCubeBlock_gram_zero
    · exact paleyCubeBlock_gram_ones
    · exact paleyCubeBlock_gram_diff

end SymPlGH.Paper.RealHadamard
