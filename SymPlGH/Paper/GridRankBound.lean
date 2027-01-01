module

public import SymPlGH.Structure.Cross.OrdinaryTranslation

/-!
# The number of bits bounds the rank of the modulus (Theorem 24.2)

Theorem 24.2 of the paper: for a symmetric matrix `A` without magnitudes whose planar problem is
not `#P`-hard, the data of the factorisation can be chosen with one bit vector, one index and one
phase for a colour as a row and as a column and with a symmetric Hadamard factor; and the number
`e` of bits satisfies `2 ^ e ≥ rank |A|`, where `|A|` is the matrix
of the absolute values of the entries.

The bound holds for every grid: the entries of the phases and of the core have absolute value
`1`, so the entry of `|A|` at `(x, y)` depends on the bit vector of `x` and on `y` only, and `|A|`
factors through the `2 ^ e` bit vectors (`rank_le_of_factor`).

* `rank_le_of_factor`: a real matrix whose entry at `(x, y)` depends on a word of `x` in
  `Fin e → Fin 2` and on `y` has rank at most `2 ^ e`;
* `symmetricGrid_rank_norm_le`: the bound at a symmetric grid;
* `symmetricGrid_and_rank`: Theorem 24.2 with the bound, at a nonhard lifted ordinary edge.
-/

@[expose] public section

namespace SymPlGH.Paper.GridRankBound

open SymPlGH.Structure SymPlGH.Structure.Grid SymPlGH.Assembly SymPlGH.GHStatement
  PlanarCounting.Statement

/-- A matrix whose entries at `(x, y)` depend on a word of `x` in `Fin e → Fin 2` and on `y` has
rank at most `2 ^ e`. -/
theorem rank_le_of_factor {l r e : ℕ} (M : Matrix (Fin l) (Fin r) ℝ) (w : Fin l → Fin e → Fin 2)
    (f : (Fin e → Fin 2) → Fin r → ℝ) (hM : ∀ x y, M x y = f (w x) y) : M.rank ≤ 2 ^ e := by
  classical
  let P : Matrix (Fin l) (Fin e → Fin 2) ℝ := fun x s => if w x = s then 1 else 0
  let N : Matrix (Fin e → Fin 2) (Fin r) ℝ := fun s y => f s y
  have hPN : M = P * N := by
    ext x y
    rw [Matrix.mul_apply, hM]
    simp [P, N]
  rw [hPN]
  refine (Matrix.rank_mul_le_left P N).trans ((Matrix.rank_le_card_width P).trans ?_)
  simp

theorem norm_of_isTorsion {z : ℂ} (h : IsTorsion z) : ‖z‖ = 1 := by
  obtain ⟨n, hn, hz⟩ := h
  exact Complex.norm_eq_one_of_pow_eq_one hz hn.ne'

/-- The bound at a symmetric grid: the rank of the matrix of absolute values is at most
`2 ^ bits`. -/
theorem symmetricGrid_rank_norm_le {q : ℕ} {D : Fin q → Fin q → ℂ} (G : SymmetricGrid D) :
    (Matrix.of fun x y => ‖D x y‖).rank ≤ 2 ^ G.bits := by
  refine rank_le_of_factor _ G.word (fun s y => ‖G.scale‖ * ‖gridFactor G.coupling s (G.word y)‖)
    fun x y => ?_
  simp only [Matrix.of_apply, G.entry x y, norm_mul, norm_of_isTorsion (G.phase_torsion x),
    norm_of_isTorsion (G.phase_torsion y), norm_of_isTorsion (G.core_torsion _ _), mul_one]

/-- **Theorem 24.2**: at a lifted ordinary edge whose problem is not `#P`-hard there is a
symmetric grid (one bit vector, one index and one phase for a colour as a row and as a column, a
symmetric root-of-unity Hadamard core, and the moment law), and its number `e` of bits satisfies
`2 ^ e ≥ rank |A|`. -/
theorem symmetricGrid_and_rank {q : ℕ} (P : Presentation q)
    (lifted : (EdgeProblem.ordinary P).Lifted)
    (notHard : ¬ IsTuringHard (EdgeProblem.ordinary P).member.2) :
    ∃ G : SymmetricGrid (EdgeProblem.entry (.ordinary P)),
      (Matrix.of fun x y => ‖EdgeProblem.entry (.ordinary P) x y‖).rank ≤ 2 ^ G.bits := by
  obtain ⟨G⟩ := SymPlGH.Assembly.gridStructure (.ordinary P) lifted notHard
  exact ⟨G, symmetricGrid_rank_norm_le G⟩

end SymPlGH.Paper.GridRankBound
