module

public import SymPlGH.Paper.Separation.GramClassIndex
public import SymPlGH.Paper.GridRankBound

/-!
# The number of bits bounds the rank of the modulus (Theorem 22.8)

Theorem 22.8 of the paper with the bound on the number of bits: for a matrix `B` without
magnitudes whose bipartite problem is not `#P`-hard, the factorisation
`B(x,y) = λ θ_x θ'_y H(a(x), a'(y)) ∏_j κ_j^{[s_j(x) ≠ s'_j(y)]}` with the index the Gram class at
`z₀`, and the number `e` of bits satisfies `2 ^ e ≥ rank |B|`, where `|B|` is the matrix of the
absolute values of the entries.

* `crossGrid_rank_norm_le`: at every rectangular grid the entry of `|B|` at `(x, y)` depends on
  the bit vector of `x` and on `y` only, since the phases and the core have absolute value `1`;
  so `rank |B| ≤ 2 ^ bits`;
* `separation_and_rank`: Theorem 22.8 with the bound.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.SeparationRankBound

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.TwoSorted
open SymPlGH.TwoSorted.TwinPhaseCompletionData SymPlGH.Core SymPlGH.Bridge SymPlGH.Structure.Characters
open SymPlGH SymPlGH.Structure SymPlGH.Structure.Grid SymPlGH.Paper.GridRankBound
open SymPlGH.Structure.Cross (complexTable)
open scoped Matrix

/-- The bound at a rectangular grid: the rank of the matrix of absolute values is at most
`2 ^ bits`. -/
theorem crossGrid_rank_norm_le {l r : ℕ} {D : Fin l → Fin r → ℂ} (G : CrossGrid D) :
    (Matrix.of fun x y => ‖D x y‖).rank ≤ 2 ^ G.bits := by
  refine rank_le_of_factor _ G.leftWord
    (fun s y => ‖G.scale‖ * ‖gridFactor G.coupling s (G.rightWord y)‖) fun x y => ?_
  simp only [Matrix.of_apply, G.entry x y, norm_mul, norm_of_isTorsion (G.leftPhase_torsion x),
    norm_of_isTorsion (G.rightPhase_torsion y), norm_of_isTorsion (G.core_torsion _ _), mul_one]

open Classical in
/-- **Theorem 22.8 (separation)**, with the bound on the number of bits. Let `B` be a lifted block
whose bipartite problem is not `#P`-hard. Its phased presentation `D` of `c⁻¹ B` has a monomial
parametrisation of its Ising torus by Laurent exponents, and for every nonzero polynomial `avoid`
there are the data of Lemma 22.4 for the deformed block `B(z)`, a sample `z₀`, and a factorisation
`B(x,y) = λ θ_x θ'_y H(a(x), a'(y)) ∏_j κ_j^{[s_j(x) ≠ s'_j(y)]}` (`CrossGrid`: root-of-unity
phases, a Hadamard matrix `H` of order `m` with root-of-unity entries, couplings different from
`0, ±1`, each pair of bit vector and index carried by the same number of colours on each side),
in which two left colours have the same index exactly when they lie in one Gram class of `B(z₀)`,
two right colours exactly when they lie in one Gram class of `B(z₀)*`, and the number `e` of bits
satisfies `2 ^ e ≥ rank |B|`. -/
theorem separation_and_rank {F : ExactFieldPresentation} {l r : ℕ} {B : Fin l → Fin r → F.K}
    (lifted : LiftedTable (complexTable F B))
    (notHard : ¬ IsTuringHard (unmarkedPresentation F B).symmetricBlockPresentation) :
    ∃ (q : ℕ) (D : TwinPhaseCompletionData F l r q q) (c : F.K) (g : ℕ)
      (exponent : Fin l → Fin r → Fin g → ℤ),
      c ≠ 0 ∧ (∀ x y, D.originalPresentation.block x y = c⁻¹ * B x y) ∧
      (∀ N : crossDomains l r 0 × crossDomains l r 1 → Qbarˣ, D.RespectsActualCrossRelations N ↔
        ∃ z : Fin g → Qbarˣ, N = laurentDresser exponent z) ∧
      ∀ avoid : MvPolynomial (Fin g) ℂ, avoid ≠ 0 →
        ∃ (X : FixedTopProjections (deformedBlock (complexTable F B) exponent) avoid)
          (grid : CrossGrid (complexTable F B)),
          (∀ x x', grid.leftLabel x = grid.leftLabel x' ↔
            SameGramClass (deformedBlock (complexTable F B) exponent X.z₀) x x') ∧
          (∀ y y', grid.rightLabel y = grid.rightLabel y' ↔
            SameGramClass (deformedBlock (complexTable F B) exponent X.z₀)ᴴ y y') ∧
          (Matrix.of fun x y => ‖complexTable F B x y‖).rank ≤ 2 ^ grid.bits := by
  obtain ⟨q, D, c, g, exponent, hc, hBlock, complete, rest⟩ :=
    separation_index_eq_gramClass lifted notHard
  refine ⟨q, D, c, g, exponent, hc, hBlock, complete, fun avoid live => ?_⟩
  obtain ⟨X, grid, left, right⟩ := rest avoid live
  exact ⟨X, grid, left, right, crossGrid_rank_norm_le grid⟩

end SymPlGH.Paper.SeparationRankBound
