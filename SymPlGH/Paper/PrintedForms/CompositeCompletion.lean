module

public import SymPlGH.Evaluation.Odd.Record.Completion

/-!
# Lemma 13.25(b): the completion of a composite

For maps `f : Y → Y'` and `q : Y' → Y''` (matrices `Matrix Y' Y` and `Matrix Y'' Y'`),
the completion of `q f` is read off the completions of `q` and `f`:
`(q f)^(η ⊗ η' ⊗ y) = q̂(η ⊗ f̂(1 ⊗ η' ⊗ y))`. In coordinates, with the algebra of
numberings on the coordinates `Λ`, the right side sums over the coordinate `t` of the
middle numbering and the letter `y'` of `Y'`, and `f̂(1 ⊗ ·)` is `f̂` at the unit in the
first factor.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open Matrix SymPlGH.Evaluation.Odd.Record
open scoped Kronecker BigOperators

variable {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
variable {Y Y' Y'' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
  [Fintype Y''] [DecidableEq Y'']

/-- **Lemma 13.25(b).** For `f : Y → Y'` and `q : Y' → Y''`,
`(q f)^(η ⊗ η' ⊗ y) = q̂(η ⊗ f̂(1 ⊗ η' ⊗ y))`: as maps, `(q f)^` is the composition node of
`q̂` and `f̂`; entry by entry, the value at `(i, y'')` and `((a, b), y)` is
`∑_{t, y'} q̂((i, y''), ((a, t), y')) ∑_u 1_u f̂((t, y'), ((u, b), y))`. -/
theorem completion_comp_printed (A : RegAlgebra Λ 𝕜) (PY : RefPassage Λ Y 𝕜)
    (PY' : RefPassage Λ Y' 𝕜) (PY'' : RefPassage Λ Y'' 𝕜) (q : Matrix Y'' Y' 𝕜)
    (f : Matrix Y' Y 𝕜) :
    completion A PY PY'' (q * f) = compNode A (completion A PY' PY'' q) (completion A PY PY' f) ∧
    ∀ (i : Λ) (y'' : Y'') (a b : Λ) (y : Y),
      completion A PY PY'' (q * f) (i, y'') ((a, b), y) =
        ∑ t, ∑ y' : Y', completion A PY' PY'' q (i, y'') ((a, t), y') *
          ∑ u, A.unit u * completion A PY PY' f (t, y') ((u, b), y) := by
  refine ⟨completion_mul A PY PY' PY'' q f, fun i y'' a b y => ?_⟩
  rw [completion_mul A PY PY' PY'' q f]
  rfl

end SymPlGH.Paper
