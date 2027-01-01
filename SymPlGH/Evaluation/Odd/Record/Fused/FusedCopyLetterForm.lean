module

public import SymPlGH.Evaluation.Odd.Record.Fused.FusedCopyLetterKron

/-!
# The action of a copy on a letter from its copy form and the actions of its columns (Lemma 15.17)

Lemma 15.17 (the copy `(γ_i ⊗ 1)(m^* η)` of the centre: realized bundle columns after the right
multiplications by the images of the points; the diagonal read at the common reference: `κ(j_i ⊗ x) = x p_i`).

The value at the unit of the action `stateActO c G` of a state on a word is `U(G) (U(c) ⊗ 1)`
(`RecordDatum.unitValC_stateActO`). For a copy form `U(c) = ∑_j C_j (B_j ⊗ 1)` whose columns act through `G` in
Kronecker form, `U(G) (C_j ⊗ 1) = ∑_l B'_(j l) ⊗ P_(j l)`, the action of the copy is the Kronecker form
`∑_(j, l) B'_(j l) B_j ⊗ P_(j l)` (`RecordDatum.unitValC_stateActO_of_copyForm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **The value at the unit of the action of a state through a map**: `U(G) (U(c) ⊗ 1_x)`. -/
theorem unitValC_stateActO {H x : List (Fin R.letters)} {c : R.OMap [] H} {G : R.OMap (H ++ x) x}
    (hc : R.OBimod laws c) (hG : R.OBimod laws G) :
    R.unitValC laws (stateActO laws c G) = R.unitValC laws G * R.stateExt x (R.unitValC laws c) := by
  have h := wordMatChart_copyAct laws hc (wordRd laws G)
  rw [wordRd_stateActO hc hG, wordMatChart_wordRd laws (obimod_stateActO hc hG),
    wordMatChart_wordRd laws hG] at h
  exact h

/-- **The action of a copy on a word from its copy form and the Kronecker forms of its columns**: for
`U(c) = ∑_j C_j (B_j ⊗ 1)` and `U(G) (C_j ⊗ 1_x) = ∑_l B'_(j l) ⊗ P_(j l)`, the value at the unit of the action of `c`
through `G` is `∑_(j, l) B'_(j l) B_j ⊗ P_(j l)`. -/
theorem unitValC_stateActO_of_copyForm {H x : List (Fin R.letters)} {c : R.OMap [] H} {G : R.OMap (H ++ x) x}
    (hc : R.OBimod laws c) (hG : R.OBimod laws G) {ι : Type} [Fintype ι]
    (C : ι → Matrix (R.Reg × WordIdx R.letterDim H) (R.Reg × WordIdx R.letterDim []) ℂ)
    (Bc : ι → Matrix R.Reg R.Reg ℂ)
    (hcf : R.unitValC laws c =
      ∑ j, C j * (Bc j ⊗ₖ (1 : Matrix (WordIdx R.letterDim []) (WordIdx R.letterDim []) ℂ)))
    {κ : ι → Type} [∀ j, Fintype (κ j)] (B' : ∀ j, κ j → Matrix R.Reg R.Reg ℂ)
    (P : ∀ j, κ j → Matrix (WordIdx R.letterDim x) (WordIdx R.letterDim x) ℂ)
    (hcol : ∀ j, R.unitValC laws G * R.stateExt x (C j) = ∑ l, B' j l ⊗ₖ P j l) :
    R.unitValC laws (stateActO laws c G) =
      ∑ jl : (Σ j, κ j), (B' jl.1 jl.2 * Bc jl.1) ⊗ₖ P jl.1 jl.2 := by
  rw [unitValC_stateActO hc hG, hcf, stateExt_sum, Matrix.mul_sum, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [stateExt_mul_kron, ← Matrix.mul_assoc, hcol j, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← mul_kronecker_mul, Matrix.mul_one]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
