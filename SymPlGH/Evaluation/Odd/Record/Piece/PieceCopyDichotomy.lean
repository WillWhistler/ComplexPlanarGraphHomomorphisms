module

public import SymPlGH.Evaluation.Odd.Record.WordPieceCharts
public import SymPlGH.Evaluation.Odd.Record.BendTrace

/-!
# A copy acting on a selected piece as the identity or as zero (Lemma 15.17, reading the diagonal)

Lemma 15.17 (on an opened copy the matrix on centre points is a scalar
magic matrix; reading the diagonal at the common reference: `κ(j_i ⊗ x) = x p_i`), Lemma 15.17 (the reading
`(L_z A_x₀) ⊗ ρ_x₀` of a selected piece).

A state `c` of a word `H` acts on a word `Z` through a map `G : H ⊗ Z ⟶ Z` by `T = λ⁻¹ ≫ (c ▷ Z) ≫ G`. Its chart is the
chart of `G` after the value of `c` at the unit extended by the identity of `Z` (`RecordDatum.stateExt`,
`RecordDatum.wordMatChart_copyAct`).

Let the value of `c` at the unit be a sum `∑_h C_h (B_h ⊗ 1)` of columns `C_h` after maps `B_h` of the reference (the
copy of the centre at a slot: the realized bundle columns after the right multiplications by the images of the
points `h`). If every `B_h ⊗ 1` acts on the chart of a piece `P` of `Z` as the identity or as zero (for a piece
absorbing a cut `L`, when `B_h L` is `L` or zero: `kron_mul_dichotomy_of_cut`), and the columns acting through `G`
select one point `h₀` on the piece (`G C_h P = [h = h₀] P` whenever `B_h ⊗ 1` fixes `P`), then `P ≫ T` is `P` or zero
(`RecordDatum.comp_dichotomy_of_copyForm`).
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

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

variable (R) in
/-- **A state matrix extended by the identity of a word**: `M ⊗ 1_Z`, from the coordinates `R × Z` of the opened word
`Z` to the coordinates `R × (H ++ Z)`. -/
def stateExt {H : List (Fin R.letters)} (Z : List (Fin R.letters))
    (M : Matrix (R.Reg × WordIdx R.letterDim H) (R.Reg × WordIdx R.letterDim []) ℂ) :
    Matrix (R.Reg × WordIdx R.letterDim (H ++ Z)) (R.Reg × WordIdx R.letterDim Z) ℂ :=
  Matrix.of fun p q => M (p.1, (appendEquiv R.letterDim H Z p.2).1) (q.1, ()) *
    if (appendEquiv R.letterDim H Z p.2).2 = q.2 then 1 else 0

/-- The state extension commutes with finite sums. -/
theorem stateExt_sum {H : List (Fin R.letters)} (Z : List (Fin R.letters)) {ι : Type} (s : Finset ι)
    (M : ι → Matrix (R.Reg × WordIdx R.letterDim H) (R.Reg × WordIdx R.letterDim []) ℂ) :
    R.stateExt Z (∑ h ∈ s, M h) = ∑ h ∈ s, R.stateExt Z (M h) := by
  ext p q
  simp only [stateExt, Matrix.of_apply, Matrix.sum_apply, Finset.sum_mul]

/-- **A map of the reference before a state passes the extension**: `(M (B ⊗ 1)) ⊗ 1_Z = (M ⊗ 1_Z) (B ⊗ 1)`. -/
theorem stateExt_mul_kron {H : List (Fin R.letters)} (Z : List (Fin R.letters))
    (M : Matrix (R.Reg × WordIdx R.letterDim H) (R.Reg × WordIdx R.letterDim []) ℂ) (B : Matrix R.Reg R.Reg ℂ) :
    R.stateExt Z (M * (B ⊗ₖ (1 : Matrix (WordIdx R.letterDim []) (WordIdx R.letterDim []) ℂ))) =
      R.stateExt Z M * (B ⊗ₖ (1 : Matrix (WordIdx R.letterDim Z) (WordIdx R.letterDim Z) ℂ)) := by
  ext p q
  simp only [stateExt, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Fintype.sum_unique, Finset.sum_eq_single q.2]
  · simp only [ite_true]
    split_ifs <;> ring
  · intro z _ hz
    simp [hz]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **The value at the unit of a state tensored with the identity of a word** is the extended state. -/
theorem unitValC_otensor_oid_state {H : List (Fin R.letters)} (Z : List (Fin R.letters)) (c : R.OMap [] H) :
    R.unitValC laws (otensor laws c (oid laws Z)) = R.stateExt Z (R.unitValC laws c) := by
  ext p q
  simp only [unitValC, Matrix.map_apply, stateExt, Matrix.of_apply]
  rw [atUnit_otensor_oid laws c Z p q, map_mul, apply_ite L.complexEmbedding, map_one, map_zero]
  rfl

/-- **The chart of the action of a state through a map**: `Φ(λ⁻¹ ≫ (c ▷ Z) ≫ G) = Φ G (c ⊗ 1_Z)`. -/
theorem wordMatChart_copyAct {H Z : List (Fin R.letters)} {c : R.OMap [] H} (hc : R.OBimod laws c)
    (G : (⟨H⟩ : WordCat laws) ⊗ (⟨Z⟩ : WordCat laws) ⟶ ⟨Z⟩) :
    wordMatChart laws ((λ_ (⟨Z⟩ : WordCat laws)).inv ≫ (wordRd laws c ▷ (⟨Z⟩ : WordCat laws)) ≫ G) =
      wordMatChart laws G * R.stateExt Z (R.unitValC laws c) := by
  have e : wordRd laws c ▷ (⟨Z⟩ : WordCat laws) = wordRd laws (otensor laws c (oid laws Z)) := by
    rw [wordRd_otensor laws hc (obimod_oid laws Z), wordRd_oid, MonoidalCategory.tensorHom_id]
  rw [e, wordMatChart_comp, wordMatChart_comp, wordMatChart_wordRd laws (obimod_otensor hc (obimod_oid laws Z)),
    unitValC_otensor_oid_state]
  have hl : wordMatChart laws (λ_ (⟨Z⟩ : WordCat laws)).inv =
      (1 : Matrix (R.Reg × WordIdx R.letterDim Z) (R.Reg × WordIdx R.letterDim Z) ℂ) := wordMatChart_id laws _
  rw [hl, Matrix.mul_one]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
