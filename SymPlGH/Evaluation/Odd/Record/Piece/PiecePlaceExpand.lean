module

public import SymPlGH.Evaluation.Odd.Record.WordPieceCharts

@[expose] public section

attribute [local simp] Function.swap

/-!
# A reader expanded through two families of place cuts, and the parts of its piece (Lemma 15.17)

Section 15 (the head cuts of the places of the two old sorts), Lemma 15.17 (the refined pieces `E_c Θ_i`), Lemma 13.19.

A reader read as `Θ = ∑ₓ A_x ⊗ ρ_x` is unchanged by the two partitions of the unit given by the place cuts of the two
old sorts, `∑_i D^L_i = 1 = ∑_i D^R_i` with `D^L_i = ∑_h a_(i,h) ⊗ α_(i,h)` and `D^R_i = ∑_h b_(i,h) ⊗ β_(i,h)`. So it
is read on the refined index `q = ((i_L, h_L), (i_R, h_R), x)` as `∑_q (a b A_x) ⊗ (α β ρ_x)`
(`kron_sum_expand_placeCuts`). A selected piece `φ† (z Θ) φ` with `φ` read as `1 ⊗ U` and `Θ` read as `∑_q A_q ⊗ ρ_q`
for any matrices `A_q` is read as `∑_q (L_z A_q) ⊗ (U ρ_q U†)` (`RecordDatum.wordMatChart_piece_matParts`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

/-- A sum of Kronecker products renumbered on the second factor is the sum of the renumbered second factors. -/
theorem kron_sum_submatrix_prodCongr {ι W W' Λ : Type} [Fintype Λ] (A : Λ → Matrix ι ι ℂ) (ρ : Λ → Matrix W W ℂ)
    (e : W' ≃ W) :
    (∑ x, A x ⊗ₖ ρ x).submatrix (Equiv.prodCongr (Equiv.refl ι) e) (Equiv.prodCongr (Equiv.refl ι) e) =
      ∑ x, A x ⊗ₖ (ρ x).submatrix e e := by
  ext p q
  simp only [Matrix.submatrix_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply, Equiv.prodCongr_apply,
    Equiv.coe_refl, Prod.map, id]

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
