module

public import SymPlGH.Evaluation.Odd.Record.Fused.FusedCopyLetterForm
public import SymPlGH.Evaluation.Odd.Record.WordCapNatural
public import SymPlGH.Evaluation.Odd.Record.CupWordTerm
public import SymPlGH.Evaluation.Odd.Record.Cap.CapWindowGlue
public import SymPlGH.Evaluation.Odd.Record.NeutralRepAt
/-!
# The whole left action at a copy read on the parts through the positions of the points (Lemma 15.17)

Lemma 15.17 (the positions of the points of `J` among the copies of the centre; the reading `∑_x R(h_x) ⊗ ρ_x`;
the diagonal read at the common reference:
`κ(j_i ⊗ x) = x p_i`).

Let the value of a copy `c` at the unit be its copy form `∑_j C_j (B_j ⊗ 1)` (realized columns after right
multiplications of the reference). If every column acts on the letter `d` through `eSideRW` as `∑_w R_(j w) ⊗ Π_w`,
where the `Π_w` beside the identity of `dᵛ` act on every part `M_x` as the indicator of the position `pos x`, then the
whole left action at `c` reads the parts with `E x = ∑_j R_(j, pos x) B_j`
(`RecordDatum.RecordVacua.fusedLactW_copy_kronEigenReads_of_positions`).

The action of a column through `eSideRW` is the action of the projected column through `hostSideR`, which is
`1_R ⊗ K` (`RecordDatum.RecordVacua.unitValC_eSideRW_mul_stateExt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **A map beside the identity after an extended state** is the extension of the composite:
`U(A ⊗ 1_Z) (M ⊗ 1_Z) = (U(A) M) ⊗ 1_Z`. -/
theorem unitValC_otensor_oid_mul_stateExt {H H' : List (Fin R.letters)} (A : R.OMap H H') (Z : List (Fin R.letters))
    (M : Matrix (R.Reg × WordIdx R.letterDim H) (R.Reg × WordIdx R.letterDim []) ℂ) :
    R.unitValC laws (otensor laws A (oid laws Z)) * R.stateExt Z M = R.stateExt Z (R.unitValC laws A * M) := by
  ext p q
  rw [unitValC_otensor_oid laws A Z]
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, kroneckerMap_apply, stateExt, Matrix.of_apply,
    openedSplitIdx, Matrix.one_apply, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← (appendEquiv R.letterDim H Z).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.apply_symm_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single q.2]
  · by_cases h : (appendEquiv R.letterDim H' Z p.2).2 = q.2 <;> simp [h]
  · intro t _ ht
    simp [ht]
  · intro h
    exact absurd (Finset.mem_univ _) h

namespace RecordVacua

variable (X : RecordVacua laws) {d : Fin R.letters} {hdd : R.dual (R.dual d) = d} {ξ : L.K}

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
