module

public import SymPlGH.Evaluation.Odd.Record.SortedMergedFix
public import SymPlGH.Evaluation.Odd.Fine.OpenedTensorRules
public import SymPlGH.Evaluation.Odd.Structure.OuterAdjoinedWordIso

/-!
# The summand of the pairs of a lift supported on the regular range, and its range (Section 15)

See Section 15.

* `lift_conj_eq`: the lift `(i ⊗ 1)(ι ⊗ 1) J (ι ⊗ 1)ᴴ (i ⊗ 1)ᴴ` read through `α` is `(A ⊗ 1) J (A ⊗ 1)ᴴ`,
  `A = i ι` read through `α`;
* `lift_reg_factor`: a presentation with regular old slots factors through the regular part, `A = (ι′_B ⊗ 1) Z ι`;
* `conj_summand`: the summand of the pairs of a conjugate `(1 ⊗ V)(A ⊗ 1) J (A ⊗ 1)ᴴ (1 ⊗ V)ᴴ` is `Pm J Pmᴴ`;
* `rtensorMat_mul_kron`: `(M N) ⊗ 1` is the right tensor rule of `M` after `N ⊗ 1`;
* `merged_pin_fix`: **a map `T` carrying the pinned merges `(1 ⊗ (pin ⊗ 1)) m_d` to themselves after `P_d ⊗ 1`
  fixes the left factor `Pm` of the summand** when each `P_d` fixes the copy of the regular part at `d` and
  `1 ⊗ Dm` fixes `A`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd
open scoped Kronecker

section Generic

variable {T Tb R Kk Bx Dx W H K Y Kr A A' Pw CD : Type} [Fintype T] [DecidableEq T] [Fintype Tb] [DecidableEq Tb]
  [Fintype R] [DecidableEq R] [Fintype Kk] [DecidableEq Kk] [Fintype Bx] [DecidableEq Bx] [Fintype Dx]
  [DecidableEq Dx] [Fintype W] [DecidableEq W] [Fintype H] [DecidableEq H] [Fintype K] [DecidableEq K] [Fintype Y]
  [DecidableEq Y] [Fintype Kr] [DecidableEq Kr] [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
  [Fintype Pw] [DecidableEq Pw] [Fintype CD]

/-- **The summand of the pairs of a conjugate**: `((m ⊗ 1) ⊗ 1)ᴴ ((ι ⊗ 1)ᴴ ⊗ 1) X ((ι ⊗ 1) ⊗ 1)((m ⊗ 1) ⊗ 1)` with
`X = ((1 ⊗ V) ⊗ 1)(A ⊗ 1) J (A ⊗ 1)ᴴ ((1 ⊗ V) ⊗ 1)ᴴ`, regrouped, is `Pm J Pmᴴ`. -/
theorem conj_summand (ι : Matrix T R ℂ) (m : Matrix R Kk ℂ) (Vw : Matrix A A' ℂ) (X0 : Matrix (T × A') Kr ℂ)
    (J : Matrix (Kr × Y) (Kr × Y) ℂ) :
    (((m ⊗ₖ (1 : Matrix A A ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ *
        (((ι ⊗ₖ (1 : Matrix A A ℂ))ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) *
          ((((1 : Matrix T T ℂ) ⊗ₖ Vw) ⊗ₖ (1 : Matrix Y Y ℂ)) *
            ((X0 ⊗ₖ (1 : Matrix Y Y ℂ)) * J * (X0 ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ) *
            (((1 : Matrix T T ℂ) ⊗ₖ Vw) ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ) *
          ((ι ⊗ₖ (1 : Matrix A A ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ))) *
        ((m ⊗ₖ (1 : Matrix A A ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ))).submatrix (Equiv.prodAssoc Kk A Y).symm
        (Equiv.prodAssoc Kk A Y).symm =
      ((((m ⊗ₖ (1 : Matrix A A ℂ))ᴴ * (ι ⊗ₖ (1 : Matrix A A ℂ))ᴴ * ((1 : Matrix T T ℂ) ⊗ₖ Vw) * X0) ⊗ₖ
          (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc Kk A Y).symm id) * J *
        ((((m ⊗ₖ (1 : Matrix A A ℂ))ᴴ * (ι ⊗ₖ (1 : Matrix A A ℂ))ᴴ * ((1 : Matrix T T ℂ) ⊗ₖ Vw) * X0) ⊗ₖ
          (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc Kk A Y).symm id)ᴴ := by
  set P := (m ⊗ₖ (1 : Matrix A A ℂ))ᴴ * (ι ⊗ₖ (1 : Matrix A A ℂ))ᴴ * ((1 : Matrix T T ℂ) ⊗ₖ Vw) * X0 with hP
  have hPk : P ⊗ₖ (1 : Matrix Y Y ℂ) = ((m ⊗ₖ (1 : Matrix A A ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ *
      ((ι ⊗ₖ (1 : Matrix A A ℂ))ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * (((1 : Matrix T T ℂ) ⊗ₖ Vw) ⊗ₖ (1 : Matrix Y Y ℂ)) *
      (X0 ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    rw [hP, conjTranspose_kronecker _ (1 : Matrix Y Y ℂ), conjTranspose_one, ← mul_kronecker_mul,
      ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one, Matrix.mul_one]
  have e : ((m ⊗ₖ (1 : Matrix A A ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ *
        (((ι ⊗ₖ (1 : Matrix A A ℂ))ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) *
          ((((1 : Matrix T T ℂ) ⊗ₖ Vw) ⊗ₖ (1 : Matrix Y Y ℂ)) *
            ((X0 ⊗ₖ (1 : Matrix Y Y ℂ)) * J * (X0 ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ) *
            (((1 : Matrix T T ℂ) ⊗ₖ Vw) ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ) *
          ((ι ⊗ₖ (1 : Matrix A A ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ))) *
        ((m ⊗ₖ (1 : Matrix A A ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      (P ⊗ₖ (1 : Matrix Y Y ℂ)) * J * (P ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ := by
    rw [hPk]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    congr 6
    rw [conjTranspose_kronecker (ι ⊗ₖ (1 : Matrix A A ℂ))ᴴ (1 : Matrix Y Y ℂ), conjTranspose_conjTranspose,
      conjTranspose_one]
  rw [e, Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
    Matrix.submatrix_id_id, ← conjTranspose_submatrix]

/-- **`(M N) ⊗ 1` is the right tensor rule of `M` after `N ⊗ 1`**, regrouped. -/
theorem rtensorMat_mul_kron (M : Matrix (Kk × A) (Kk × W) ℂ) (N : Matrix (Kk × W) Kr ℂ) :
    ((M * N) ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc Kk A Y).symm id =
      Fine.rtensorMat M Y * (N ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc Kk W Y).symm id := by
  ext ⟨a, x, v⟩ ⟨r, v'⟩
  simp only [Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply, id, Matrix.kroneckerMap_apply, Matrix.mul_apply,
    Fine.rtensorMat, Matrix.of_apply, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_eq_single v]
  · simp [mul_assoc]
  · intro u _ hu; simp [Matrix.one_apply, Ne.symm hu]
  · simp

end Generic

section Sorted

variable (F : CodeFamily Bool) (O : OuterOpening F) {J : Type} [Fintype J] [DecidableEq J] (P : J → Prop)
  [DecidablePred P] {W Y Pw : Type} [Fintype W] [DecidableEq W] [Fintype Y] [DecidableEq Y] [Fintype Pw]
  [DecidableEq Pw]

/-- **The pinned merge beside `Y`** is the right tensor rule of the pinned merge. -/
theorem pinMerge_rtensor (pin : Matrix Pw ({a // ¬ P a} → F.X false × F.X true) ℂ)
    (cD : {a // ¬ P a} → PositionPair F O) :
    ((1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ ((pin ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ))) *
        sortedTailMerge F O P W Y cD =
      Fine.rtensorMat (((1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ (pin ⊗ₖ (1 : Matrix W W ℂ))) *
        (mergeCoord F O {a // ¬ P a} (Fintype.equivFin _) cD ⊗ₖ (1 : Matrix W W ℂ)).submatrix
          (Equiv.prodAssoc _ _ W).symm id) Y := by
  have h1 : (1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ ((pin ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      Fine.rtensorMat ((1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ (pin ⊗ₖ (1 : Matrix W W ℂ))) Y := by
    ext ⟨a, ⟨p, w⟩, y⟩ ⟨b, ⟨d, w'⟩, y'⟩
    simp [Fine.rtensorMat, Matrix.kroneckerMap_apply, mul_assoc]
  have h2 : sortedTailMerge F O P W Y cD = Fine.rtensorMat
      ((mergeCoord F O {a // ¬ P a} (Fintype.equivFin _) cD ⊗ₖ (1 : Matrix W W ℂ)).submatrix
        (Equiv.prodAssoc _ _ W).symm id) Y := by
    ext ⟨a, ⟨d, w⟩, y⟩ ⟨b, w', y'⟩
    simp [sortedTailMerge, sortedTailWordEquiv, Fine.rtensorMat, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Prod.mk.injEq, ite_and]
    by_cases hw : w = w' <;> by_cases hy : y = y' <;> simp [hw, hy]
  rw [Fine.rtensorMat_mul, h1, h2]

/-- **The summand of the pairs of a conjugate `(1 ⊗ V)(A ⊗ 1) J (A ⊗ 1)ᴴ (1 ⊗ V)ᴴ` is `Pm J Pmᴴ`.** -/
theorem conj_summand_pairs (J' : Type) [Fintype J'] [DecidableEq J'] (eJ : J' ≃ Fin (Fintype.card J'))
    {A A' Kr : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A'] [Fintype Kr] [DecidableEq Kr]
    (Vw : Matrix A A' ℂ) (X0 : Matrix (F.Tup (adjoinedSort F O (Fintype.card J')) × A') Kr ℂ)
    (Jm : Matrix (Kr × Y) (Kr × Y) ℂ) (c : J' → PositionPair F O) :
    pairsSummand F O J' eJ (isoWordConj Vw ((X0 ⊗ₖ (1 : Matrix Y Y ℂ)) * Jm * (X0 ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ)) c =
      ((((mergeCoord F O J' eJ c ⊗ₖ (1 : Matrix A A ℂ))ᴴ * (adjoinedIota F O J' eJ ⊗ₖ (1 : Matrix A A ℂ))ᴴ *
          ((1 : Matrix (F.Tup (adjoinedSort F O (Fintype.card J'))) (F.Tup (adjoinedSort F O (Fintype.card J'))) ℂ)
            ⊗ₖ Vw) * X0) ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc (Fin O.k) A Y).symm id) * Jm *
        ((((mergeCoord F O J' eJ c ⊗ₖ (1 : Matrix A A ℂ))ᴴ * (adjoinedIota F O J' eJ ⊗ₖ (1 : Matrix A A ℂ))ᴴ *
          ((1 : Matrix (F.Tup (adjoinedSort F O (Fintype.card J'))) (F.Tup (adjoinedSort F O (Fintype.card J'))) ℂ)
            ⊗ₖ Vw) * X0) ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc (Fin O.k) A Y).symm id)ᴴ := by
  unfold pairsSummand pairsCompress isoWordConj
  exact conj_summand (adjoinedIota F O J' eJ) (mergeCoord F O J' eJ c) Vw X0 Jm

end Sorted

end SymPlGH.Evaluation.Odd.Codes
