module

public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedCopyOps
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyActIdem
public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedLetterReadings
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreCopyEta
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyEndCut
public import SymPlGH.Evaluation.Odd.Record.VerificationInvariants
public import SymPlGH.Evaluation.Odd.Record.BendingDensityRead
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftPieceCut

/-!
# The block laws of the turned actions of the cut units as operator laws (Lemma 15.17)

Lemma 15.17.

If opened maps `A_k` of one letter compose as the blocks, `A_i ≫ A_k = [i = k] A_i`, their values at the unit are
idempotent and pairwise orthogonal on every copy (`RecordDatum.opLaws_of_blocks`), and if they sum to the identity
their values sum to `1` there (`RecordDatum.opSum_of_blocks`). The turned action of the host beside the cut unit of
the block `k` is the action of the cut unit through the turned action scaled by `ξ`
(`RecordDatum.RecordVacua.wordRd_stateActO_turnedSideR`, `RecordDatum.RecordVacua.wordRd_stateActRO_turnedSideL`), so
the block laws of the actions of the cut units (route (b)) give these premises
(`RecordDatum.RecordVacua.turnedSideR_copyLaws`, `RecordDatum.RecordVacua.turnedSideL_copyLaws`). Carrying through a passage preserves
products and the identity (`RecordDatum.rightCutOp_mul`, `RecordDatum.rightCutOp_one`).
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

section Generic

variable {Λ Y Z : Type} [Fintype Λ] [DecidableEq Λ] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

/-- **The carried operator as a product**: `c⁻¹ (1 ⊗ D) c`, reassociated. -/
theorem rightCutOp_eq_mul (P : RefPassage Λ Y ℂ) (D : Matrix (Λ × Z) (Λ × Z) ℂ) :
    rightCutOp P D = ((P.cinv ⊗ₖ (1 : Matrix Z Z ℂ)) *
      (((1 : Matrix Y Y ℂ) ⊗ₖ D).submatrix (Equiv.prodAssoc Y Λ Z) (Equiv.prodAssoc Y Λ Z)) *
      (P.c ⊗ₖ (1 : Matrix Z Z ℂ))).submatrix (Equiv.prodAssoc Λ Y Z).symm (Equiv.prodAssoc Λ Y Z).symm := by
  ext ⟨l, y, z⟩ ⟨l', y', z'⟩
  simp only [rightCutOp, Matrix.of_apply, Matrix.submatrix_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Equiv.prodAssoc_symm_apply, Equiv.prodAssoc_apply, Finset.sum_mul,
    mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul]
  refine Finset.sum_congr rfl fun y₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true]
  rw [Finset.sum_eq_single y₁]
  · simp only [ite_true, Finset.sum_ite_eq, Finset.mem_univ]
  · intro y₂ _ hy
    simp only [hy, ite_false, Finset.sum_const_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **Carrying through a passage is multiplicative.** -/
theorem rightCutOp_mul (P : RefPassage Λ Y ℂ) (D D' : Matrix (Λ × Z) (Λ × Z) ℂ) :
    rightCutOp P D * rightCutOp P D' = rightCutOp P (D * D') := by
  rw [rightCutOp_eq_mul, rightCutOp_eq_mul, rightCutOp_eq_mul, Matrix.submatrix_mul_equiv]
  have hc : (P.c ⊗ₖ (1 : Matrix Z Z ℂ)) * (P.cinv ⊗ₖ (1 : Matrix Z Z ℂ)) = 1 := by
    rw [← Matrix.mul_kronecker_mul, P.c_cinv, Matrix.one_mul, Matrix.one_kronecker_one]
  have hD : (((1 : Matrix Y Y ℂ) ⊗ₖ D).submatrix (Equiv.prodAssoc Y Λ Z) (Equiv.prodAssoc Y Λ Z)) *
      (((1 : Matrix Y Y ℂ) ⊗ₖ D').submatrix (Equiv.prodAssoc Y Λ Z) (Equiv.prodAssoc Y Λ Z)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ (D * D')).submatrix (Equiv.prodAssoc Y Λ Z) (Equiv.prodAssoc Y Λ Z) := by
    rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  congr 1
  calc _ = (P.cinv ⊗ₖ (1 : Matrix Z Z ℂ)) *
        (((1 : Matrix Y Y ℂ) ⊗ₖ D).submatrix (Equiv.prodAssoc Y Λ Z) (Equiv.prodAssoc Y Λ Z)) *
        ((P.c ⊗ₖ (1 : Matrix Z Z ℂ)) * (P.cinv ⊗ₖ (1 : Matrix Z Z ℂ))) *
        (((1 : Matrix Y Y ℂ) ⊗ₖ D').submatrix (Equiv.prodAssoc Y Λ Z) (Equiv.prodAssoc Y Λ Z)) *
        (P.c ⊗ₖ (1 : Matrix Z Z ℂ)) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hc, Matrix.mul_one, Matrix.mul_assoc _ _ (((1 : Matrix Y Y ℂ) ⊗ₖ D').submatrix _ _), hD]

/-- **Carrying through a passage is additive.** -/
theorem rightCutOp_sum (P : RefPassage Λ Y ℂ) {ι : Type} [Fintype ι] (D : ι → Matrix (Λ × Z) (Λ × Z) ℂ) :
    rightCutOp P (∑ i, D i) = ∑ i, rightCutOp P (D i) := by
  let F : Matrix (Λ × Z) (Λ × Z) ℂ →+ Matrix (Λ × (Y × Z)) (Λ × (Y × Z)) ℂ :=
    { toFun := rightCutOp P
      map_zero' := by
        ext p q
        simp [rightCutOp]
      map_add' := fun D D' => by
        ext p q
        simp only [rightCutOp, Matrix.of_apply, Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib] }
  exact map_sum F D Finset.univ

end Generic


variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

private theorem unitValC_zero'' {u v : List (Fin R.letters)} : R.unitValC laws (0 : R.OMap u v) = 0 := by
  ext p q
  simp [unitValC, atUnit]

/-- **Opened maps composing as the blocks have values composing as the blocks**: from
`A_i ≫ A_k = [i = k] A_i` on the word category, `A_k A_i = [i = k] A_i` at the unit. -/
theorem matLaws_of_blocks {u : List (Fin R.letters)} {ι : Type} [DecidableEq ι] (A : ι → R.OMap u u)
    (hA : ∀ i, R.OBimod laws (A i))
    (hblk : ∀ i k, wordRd laws (A i) ≫ wordRd laws (A k) = if i = k then wordRd laws (A i) else 0) (i k : ι) :
    R.unitValC laws (A k) * R.unitValC laws (A i) = if i = k then R.unitValC laws (A i) else 0 := by
  have hc : ocomp laws (A k) (A i) = if i = k then A i else 0 := by
    by_cases h : i = k
    · simp only [h, ite_true]
      subst h
      refine wordRd_injective laws (obimod_ocomp (hA i) (hA i)) (hA i) ?_
      rw [wordRd_ocomp laws (hA i) (hA i), hblk]
      simp only [ite_true]
    · simp only [h, ite_false]
      refine wordRd_injective laws (obimod_ocomp (hA k) (hA i)) obimod_zero ?_
      rw [wordRd_ocomp laws (hA i) (hA k), hblk, wordRd_zero']
      simp only [h, ite_false]
  rw [← unitValC_ocomp_eq, hc]
  by_cases h : i = k
  · simp only [h, ite_true]
  · simp only [h, ite_false, unitValC_zero'']

namespace RecordVacua

variable {X : RecordVacua laws} {d : Fin R.letters} {B : X.BlockLetterActs d}

/-- **The left turned action beside the cut unit is the action of the cut unit through the scaled turned action**
(Lemma 15.17): `λ⁻¹ ≫ (u_k ▷ d) ≫ ξ G` for `G` the left action of the host on `d`. -/
theorem wordRd_stateActO_turnedSideR (hX : X.RecordLaws) (hB : B.Obimod) (ξ : L.K) (v : X.V) (k : X.ι v)
    (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d])
    (hu : R.OBimod laws (X.unit v)) (hq : R.OBimod laws (X.Q v k)) :
    wordRd laws (stateActO laws (ocomp laws (X.Q v k) (X.unit v)) (X.turnedSideR B ξ v k hH)) =
      copyStateAct (wordRd laws (ξ • X.turnedSideRU B v hH)) (X.rU v ≫ X.rQ v k) := by
  have hc : R.OBimod laws (ocomp laws (X.Q v k) (X.unit v)) := obimod_ocomp hq hu
  have hQc := cutUnit_fixed hX v k hu hq
  have e : stateActO laws (ocomp laws (X.Q v k) (X.unit v)) (X.turnedSideR B ξ v k hH) =
      stateActO laws (ocomp laws (X.Q v k) (X.unit v)) (ξ • X.turnedSideRU B v hH) := by
    unfold turnedSideR stateActO
    rw [ocomp_smul_left, ocomp_smul_left, ← ocomp_assoc,
      otensor_ocomp_obimod laws _ _ _ _ hc (obimod_oid laws [d]), hQc, ocomp_oid_right]
  rw [e, ← wordRd_stateActO hc (obimod_smul ξ (obimod_turnedSideRU (B := B) hB v hH)), wordRd_ocomp laws hu hq]
  rfl

/-- **The right turned action beside the cut unit is the action of the cut unit through the scaled turned action**
(Lemma 15.17): `ρ⁻¹ ≫ (dᵛ ◁ u_k) ≫ ξ G'` for `G'` the right action of the host on `dᵛ`. -/
theorem wordRd_stateActRO_turnedSideL (hX : X.RecordLaws) (hB : B.Obimod) (ξ : L.K) (v : X.V) (k : X.ι v)
    (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d])
    (hu : R.OBimod laws (X.unit v)) (hq : R.OBimod laws (X.Q v k)) :
    wordRd laws (stateActRO laws (ocomp laws (X.Q v k) (X.unit v)) (X.turnedSideL B ξ v k hH)) =
      (ρ_ (⟨[R.dual d]⟩ : WordCat laws)).inv ≫ ((⟨[R.dual d]⟩ : WordCat laws) ◁ (X.rU v ≫ X.rQ v k)) ≫
        wordRd laws (ξ • X.turnedSideLU B v hH) := by
  have hc : R.OBimod laws (ocomp laws (X.Q v k) (X.unit v)) := obimod_ocomp hq hu
  have hQc := cutUnit_fixed hX v k hu hq
  have e : stateActRO laws (ocomp laws (X.Q v k) (X.unit v)) (X.turnedSideL B ξ v k hH) =
      stateActRO laws (ocomp laws (X.Q v k) (X.unit v)) (ξ • X.turnedSideLU B v hH) := by
    unfold turnedSideL stateActRO
    rw [ocomp_smul_left, ocomp_smul_left, ← ocomp_assoc,
      otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) hq, hQc, ocomp_oid_right]
  rw [e, ← wordRd_stateActRO hc (obimod_smul ξ (obimod_turnedSideLU (B := B) hB v hH)), wordRd_ocomp laws hu hq]

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
