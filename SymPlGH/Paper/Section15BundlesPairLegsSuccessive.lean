module

public import SymPlGH.Paper.Section15BundlesPairLegsNatural
public import SymPlGH.Paper.Section15StepsBundlesCodeYB
public import SymPlGH.Paper.Section15StepsBundlesCoarseCrossYBAssembly

/-!
# Section 15.11, Lemma 15.57: the bundle passes the coarse numbers and then a string, successively

By the Yang–Baxter relation of the coarse numbers with the bundle and the string (`bundleLonger_yb`), the passage
`((1 ⊗ τ_X)(c ⊗ 1))^* (R̲_{X,T} ⊗ 1)(1 ⊗ c)` of the bundle through the coarse numbers and then the string
(`bundlePairLegsPass`) is the successive passage `(1 ⊗ R̲_{X,T})(τ_X^* ⊗ 1)`: the bundle passes the coarse numbers
by `τ_X^*` and then the string by `R̲_{X,T}` (`bundlePairLegsPass_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid


section Generic

variable {Xc Yc Uc : Type} [Fintype Xc] [DecidableEq Xc] [Fintype Yc] [DecidableEq Yc] [Fintype Uc] [DecidableEq Uc]

/-- **The successive passage of a code through two carriers** is the passage through the first followed by the
passage through the second: `(1 ⊗ B)(A ⊗ 1)`, regrouped. -/
theorem successiveCarrierPassage_eq_kron (A : Matrix (Xc × Uc) (Uc × Xc) ℂ) (Bm : Matrix (Yc × Uc) (Uc × Yc) ℂ) :
    successiveCarrierPassage A Bm =
      (((1 : Matrix Xc Xc ℂ) ⊗ₖ Bm) * (A ⊗ₖ (1 : Matrix Yc Yc ℂ)).submatrix (Equiv.prodAssoc Xc Uc Yc).symm id).submatrix
        (Equiv.prodAssoc Xc Yc Uc) (Equiv.prodAssoc Uc Xc Yc).symm := by
  ext ⟨⟨x, y⟩, u⟩ ⟨u', ⟨x', y'⟩⟩
  simp only [successiveCarrierPassage, successiveCablePassage, passageBlock, Matrix.conjTranspose_apply,
    Matrix.mul_apply, submatrix_apply, kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
    Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, id, star_sum, star_mul', star_star]
  simp [ite_mul, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq', mul_comm]

end Generic

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} {hpc : IsPlace M bundleSort pc}
  (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
    (d := d) hpc)

/-- **The bundle passes the coarse numbers and then a string of legs, successively** (Lemma 15.57):
`bundlePairLegsPass = (1 ⊗ R̲_{X,T})(τ_X^* ⊗ 1)`. -/
theorem bundlePairLegsPass_eq (T : List Bool) :
    bundlePairLegsPass M xfer roots conj keep positive d B T =
      (((1 : Matrix ((shoreFamily M).Tup bundleSort) ((shoreFamily M).Tup bundleSort) ℂ) ⊗ₖ
          bundlePassB M xfer roots conj keep positive d B T) *
        ((bundleTauPair M xfer roots conj keep positive d B)ᴴ ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)).submatrix
          (Equiv.prodAssoc ((shoreFamily M).Tup bundleSort) B.L (strType q T)).symm id).submatrix
        (Equiv.prodAssoc ((shoreFamily M).Tup bundleSort) (strType q T) B.L)
        (Equiv.prodAssoc B.L ((shoreFamily M).Tup bundleSort) (strType q T)).symm := by
  set O := (shoreFamily M).Tup bundleSort
  set L := B.L
  set Rb := bundlePassB M xfer roots conj keep positive d B T
  set c := (shoreFamily M).framePassage ((shoreKindCharts M).strCarrier T) bundleSort
  set τ := bundleTauPair M xfer roots conj keep positive d B
  have hM := shoreFamily_mixedLiteral (M := M)
  have hm : ∀ z x y : O, (shoreFamily M).frameMul bundleSort z (x, y) = if x = z ∧ y = z then 1 else 0 :=
    fun z x y => frameMul_bundleSort hM z x y
  have hyb := bundleLonger_yb M xfer roots conj keep positive d B bundleSort hm T
  have hτ := longer_tau_unitary M xfer roots conj keep positive d bundleSort bundleSort
    ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) hpc B.X B.hk B.i B.hi B.hii
  have hc := framePassage_unitary (F := shoreFamily M) (w := bundleSort) ((shoreKindCharts M).strCarrier T)
  set Target := (((1 : Matrix O O ℂ) ⊗ₖ Rb) *
        (τᴴ ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)).submatrix (Equiv.prodAssoc O L (strType q T)).symm id).submatrix
        (Equiv.prodAssoc O (strType q T) L) (Equiv.prodAssoc L O (strType q T)).symm
  set Qs := ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ τ) *
    (c ⊗ₖ (1 : Matrix L L ℂ)).submatrix (Equiv.prodAssoc (strType q T) O L).symm id
  set Rs := (Rb ⊗ₖ (1 : Matrix O O ℂ)).submatrix (Equiv.prodAssoc (strType q T) L O).symm
      (Equiv.prodAssoc L (strType q T) O).symm * ((1 : Matrix L L ℂ) ⊗ₖ c)
  have hQ : Qsᴴ * Qs = 1 := by
    simp only [Qs, conjTranspose_mul, conjTranspose_submatrix, conjTranspose_kronecker, conjTranspose_one]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ τᴴ),
      ← mul_kronecker_mul, Matrix.one_mul, hτ.2, one_kronecker_one, Matrix.one_mul, Matrix.submatrix_mul_equiv,
      ← mul_kronecker_mul, hc.2, Matrix.one_mul, one_kronecker_one, Matrix.submatrix_id_id]
  have hC : (c ⊗ₖ (1 : Matrix L L ℂ)).submatrix (Equiv.prodAssoc (strType q T) O L).symm id =
      ((c ⊗ₖ (1 : Matrix L L ℂ)).submatrix (Equiv.prodAssoc (strType q T) O L).symm
        (Equiv.prodAssoc O (strType q T) L).symm).submatrix id (Equiv.prodAssoc O (strType q T) L) := by
    rw [Matrix.submatrix_submatrix]; simp
  have hyb' : ((Rb ⊗ₖ (1 : Matrix O O ℂ)) *
        ((1 : Matrix L L ℂ) ⊗ₖ c).submatrix (Equiv.prodAssoc L (strType q T) O) (Equiv.prodAssoc L O (strType q T)) *
        (τ ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ))).submatrix
        (Equiv.prodAssoc (strType q T) L O).symm (Equiv.prodAssoc O L (strType q T)).symm =
      ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ τ) *
        (c ⊗ₖ (1 : Matrix L L ℂ)).submatrix (Equiv.prodAssoc (strType q T) O L).symm
          (Equiv.prodAssoc O (strType q T) L).symm *
        ((1 : Matrix O O ℂ) ⊗ₖ Rb) := hyb
  have hRs : Rs = (((Rb ⊗ₖ (1 : Matrix O O ℂ)) *
        ((1 : Matrix L L ℂ) ⊗ₖ c).submatrix (Equiv.prodAssoc L (strType q T) O)
          (Equiv.prodAssoc L O (strType q T))).submatrix (Equiv.prodAssoc (strType q T) L O).symm id).submatrix id
        (Equiv.prodAssoc L O (strType q T)).symm := by
    simp only [Rs, Matrix.submatrix_submatrix]
    rw [← Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodAssoc L (strType q T) O).symm]
    simp [Matrix.submatrix_submatrix, Function.comp_def]
    rfl
  have key : Qs * Target = Rs := by
    simp only [Qs, Target, Rs]
    rw [hC, Matrix.mul_assoc, Matrix.submatrix_mul_equiv, mul_submatrix_id_right, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc]
    rw [← hyb', Matrix.submatrix_mul_equiv, Matrix.mul_assoc _ (τ ⊗ₖ _), ← mul_kronecker_mul, hτ.1, Matrix.one_mul,
      one_kronecker_one, Matrix.mul_one]
    exact hRs.symm
  calc bundlePairLegsPass M xfer roots conj keep positive d B T = Qsᴴ * Rs := rfl
    _ = Qsᴴ * (Qs * Target) := by rw [key]
    _ = Target := by rw [← Matrix.mul_assoc, hQ, Matrix.one_mul]

/-- **The bundle passing the coarse numbers and then a string is the successive passage** of the inverse passage of
the coarse codes through the bundle and the passage `R̲_{X,T}` (Lemma 15.57). -/
theorem bundlePairLegsPass_successive (T : List Bool) :
    bundlePairLegsPass M xfer roots conj keep positive d B T =
      successiveCarrierPassage
        ((shoreFamily M).framePassage (bundleCodeCarrier M xfer roots conj keep positive d B) bundleSort)ᴴ
        (bundlePassB M xfer roots conj keep positive d B T) := by
  rw [bundlePairLegsPass_eq, successiveCarrierPassage_eq_kron, ← bundleTau_eq_framePassage M xfer roots conj keep positive d B bundleSort]

end SymPlGH.Paper.Section15Steps
