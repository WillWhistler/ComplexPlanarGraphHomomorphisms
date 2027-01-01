module

public import SymPlGH.Paper.Section15PiecesLiftEmptyWord
public import SymPlGH.Paper.Section15BundlesJuxtWordMap
public import SymPlGH.Paper.Section15StepsSymmetryBWire
public import SymPlGH.Paper.Section15CutsGradeCornerPaired
public import SymPlGH.Paper.Section15CutsTwoLetterEmbedding
public import SymPlGH.Paper.Section15BundlesObjectsOfProjections
public import SymPlGH.Paper.Section15StepsBundlesProductPass
public import SymPlGH.Paper.Section15BundlesWithProductsLaws
public import SymPlGH.Paper.Section15StepsLiftsAnchorBraid
public import SymPlGH.Paper.Section15StepsLiftsEncoding
public import SymPlGH.Paper.Section15StepsLiftsPaddingsRealisable
public import SymPlGH.Paper.Section15GradeZeroKeeps
public import SymPlGH.Paper.Section15LiftedMapsRealisable
public import SymPlGH.Paper.Section15StepsBundlesPairNatural
public import SymPlGH.Paper.Section15CutsFiniteTestFactor

/-!
# Maps of the lifts beside the identity of `𝒩`, from the maps of the bundles

A map `T` between the coordinates of two words of bundles is a **map of the bundles of words** (`IsWordBundleMap`)
when it is realisable at the words as wires up to a nonzero factor, is a map of the carriers of the joint family,
and is passed by the bundle of every object of grade zero. Then `1_𝒩 ⊗ T` is a map of the lifts
(`isWordLiftMap_one_kron_of_bundle`). The maps of the bundles of words are closed under composition (`IsWordBundleMap.comp`).

The lift `f̲` of a map `f` of `𝔉₀` between two bundles is a map of the bundles of the one-letter words
(`isWordBundleMap_bundleLift`): it is realisable at the normalized charts up to the factor `√(ν_X ν_{X′})`
(`bundleWC_realisable_lift`), it is a map of the carriers (Lemma 15.57) and the passage of every bundle through it is
natural (Lemma 15.57).

Paper: Lemmas 15.57, 15.67, 15.71 and 15.75; rule (L2).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Codes
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid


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
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (hper : 2 < period)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "LO" => LiftObj M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "WL" => wordL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "LL" => liftL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "WC" => liftWordCarrier M xfer roots conj keep positive d lxfer hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "WW" => wordWC M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "WX" => wordCross M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "WA" => wordAppend M xfer roots conj keep positive d hpc

/-! ### Maps of the bundles of words -/

section WordBundleMaps

theorem carrierHom_smul {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {V : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Carrier X}
    {V' : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Carrier Y} {T : Matrix Y X ℂ}
    (h : FrobCodeFamily.Carrier.Hom V V' T) (c : ℂ) : FrobCodeFamily.Carrier.Hom V V' (c • T) := by
  intro s a b
  rw [Matrix.mul_smul, Matrix.smul_mul, h s a b]

/-- A map of words beside a bundle `Z` on the left: `1_Z ⊗ T`, from `Z U` to `Z U′`. -/
def wordBeside (Z : LO) {U U' : List LO} (T : Matrix (WL U') (WL U) ℂ) : Matrix (WL ([Z] ++ U')) (WL ([Z] ++ U)) ℂ :=
  (1 : Matrix Z.L Z.L ℂ) ⊗ₖ T

/-- **A map of the bundles of words** `U → U′`: realisable at the words as wires up to a nonzero factor, a map of the
carriers of the joint family, and passed by the bundle of every object `Z` of grade zero,
`c_{U′,Z} (T ⊗ 1) = (1 ⊗ T) c_{U,Z}`. -/
def IsWordBundleMap {U U' : List LO} (T : Matrix (WL U') (WL U) ℂ) : Prop :=
  (∃ c : ℂ, c ≠ 0 ∧ (WW U).Realisable (WW U') (c • T)) ∧
    FrobCodeFamily.Carrier.Hom (WC U) (WC U') T ∧
    ∀ Z : LO, (WX U' [Z]).submatrix (WA [Z] U') (WA U' [Z]) *
        (T ⊗ₖ (1 : Matrix (WL [Z]) (WL [Z]) ℂ)).submatrix (WA U' [Z]) (WA U [Z]) =
      wordBeside M xfer roots conj keep positive d hpc Z T * (WX U [Z]).submatrix (WA [Z] U) (WA U [Z])

variable {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords} {k : ℕ}
  (R : Cs.FrameResolution k)

/-- **A map of the bundles of words beside the identity of `𝒩` is a map of the lifts.** -/
theorem isWordLiftMap_one_kron_of_bundle {U U' : List LO} {T : Matrix (WL U') (WL U) ℂ}
    (hT : IsWordBundleMap M xfer roots conj keep positive d lxfer hpc T) :
    IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ T) := by
  obtain ⟨⟨c, hc, hR⟩, hhom, hpass⟩ := hT
  refine ⟨Or.inr ?_, fun z => ?_, fun w => ?_, fun Z => ?_⟩
  · have h := liftNumberingRealisable_one_kron_hom M xfer roots conj keep positive d lxfer hpc hper R
      (carrierHom_smul M xfer roots conj keep positive d lxfer hpc hhom c) hR
    have h' := liftNumberingRealisable_smul M xfer roots conj keep positive d lxfer hpc hper R h (inv_ne_zero hc)
    rwa [Matrix.kronecker_smul, smul_smul, inv_mul_cancel₀ hc, one_smul] at h'
  · exact one_kron_leftMulR_comm M xfer roots conj keep positive d lxfer hpc R T z
  · exact one_kron_hom_numberedRightAct M xfer roots conj keep positive d lxfer hpc R hhom w
  · rw [liftWordProd_one_kron_one, liftWordProd_single_left_one_kron, liftWordCross_eq, liftWordCross_eq,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    exact congrArg (fun A => (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ A) (hpass Z)

/-- **Composites of maps of the bundles of words.** -/
theorem IsWordBundleMap.comp {U U' U'' : List LO} {T : Matrix (WL U') (WL U) ℂ} {T' : Matrix (WL U'') (WL U') ℂ}
    (hT : IsWordBundleMap M xfer roots conj keep positive d lxfer hpc T)
    (hT' : IsWordBundleMap M xfer roots conj keep positive d lxfer hpc T') :
    IsWordBundleMap M xfer roots conj keep positive d lxfer hpc (T' * T) := by
  obtain ⟨⟨c, hc, hR⟩, hhom, hpass⟩ := hT
  obtain ⟨⟨c', hc', hR'⟩, hhom', hpass'⟩ := hT'
  refine ⟨⟨c' * c, mul_ne_zero hc' hc, ?_⟩, frobHom_comp hhom hhom', fun Z => ?_⟩
  · have h := hR.comp hR'
    rwa [Matrix.smul_mul, Matrix.mul_smul, smul_smul] at h
  · have e1 : ((T' * T) ⊗ₖ (1 : Matrix (WL [Z]) (WL [Z]) ℂ)).submatrix (WA U'' [Z]) (WA U [Z]) =
        (T' ⊗ₖ (1 : Matrix (WL [Z]) (WL [Z]) ℂ)).submatrix (WA U'' [Z]) (WA U' [Z]) *
          (T ⊗ₖ (1 : Matrix (WL [Z]) (WL [Z]) ℂ)).submatrix (WA U' [Z]) (WA U [Z]) := by
      rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    have e2 : wordBeside M xfer roots conj keep positive d hpc Z (T' * T) =
        wordBeside M xfer roots conj keep positive d hpc Z T' * wordBeside M xfer roots conj keep positive d hpc Z T := by
      unfold wordBeside
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
    rw [e1, e2, ← Matrix.mul_assoc, hpass' Z, Matrix.mul_assoc, hpass Z, Matrix.mul_assoc]

end WordBundleMaps

/-! ### The lifts of the maps of `𝔉₀` between two bundles -/

section BundleLifts

theorem strType_nil_eq (x y : strType q []) : (x = y) = True := eq_true rfl

theorem gen_wordL_nil_eq (x y : WL []) : (x = y) = True := eq_true rfl

theorem wordAppend_single_left (B : LO) (V : List LO) (p : WL ([B] ++ V)) : WA [B] V p = ((p.1, ()), p.2) := rfl

/-- **The lift of a map of `𝔉₀` is realisable at the normalized charts**, up to the factor `√(ν_X ν_{X′})`: read in
the normalized realisations `ν^{-1/2} ρ` it is the realised lift `ρ′ f̲ ρ^*` (Lemma 15.67; rule (L2)). -/
theorem bundleWC_realisable_lift {B B' : LO} {f : Matrix B'.X.Xo B.X.Xo ℂ} (hf : F0Map B.X B'.X f)
    (fl : Matrix B'.L B.L ℂ) (hfl : IsLiftOf B.base B'.base f fl) :
    (bundleWC M B).Realisable (bundleWC M B')
      ((((Real.sqrt (bundleNu M B) : ℝ) : ℂ) * ((Real.sqrt (bundleNu M B') : ℝ) : ℂ)) • fl) := by
  have h := liftedMap_realised_realisable M xfer roots conj keep d positive bundleSort hpc B.X B'.X B.base B'.base
    hf fl hfl
  have hb := h.bank (bundleAmb_fits M (wordLen B.X.word)) (bundleAmb_fits M (wordLen B'.X.word))
  have hs := sqrtNu_ne M B
  have hs' := sqrtNu_ne M B'
  have key : bundleNormReal M B' * ((((Real.sqrt (bundleNu M B) : ℝ) : ℂ) * ((Real.sqrt (bundleNu M B') : ℝ) : ℂ)) • fl) *
      (bundleNormReal M B)ᴴ = bundleRho M B' * fl * (bundleRho M B)ᴴ := by
    unfold bundleNormReal
    rw [Matrix.conjTranspose_smul, star_sqrtNu_inv]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    convert one_smul ℂ _ using 2
    field_simp
  apply bank_of_sandwich
  rw [key]
  exact hb

/-- **The lift of a map of `𝔉₀` between two bundles is a map of the bundles of the one-letter words.** -/
theorem isWordBundleMap_bundleLift {B B' : LO} {f : Matrix B'.X.Xo B.X.Xo ℂ} (hf : F0Map B.X B'.X f)
    (fl : Matrix B'.L B.L ℂ) (hfl : IsLiftOf B.base B'.base f fl) :
    IsWordBundleMap M xfer roots conj keep positive d lxfer hpc (U := [B]) (U' := [B'])
      (fl ⊗ₖ (1 : Matrix (WL []) (WL []) ℂ)) := by
  refine ⟨⟨_, mul_ne_zero (sqrtNu_ne M B) (sqrtNu_ne M B'), ?_⟩, ?_, fun Z => ?_⟩
  · rw [← Matrix.smul_kronecker]
    exact (bundleWC_realisable_lift M xfer roots conj keep positive d hpc hf fl hfl).tensor
      (wordWC_wire M xfer roots conj keep positive d hpc [])
  · exact frobHom_tensor (bundleJointCarrier_hom lxfer (partCFamily M xfer roots conj keep positive d hpc) hf fl hfl)
      (frobHom_one _)
  · have hn : bundleCross M xfer roots conj keep positive d B' Z * (fl ⊗ₖ (1 : Matrix Z.L Z.L ℂ)) =
        ((1 : Matrix Z.L Z.L ℂ) ⊗ₖ fl) * bundleCross M xfer roots conj keep positive d B Z :=
      bundleCross_natural M xfer roots conj keep positive d B Z B' lxfer hf fl hfl
    unfold wordBeside
    rw [wordCross_single_eq, wordCross_single_eq]
    generalize bundleCross M xfer roots conj keep positive d B' Z = X at hn ⊢
    generalize bundleCross M xfer roots conj keep positive d B Z = Y at hn ⊢
    ext ⟨z, b', ⟨⟩⟩ ⟨b, z', ⟨⟩⟩
    have e := congrFun (congrFun hn (z, b')) (b, z')
    simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type] at e
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Fintype.sum_prod_type, wordAppend_cons_apply, wordAppend_nil_apply, wordAppend_single_apply, sum_wordL_cons,
      sum_wordL_nil, Equiv.prodAssoc_symm_apply, sum_strType_nil, strType_nil_eq, ite_true,
      mul_one, one_mul] at e ⊢
    simp only [wordAppend_single_left, gen_wordL_nil_eq, ite_true, mul_one, sum_wordL_nil]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq] at e
    refine Eq.trans ?_ (e.trans ?_)
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [Fintype.sum_eq_single z' fun y hy => by rw [ite_eq_right_iff.mpr fun h => absurd (congrArg Prod.fst h) hy,
        mul_zero, mul_zero]]
      rw [if_pos rfl, mul_one]
    · calc _ = ∑ x : B.L, fl b' x * Y (z, x) (b, z') := by
            rw [Fintype.sum_eq_single z fun y hy => Finset.sum_eq_zero fun _ _ =>
              ite_eq_right_iff.mpr fun h => absurd h.symm hy]
            simp only [eq_self_iff_true, ite_true]
        _ = _ := by
            rw [Fintype.sum_eq_single z fun y hy => Finset.sum_eq_zero fun _ _ => by
              rw [ite_eq_right_iff.mpr fun h => absurd h.symm hy, zero_mul, zero_mul]]
            simp only [eq_self_iff_true, ite_true, one_mul]
            exact ((Fintype.sum_prod_type (fun p : B.L × strType q [] => fl b' p.1 * Y (z, p.1) (b, z'))).trans
              (Finset.sum_congr rfl fun x _ => sum_strType_nil _)).symm

    done

end BundleLifts

/-! ### Columns out of the empty word -/

section Columns

/-- **A vector of a bundle passed by `Z̲` is passed by `Z̲` as a map from the empty word**: if
`R̲_{B,Z} (v ⊗ y) = y ⊗ v` for every `y`, then `c_{[B],Z} (v ⊗ 1) = (1 ⊗ v) c_{∅,Z}`. -/
theorem singleCol_passed (B Z : LO) (v : B.L → ℂ)
    (hv : ∀ y : Z.L → ℂ, bundleCross M xfer roots conj keep positive d B Z *ᵥ (fun q => v q.1 * y q.2) =
      fun q => y q.1 * v q.2) :
    (WX [B] [Z]).submatrix (WA [Z] [B]) (WA [B] [Z]) *
        (singleCol M xfer roots conj keep positive d hpc B v ⊗ₖ (1 : Matrix (WL [Z]) (WL [Z]) ℂ)).submatrix
          (WA [B] [Z]) (WA [] [Z]) =
      wordBeside M xfer roots conj keep positive d hpc Z (singleCol M xfer roots conj keep positive d hpc B v) *
        (WX [] [Z]).submatrix (WA [Z] []) (WA [] [Z]) := by
  rw [wordCross_single_eq]
  unfold wordBeside
  generalize bundleCross M xfer roots conj keep positive d B Z = X at hv ⊢
  ext ⟨z, b, ⟨⟩⟩ ⟨z', ⟨⟩⟩
  have e := congrFun (hv (Pi.single z' 1)) (z, b)
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e
  have hL : ∀ F : WL ([B] ++ [Z]) → ℂ, ∑ w, F w = ∑ b' : B.L, ∑ z'' : Z.L, F (show WL ([B] ++ [Z]) from (b', z'', ())) :=
      fun F => by
    change ∑ w : B.L × (Z.L × Unit), F w = _
    simp only [Fintype.sum_prod_type, Fintype.sum_unique]
  have hR : ∀ F : WL ([Z] ++ []) → ℂ, ∑ w, F w = ∑ z'' : Z.L, F (show WL ([Z] ++ []) from (z'', ())) := fun F => by
    change ∑ w : Z.L × Unit, F w = _
    simp only [Fintype.sum_prod_type, Fintype.sum_unique]
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [Fintype.sum_prod_type, sum_strType_nil, sum_wordL_nil]
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, singleCol, Matrix.of_apply,
    wordAppend_single_left, Equiv.prodAssoc_symm_apply]
  simp only [wordAppend_nil_apply, ite_true, mul_one, wordCross, Matrix.of_apply, Prod.mk.injEq, and_true]
  refine (Finset.sum_congr rfl fun x _ => ?_).trans (e.trans ?_)
  · rw [Fintype.sum_eq_single z' fun y hy => by
      rw [ite_eq_right_iff.mpr fun h => absurd (congrArg Prod.fst h) hy, mul_zero, mul_zero]]
    simp
  · rw [Fintype.sum_eq_single z fun y hy => Finset.sum_eq_zero fun _ _ => by
      rw [ite_eq_right_iff.mpr fun h => absurd h.symm hy, zero_mul, zero_mul]]
    erw [sum_wordL_nil]
    by_cases hz : z = z'
    · subst hz; simp
    · rw [ite_eq_right_iff.mpr fun h => absurd h hz, ite_eq_right_iff.mpr fun h => absurd (congrArg Prod.fst h) hz]
      simp

end Columns

/-! ### Products of maps beside the identity of `𝒩` -/

section Products

/-- **The product of two maps of words**, `T₁ ⊗ T₂` read on the concatenations. -/
def wordTensor {U₁ U₁' U₂ U₂' : List LO} (T₁ : Matrix (WL U₁') (WL U₁) ℂ) (T₂ : Matrix (WL U₂') (WL U₂) ℂ) :
    Matrix (WL (U₁' ++ U₂')) (WL (U₁ ++ U₂)) ℂ :=
  (T₁ ⊗ₖ T₂).submatrix (WA U₁' U₂') (WA U₁ U₂)

variable {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords} {k : ℕ}
  (R : Cs.FrameResolution k)

/-- **The product over `𝒩` of two maps beside the identity of `𝒩`** is the product of the maps beside it. -/
theorem liftWordProd_one_kron_both {U₁ U₁' U₂ U₂' : List LO} (T₁ : Matrix (WL U₁') (WL U₁) ℂ)
    (T₂ : Matrix (WL U₂') (WL U₂) ℂ) :
    liftWordProd M xfer roots conj keep positive d lxfer hpc R ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ T₁)
        ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ T₂) =
      (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ wordTensor M xfer roots conj keep positive d hpc T₁ T₂ := by
  unfold liftWordProd
  rw [carriedPast_eq_passOver, passOver_one_kron_of (R.carrierPass_unitary _).1]
  ext ⟨a, x'⟩ ⟨b, x⟩
  simp only [wordTensor, liftAppend, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id,
    Equiv.prodAssoc_symm_apply, Fintype.sum_prod_type]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Prod.mk.injEq, ite_and, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  split_ifs <;> simp_all

/-- **The Gram of a product of maps of words** is the product of the Grams. -/
theorem wordTensor_gram {U₁ U₁' U₂ U₂' : List LO} (T₁ : Matrix (WL U₁') (WL U₁) ℂ)
    (T₂ : Matrix (WL U₂') (WL U₂) ℂ) {r₁ r₂ : ℂ} (h₁ : T₁ᴴ * T₁ = r₁ • 1) (h₂ : T₂ᴴ * T₂ = r₂ • 1) :
    (wordTensor M xfer roots conj keep positive d hpc T₁ T₂)ᴴ * wordTensor M xfer roots conj keep positive d hpc T₁ T₂ =
      (r₁ * r₂) • 1 := by
  unfold wordTensor
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, h₁, h₂, Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.one_kronecker_one,
    smul_smul]
  ext x y
  simp [Matrix.submatrix_apply, Matrix.one_apply]

include conj keep in
/-- **The product of two maps of the lifts beside the identity of `𝒩` is one.** -/
theorem isWordLiftMap_one_kron_wordTensor {U₁ U₁' U₂ U₂' : List LO} {T₁ : Matrix (WL U₁') (WL U₁) ℂ}
    {T₂ : Matrix (WL U₂') (WL U₂) ℂ}
    (h₁ : IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ T₁))
    (h₂ : IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ T₂)) :
    IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ wordTensor M xfer roots conj keep positive d hpc T₁ T₂) := by
  rw [← liftWordProd_one_kron_both]
  exact isWordLiftMap_liftWordProd M xfer roots conj keep positive d lxfer hpc hper R h₁ h₂

/-- **Composites of maps of the lifts beside the identity of `𝒩`.** -/
theorem isWordLiftMap_one_kron_mul {U U' U'' : List LO} {T : Matrix (WL U') (WL U) ℂ}
    {T' : Matrix (WL U'') (WL U') ℂ}
    (h : IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ T))
    (h' : IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ T')) :
    IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (T' * T)) := by
  have e : (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (T' * T) =
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ T') * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ T) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [e]
  exact isWordLiftMap_mul M xfer roots conj keep positive d lxfer hpc hper R h h'

end Products

/-! ### The identification of rule (L2) and the units, as maps of the bundles of words -/

section Pieces

include lxfer in
/-- **The identification `U` of rule (L2) is a map of the bundles of words** `[X ⊗ Y] → [X, Y]`. -/
theorem isWordBundleMap_juxt (B B' : LO) {U : Matrix (B.L × B'.L) (B.juxt B').L ℂ}
    (hU : IsProductLift B.base B'.base (B.juxt B').base (1 : Matrix (B.X.Xo × B'.X.Xo) (B.X.Xo × B'.X.Xo) ℂ) U) :
    IsWordBundleMap M xfer roots conj keep positive d lxfer hpc (juxtWordMap M xfer roots conj keep positive d hpc B B' U) :=
  ⟨juxtWordMap_realisable M xfer roots conj keep positive d lxfer hpc B B' hU,
    juxtWordMap_carrierHom M xfer roots conj keep positive d lxfer hpc B B' hU,
    fun Z => juxtWordMap_pass M xfer roots conj keep positive d lxfer hpc B B' hU Z⟩

/-- The identification of rule (L2) is an isometry. -/
theorem juxtWordMap_gram (B B' : LO) {U : Matrix (B.L × B'.L) (B.juxt B').L ℂ} (hU : Uᴴ * U = 1) :
    (juxtWordMap M xfer roots conj keep positive d hpc B B' U)ᴴ * juxtWordMap M xfer roots conj keep positive d hpc B B' U =
      (1 : ℂ) • 1 := by
  unfold juxtWordMap
  rw [one_smul, Matrix.conjTranspose_submatrix]
  erw [Matrix.submatrix_mul_equiv]
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hU, Matrix.conjTranspose_one, Matrix.one_mul,
    Matrix.one_kronecker_one]
  ext x y
  simp [Matrix.submatrix_apply, Matrix.one_apply]

include lxfer in
/-- **The unit of a bundle is a map of the bundles of words** from the empty word. -/
theorem isWordBundleMap_unitCol (B : LO) {u : Matrix B.X.Xo (unitBundle M xfer roots conj keep positive d hpc).X.Xo ℂ}
    (hu : F0Map (unitBundle M xfer roots conj keep positive d hpc).X B.X u)
    (fl : Matrix B.L (unitBundle M xfer roots conj keep positive d hpc).L ℂ)
    (hfl : IsLiftOf (unitBundle M xfer roots conj keep positive d hpc).base B.base u fl) :
    IsWordBundleMap M xfer roots conj keep positive d lxfer hpc (U := []) (U' := [B])
      (singleCol M xfer roots conj keep positive d hpc B (bundleUnitVecL M xfer roots conj keep positive d hpc B fl)) :=
  ⟨wordWC_nil_realisable_bundleUnitVecL M xfer roots conj keep positive d lxfer hpc B hu fl hfl,
    carrierHom_nil_bundleUnitVecL M xfer roots conj keep positive d lxfer hpc B hu fl hfl,
    fun Z => singleCol_passed M xfer roots conj keep positive d hpc B Z _
      (bundleUnit_passes M xfer roots conj keep positive d hpc lxfer B Z hu fl hfl).2.2⟩

end Pieces

/-! ### The generating wire -/

section Generating

set_option quotPrecheck false in
set_option hygiene false in
local notation "FPb" => fun T => Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc (padded T)

/-- **The letters of the generating wire** (Lemma 15.44(iii)): the bundles of the parts of grade zero of the strings
`F_b F_b`. -/
abbrev genBundle (b : Bool) : LO :=
  BundleData.ofObject (generatingLetter M d bundleSort pc (FPb) b)

include lxfer in
/-- **The lift of a map of `𝔉₀` isometric up to a factor** is a map of the bundles of the one-letter words with the
same Gram (rule (L2)). -/
theorem exists_wordBundleLift {B B' : LO} {f : Matrix B'.X.Xo B.X.Xo ℂ} (hf : F0Map B.X B'.X f) {r : ℂ}
    (hr : fᴴ * f = r • 1) :
    ∃ T : Matrix (WL [B']) (WL [B]) ℂ, IsWordBundleMap M xfer roots conj keep positive d lxfer hpc T ∧
      Tᴴ * T = r • 1 := by
  obtain ⟨fl, hfl⟩ := BundleData.lift_exists_of_smul M xfer roots conj keep positive d hpc
    ⟨1, one_ne_zero, by rwa [one_smul]⟩
  have hR := Corner.pair_hR M xfer roots conj keep positive
  have hC := Corner.pair_hC M xfer roots conj keep positive
  have hL2 := Corner.bothSides_rule_L2 M xfer roots conj keep positive d hR hC hpc B.base B'.base
  have hL2s := Corner.bothSides_rule_L2 M xfer roots conj keep positive d hR hC hpc B.base B.base
  have hiso := lift_isometry_factor hL2 hL2s hf hr hfl
  refine ⟨fl ⊗ₖ (1 : Matrix (WL []) (WL []) ℂ), isWordBundleMap_bundleLift M xfer roots conj keep positive d lxfer hpc
    hf fl hfl, ?_⟩
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hiso, Matrix.conjTranspose_one, Matrix.one_mul,
    Matrix.smul_kronecker, Matrix.one_kronecker_one]

variable {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords} {k : ℕ}
  (R : Cs.FrameResolution k)

/-- **An embedding into a word of the generating wire**: a map `T` from the coordinates of `U` to those of a word
`l` of letters of the generating wire, with `1 ⊗ T` a map of the lifts and `T^* T = r 1`, `r > 0`. -/
def HasGenEmb (U : List LO) : Prop :=
  ∃ (l : List Bool) (T : Matrix (WL (l.map (genBundle M xfer roots conj keep positive d hpc))) (WL U) ℂ) (r : ℝ),
    0 < r ∧ IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ T) ∧
      Tᴴ * T = (r : ℂ) • 1

/-- An embedding composed with a map of the lifts isometric up to a positive factor is an embedding. -/
theorem HasGenEmb.comp {U U' : List LO} {S : Matrix (WL U') (WL U) ℂ} {s : ℝ} (hs : 0 < s)
    (hS : IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ S))
    (hSS : Sᴴ * S = (s : ℂ) • 1) (h : HasGenEmb M xfer roots conj keep positive d lxfer hpc hper R U') :
    HasGenEmb M xfer roots conj keep positive d lxfer hpc hper R U := by
  obtain ⟨l, T, r, hr, hT, hTT⟩ := h
  refine ⟨l, T * S, r * s, mul_pos hr hs, isWordLiftMap_one_kron_mul M xfer roots conj keep positive d lxfer hpc hper R
    hS hT, ?_⟩
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Tᴴ, hTT, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_smul, hSS, smul_smul, Complex.ofReal_mul]

include conj keep in
/-- **Embeddings of two words give an embedding of the concatenation.** -/
theorem HasGenEmb.append {U V : List LO} (hU : HasGenEmb M xfer roots conj keep positive d lxfer hpc hper R U)
    (hV : HasGenEmb M xfer roots conj keep positive d lxfer hpc hper R V) :
    HasGenEmb M xfer roots conj keep positive d lxfer hpc hper R (U ++ V) := by
  obtain ⟨l, T, r, hr, hT, hTT⟩ := hU
  obtain ⟨l', T', r', hr', hT', hTT'⟩ := hV
  refine ⟨l ++ l', ?_⟩
  rw [List.map_append]
  exact ⟨wordTensor M xfer roots conj keep positive d hpc T T', r * r', mul_pos hr hr',
    isWordLiftMap_one_kron_wordTensor M xfer roots conj keep positive d lxfer hpc hper R hT hT',
    by rw [wordTensor_gram M xfer roots conj keep positive d hpc T T' hTT hTT', Complex.ofReal_mul]⟩

include conj keep in
/-- **Every object generated along a word of the generating wire has an embedding** (Lemma 15.44(iii)): a two-letter
part by the lift of its unitary identification with the letter of its side, a juxtaposition by the lift of the change
of juxtaposition, the identification `U` of rule (L2) and the product of the embeddings of the two factors. -/
theorem hasGenEmb_of_generatedAlong {W : SymPlGH.Decision.Spaces.Word Bool}
    {Z : BundleObject xfer roots conj keep positive d hpc} (hZ : GeneratedAlong W Z) :
    HasGenEmb M xfer roots conj keep positive d lxfer hpc hper R [BundleData.ofObject Z] := by
  induction hZ with
  | @letter X b hw hp =>
    obtain ⟨u, hu, huu, -⟩ := twoLetterPart_unitary (M := M) hw hp
    obtain ⟨T, hT, hTT⟩ := exists_wordBundleLift M xfer roots conj keep positive d lxfer hpc
      (B := BundleData.ofObject X) (B' := genBundle M xfer roots conj keep positive d hpc b) hu
      (r := 1) (by rw [huu, one_smul])
    exact ⟨[b], T, 1, one_pos, isWordLiftMap_one_kron_of_bundle M xfer roots conj keep positive d lxfer hpc hper R hT,
      by rw [hTT, Complex.ofReal_one]⟩
  | @tensor V W X X' X'' j hj _ _ ihV ihW =>
    have hJ := BundleData.juxt_isJuxt (xfer := xfer) (BundleData.ofObject (xfer := xfer) X) (BundleData.ofObject (xfer := xfer) X')
    have hf := f0Map_rejuxt hj hJ
    have hff : ((1 : Matrix (X.Xo × X'.Xo) (X.Xo × X'.Xo) ℂ)ᴴ * j)ᴴ * ((1 : Matrix (X.Xo × X'.Xo) (X.Xo × X'.Xo) ℂ)ᴴ * j) =
        (1 : ℂ) • 1 := by
      rw [Matrix.conjTranspose_one, Matrix.one_mul, hj.1, one_smul]
    obtain ⟨T₁, hT₁, hTT₁⟩ := exists_wordBundleLift M xfer roots conj keep positive d lxfer hpc
      (B := BundleData.ofObject (xfer := xfer) X'') (B' := (BundleData.ofObject (xfer := xfer) X).juxt (BundleData.ofObject (xfer := xfer) X')) hf hff
    obtain ⟨U, hU⟩ := BundleData.juxt_productLift M xfer roots conj keep positive d (BundleData.ofObject (xfer := xfer) X)
      (BundleData.ofObject (xfer := xfer) X')
    have h₂ := isWordBundleMap_juxt M xfer roots conj keep positive d lxfer hpc _ _ hU
    have hTT₂ := juxtWordMap_gram M xfer roots conj keep positive d hpc _ _ hU.1
    have hJU := HasGenEmb.comp M xfer roots conj keep positive d lxfer hpc hper R one_pos
      (isWordLiftMap_one_kron_of_bundle M xfer roots conj keep positive d lxfer hpc hper R h₂)
      (by rw [hTT₂, Complex.ofReal_one]) (HasGenEmb.append M xfer roots conj keep positive d lxfer hpc hper R ihV ihW)
    exact HasGenEmb.comp M xfer roots conj keep positive d lxfer hpc hper R one_pos
      (isWordLiftMap_one_kron_of_bundle M xfer roots conj keep positive d lxfer hpc hper R hT₁)
      (by rw [hTT₁, Complex.ofReal_one]) hJU

include conj keep in
/-- **Lemma 15.44(iii) at the lifts, the generating wire**: every bundle `[B]` has an embedding into a word of the
generating wire. -/
theorem hasGenEmb_single (B : LO) : HasGenEmb M xfer roots conj keep positive d lxfer hpc hper R [B] := by
  obtain ⟨W, Z, hW, f, r, hr, hf, hff⟩ := exists_generating_embedding xfer conj keep B.X
  obtain ⟨T, hT, hTT⟩ := exists_wordBundleLift M xfer roots conj keep positive d lxfer hpc
    (B := B) (B' := BundleData.ofObject Z) hf hff
  exact HasGenEmb.comp M xfer roots conj keep positive d lxfer hpc hper R hr
    (isWordLiftMap_one_kron_of_bundle M xfer roots conj keep positive d lxfer hpc hper R hT) hTT
    (hasGenEmb_of_generatedAlong M xfer roots conj keep positive d lxfer hpc hper R hW)

/-- **The unit of a letter of the generating wire**, from the unit object: the two units `𝟙 ⊗ 𝟙`, compressed to the
part of grade zero. -/
def genUnitF0 (b : Bool) :
    Matrix (genBundle M xfer roots conj keep positive d hpc b).X.Xo
      (unitBundle M xfer roots conj keep positive d hpc).X.Xo ℂ :=
  (generatingLetter M d bundleSort pc (FPb) b).inclᴴ *
    (show Matrix (stringWire d [(b, false), (b, false)])
      (stringWire d (unitBundle M xfer roots conj keep positive d hpc).X.word) ℂ from twoUnits d b) *
    (unitBundle M xfer roots conj keep positive d hpc).X.incl

/-- The unit of a letter of the generating wire is a map of `𝔉₀` from the unit object. -/
theorem f0Map_genUnitF0 (b : Bool) :
    F0Map (unitBundle M xfer roots conj keep positive d hpc).X (genBundle M xfer roots conj keep positive d hpc b).X
      (genUnitF0 M xfer roots conj keep positive d hpc b) := by
  refine ⟨twoUnits d b, fineMap_twoUnits b, ?_, ?_⟩
  · show twoUnits d b * ((1 : Matrix (stringWire d []) (stringWire d []) ℂ) * (1 : Matrix (stringWire d [])
      (stringWire d []) ℂ)ᴴ) = _
    rw [stringPartRange_proj, Matrix.conjTranspose_one, Matrix.mul_one, Matrix.mul_one]
    exact (twoUnits_proj b).symm
  · rfl

/-- The unit of a letter of the generating wire has the Gram `|F_b|² 1`. -/
theorem genUnitF0_gram (b : Bool) :
    (genUnitF0 M xfer roots conj keep positive d hpc b)ᴴ * genUnitF0 M xfer roots conj keep positive d hpc b =
      ((Fintype.card (stringWire d [(b, false), (b, false)]) : ℂ)) • 1 := by
  have hP : (twoUnits d b)ᴴ * gradeZeroProj d [(b, false), (b, false)] = (twoUnits d b)ᴴ := by
    have := congrArg Matrix.conjTranspose (twoUnits_proj (d := d) b)
    rwa [Matrix.conjTranspose_mul, gradeZeroProj_herm] at this
  unfold genUnitF0
  have hI := (unitBundle M xfer roots conj keep positive d hpc).X.iso
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (generatingLetter M d bundleSort pc (FPb) b).incl, stringPartRange_proj,
    ← Matrix.mul_assoc (gradeZeroProj d _), twoUnits_proj, ← Matrix.mul_assoc (twoUnits d b)ᴴ, twoUnits_gram b,
    Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, hI]

/-- **The unit of the unit object is nonzero**: `u_∅(𝟙) ≠ 0`. Were it zero, `u_∅` would vanish, its left
multiplications being carried to those of the lift; the padding `φ` of the lift, applied to the unit vector beside
the leg `M`, would vanish, and so would the leg `M` itself (`φ^* φ = 1 ⊗ M`); but the cap of the legs, which is
carried by the leg `M`, has a nonzero Gram. -/
theorem unitBundleLift_ones_ne_zero :
    unitBundleLift M xfer roots conj keep positive d hpc *ᵥ (fun _ => (1 : ℂ)) ≠ 0 := by
  intro he
  have hv := (unitBundle_liftedUnit_exists M xfer roots conj keep positive d hpc).choose_spec
  have hu0 : unitBundleLift M xfer roots conj keep positive d hpc = 0 := by
    ext l g
    have h1 := congrArg (fun A => A *ᵥ (fun _ => (1 : ℂ))) (hv.1 (Pi.single g 1)).1
    simp only [← Matrix.mulVec_mulVec, listLeft_mulVec_ones] at h1
    erw [he, Matrix.mulVec_zero] at h1
    have := congrFun h1 l
    simpa [Matrix.mulVec_single] using this
  have h2 := hv.2.1
  have hu0' : (unitBundle_liftedUnit_exists M xfer roots conj keep positive d hpc).choose = 0 := hu0
  rw [hu0'] at h2
  rw [Matrix.kronecker_zero, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul] at h2
  have h3 := congrArg (fun A => ((unitBundle M xfer roots conj keep positive d hpc).base.Λ.φ)ᴴ * A) h2
  simp only [Matrix.mul_zero, ← Matrix.mul_assoc, (unitBundle M xfer roots conj keep positive d hpc).base.Λ.φ_source,
    one_kron_mul_vecIns] at h3
  obtain ⟨ξ⟩ := stringWire_nonempty d []
  obtain ⟨hP, -, -, lam, hlam, hcap, -⟩ := place_leg_facts (M := M) (sort := bundleSort) hpc
  have hv1 : ((unitBundle M xfer roots conj keep positive d hpc).X.inclᴴ *ᵥ fun _ => (1 : ℂ)) ξ = 1 := by
    show ((1 : Matrix (stringWire d []) (stringWire d []) ℂ)ᴴ *ᵥ fun _ => (1 : ℂ)) ξ = 1
    simp
  have hlm : legMs (q := q) bundleSort pc = 0 := by
    revert h3
    generalize legMs (q := q) bundleSort pc = L
    intro h3
    ext m m'
    have := congrFun (congrFun h3 (ξ, m)) m'
    rw [Matrix.mul_apply, Finset.sum_eq_single m (fun b _ hb => by simp [Matrix.of_apply, Ne.symm hb])
      (by simp)] at this
    simpa [Matrix.of_apply, hv1] using this
  have hcap0 : legCap (shoreKindCharts M) bundleSort pc = 0 := by
    rw [← legCap_mul_one_legMs hP, hlm, Matrix.kronecker_zero, Matrix.mul_zero]
  rw [hcap0, Matrix.zero_mul] at hcap
  have := congrFun (congrFun hcap (fun i => M.pt (bundleSort i))) (fun i => M.pt (bundleSort i))
  simp only [Matrix.zero_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at this
  exact hlam this.symm

variable {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords} {k : ℕ}
  (R : Cs.FrameResolution k)

/-- **The cut of a map beside the identity of `𝒩` isometric up to a factor** is isometric up to that factor at the
cut: `(L_e T)^* (L_e T) = r (L_e ⊗ 1)` for a self-adjoint idempotent `e`. -/
theorem cut_one_kron_gram {e : Fin k → ℂ} (he : regAlgProd (frobRegAlg R) e e = e)
    (hes : (leftMulR (frobRegAlg R) e)ᴴ = leftMulR (frobRegAlg R) e) {U U' : List LO} (T : Matrix (WL U') (WL U) ℂ)
    {r : ℂ} (hT : Tᴴ * T = r • 1) :
    (wordLeft M xfer roots conj keep positive d lxfer hpc R U' e * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ T))ᴴ *
        (wordLeft M xfer roots conj keep positive d lxfer hpc R U' e * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ T)) =
      r • wordLeft M xfer roots conj keep positive d lxfer hpc R U e := by
  have hLL : leftMulR (frobRegAlg R) e * leftMulR (frobRegAlg R) e = leftMulR (frobRegAlg R) e := by
    rw [← leftMulR_regAlgProd _ (frobRegAlg_assoc R), he]
  unfold wordLeft
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.conjTranspose_kronecker, hes,
    ← Matrix.mul_kronecker_mul, hLL, hT, Matrix.kronecker_smul]

include conj keep in
/-- **Lemma 15.44(iii) at the cut, the generation isometries**: every bundle `B` is carried into a word `t` of the
generating wire by a map `E` of the calculus of the lifts at the cut with `E^* E = 1_{[B]}`. -/
theorem liftGenerators_iso {e : Fin k → ℂ} (he : regAlgProd (frobRegAlg R) e e = e)
    (hes : (leftMulR (frobRegAlg R) e)ᴴ = leftMulR (frobRegAlg R) e) (B : LO) :
    ∃ (t : List Bool) (E : Matrix (LL k (t.map (genBundle M xfer roots conj keep positive d hpc))) (LL k [B]) ℂ),
      E ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps [B]
          (t.map (genBundle M xfer roots conj keep positive d hpc)) ∧
        Eᴴ * E = (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).idm [B] := by
  obtain ⟨t, T, r, hr, hT, hTT⟩ := hasGenEmb_single M xfer roots conj keep positive d lxfer hpc hper R B
  set c : ℂ := ((Real.sqrt r : ℝ) : ℂ)⁻¹ with hc
  refine ⟨t, c • (wordLeft M xfer roots conj keep positive d lxfer hpc R
    (t.map (genBundle M xfer roots conj keep positive d hpc)) e * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ T)),
    Submodule.smul_mem _ c (Submodule.subset_span ⟨(1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ T, hT, rfl⟩), ?_⟩
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    cut_one_kron_gram M xfer roots conj keep positive d lxfer hpc R he hes T hTT, smul_smul, smul_smul]
  have hs : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
  have hss : (Real.sqrt r) * Real.sqrt r = r := Real.mul_self_sqrt hr.le
  have : star c * c * (r : ℂ) = 1 := by
    have h2 : ((Real.sqrt r : ℝ) : ℂ) * ((Real.sqrt r : ℝ) : ℂ) = (r : ℂ) := by rw [← Complex.ofReal_mul, hss]
    have hs' : ((Real.sqrt r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
    rw [hc, star_inv₀, Complex.star_def, Complex.conj_ofReal, ← h2]
    field_simp
  rw [this, one_smul]
  rfl

include conj keep in
/-- **Lemma 15.44(iii) at the cut, the units of the generating wire**: the unit of every letter of the generating
wire is a map of the calculus of the lifts at the cut from the empty word with a nonzero Gram. -/
theorem liftGenerators_unit {e : Fin k → ℂ} (he : regAlgProd (frobRegAlg R) e e = e)
    (hes : (leftMulR (frobRegAlg R) e)ᴴ = leftMulR (frobRegAlg R) e) (b : Bool) :
    ∃ u : Matrix (LL k [genBundle M xfer roots conj keep positive d hpc b]) (LL k []) ℂ,
      u ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps []
          [genBundle M xfer roots conj keep positive d hpc b] ∧
        ∃ c : ℂ, c ≠ 0 ∧ uᴴ * u = c • (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).idm [] := by
  have hne := unitBundleLift_ones_ne_zero M xfer roots conj keep positive d hpc
  have hu := f0Map_genUnitF0 M xfer roots conj keep positive d hpc b
  obtain ⟨fl, hfl⟩ := BundleData.lift_exists_of_smul M xfer roots conj keep positive d hpc
    ⟨1, one_ne_zero, by rwa [one_smul]⟩
  have hR := Corner.pair_hR M xfer roots conj keep positive
  have hC := Corner.pair_hC M xfer roots conj keep positive
  have hL2 := Corner.bothSides_rule_L2 M xfer roots conj keep positive d hR hC hpc
    (unitBundle M xfer roots conj keep positive d hpc).base (genBundle M xfer roots conj keep positive d hpc b).base
  have hL2s := Corner.bothSides_rule_L2 M xfer roots conj keep positive d hR hC hpc
    (unitBundle M xfer roots conj keep positive d hpc).base (unitBundle M xfer roots conj keep positive d hpc).base
  have hiso := lift_isometry_factor hL2 hL2s hu (genUnitF0_gram M xfer roots conj keep positive d hpc b) hfl
  have hW := isWordBundleMap_unitCol M xfer roots conj keep positive d lxfer hpc _ hu fl hfl
  set v := bundleUnitVecL M xfer roots conj keep positive d hpc (genBundle M xfer roots conj keep positive d hpc b) fl
    with hv
  set col := singleCol M xfer roots conj keep positive d hpc (genBundle M xfer roots conj keep positive d hpc b) v
  set ε := unitBundleLift M xfer roots conj keep positive d hpc *ᵥ (fun _ => (1 : ℂ)) with hε
  have hvε : v = fl *ᵥ ε := by
    rw [hv, bundleUnitVecL, hε, Matrix.mulVec_mulVec]
  have hcol : colᴴ * col = (star v ⬝ᵥ v) • (1 : Matrix (WL []) (WL []) ℂ) := by
    ext ⟨⟩ ⟨⟩
    simp only [col, singleCol, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one, dotProduct, Pi.star_apply]
    exact (Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun x _ => sum_wordL_nil M xfer roots conj keep
      positive d hpc (fun _ => star (v x) * v x))
  have hvv : star v ⬝ᵥ v = (Fintype.card (stringWire d [(b, false), (b, false)]) : ℂ) * (star ε ⬝ᵥ ε) := by
    rw [hvε, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hiso, Matrix.vecMul_smul,
      Matrix.vecMul_one, smul_dotProduct, smul_eq_mul]
  refine ⟨wordLeft M xfer roots conj keep positive d lxfer hpc R _ e * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ col),
    Submodule.subset_span ⟨_, isWordLiftMap_one_kron_of_bundle M xfer roots conj keep positive d lxfer hpc hper R hW,
      rfl⟩, star v ⬝ᵥ v, ?_, cut_one_kron_gram M xfer roots conj keep positive d lxfer hpc R he hes col hcol⟩
  rw [hvv]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (card_twoLetter_pos (d := d) b).ne')
    (fun h => hne (dotProduct_star_self_eq_zero.mp h))

end Generating

end SymPlGH.Paper.Section15Steps
