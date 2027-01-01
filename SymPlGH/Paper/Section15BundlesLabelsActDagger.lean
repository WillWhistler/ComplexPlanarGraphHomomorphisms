module

public import SymPlGH.Paper.Section15BundlesLabelsActGram
public import SymPlGH.Paper.Section15PairsOfLoopsHatGram
public import SymPlGH.Paper.FrobPlaceActionDaggerOfGram

/-!
# Lemma 15.68: the action of the bundles of `J` and `J′` carries the adjoint to the star

Lemma 15.68 (its adjoint is the action after the cup of the bundle).

The slices of the action `υ_J = c^{-1/2} υ` of the bundle of `J` (`b = true`) or `J′` (`b = false`) have Gram one:
`Σ_l υ_J(l) υ_J(l)^* = c^{-1} Σ_x a(x) a(x)^* = 1`, the lift dropping out (`liftPairAct_gram`) and the pairs having the
Gram `c` (`pairHatAct_gram`) (`bundlePairAct_coisometry`). A multiplicative coisometric action carries the adjoint to
the star (`FrobCode.placeSlice_dagger_of_coisometry`), so `υ_J(l)^* = Σ_c cup(l, c) υ_J(c)`
(`bundlePairAct_dagger_of_mul`).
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

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Record
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces
open SymPlGH.Evaluation.Odd.Codes (placeSlice)
open scoped Matrix Kronecker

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
  {pc : (shoreFamily M).Tup bundleSort → ℂ}

/-- **The action of the bundle of `J` or `J′` on the doubled wire is a coisometry** (Lemma 15.68):
`Σ_l υ_J(l) υ_J(l)^* = 1`. -/
theorem bundlePairAct_coisometry (hpc : IsPlace M bundleSort pc) (b : Bool) :
    ∑ h, placeSlice (bundlePairAct M xfer roots conj keep positive d hpc b) h *
      (placeSlice (bundlePairAct M xfer roots conj keep positive d hpc b) h)ᴴ = 1 := by
  set B := pairLoopsBundle M xfer roots conj keep positive d hpc b with hB
  set c := pairLoopsScale M xfer roots conj keep positive d hpc b with hc
  set s : ℂ := (((Real.sqrt c : ℝ) : ℂ)) with hs
  have hs0 : s ≠ 0 := pairLoopsScale_sqrt_ne M xfer roots conj keep positive d hpc b
  have hcpos : 0 < c := pairLoopsScale_pos M xfer roots conj keep positive d hpc b
  have hg := (pairLoopsBundle_gram M xfer roots conj keep positive d hpc b).choose_spec.2
  have hG := pairHatAct_gram d b S.charts.rightForm S.charts.leftForm B.X.incl B.X.iso
    (pairLoopsRange_range xfer conj keep b) hcpos hg
  have hss : s⁻¹ * star s⁻¹ * (c : ℂ) = 1 := by
    rw [hs, star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt hcpos.le, inv_mul_cancel₀ (by exact_mod_cast hcpos.ne')]
  calc ∑ h, placeSlice (bundlePairAct M xfer roots conj keep positive d hpc b) h *
        (placeSlice (bundlePairAct M xfer roots conj keep positive d hpc b) h)ᴴ
      = (s⁻¹ * star s⁻¹) • ∑ l, placeSlice (liftPairAct B.base (pairHatAct d b B.X.incl)) l *
          (placeSlice (liftPairAct B.base (pairHatAct d b B.X.incl)) l)ᴴ := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [bundlePairAct, placeSlice_smul, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    _ = 1 := by
        rw [liftPairAct_gram hpc B.base]
        rw [show ∑ x, pairHatAct d b B.X.incl x * (pairHatAct d b B.X.incl x)ᴴ = (c : ℂ) • 1 from hG, smul_smul,
          hss, one_smul]

/-- **The action of the bundle of `J` or `J′` carries the adjoint to the star** (Lemma 15.68): given the product
clause `υ_J(h) υ_J(h') = Σ_g m̲(g; h, h') υ_J(g)`, `υ_J(h)^* = Σ_c cup(h, c) υ_J(c)`. -/
theorem bundlePairAct_dagger_of_mul (hpc : IsPlace M bundleSort pc) (b : Bool)
    (hmul : ∀ h h', placeSlice (bundlePairAct M xfer roots conj keep positive d hpc b) h *
        placeSlice (bundlePairAct M xfer roots conj keep positive d hpc b) h' =
      ∑ g, (pairLoopsWithProduct M xfer roots conj keep positive d hpc b).code.m g (h, h') •
        placeSlice (bundlePairAct M xfer roots conj keep positive d hpc b) g)
    (h : (pairLoopsWithProduct M xfer roots conj keep positive d hpc b).code.H) :
    (placeSlice (bundlePairAct M xfer roots conj keep positive d hpc b) h)ᴴ =
      ∑ c, (pairLoopsWithProduct M xfer roots conj keep positive d hpc b).code.cup h c •
        placeSlice (bundlePairAct M xfer roots conj keep positive d hpc b) c :=
  (pairLoopsWithProduct M xfer roots conj keep positive d hpc b).code.placeSlice_dagger_of_coisometry _ hmul
    (bundlePairAct_coisometry M xfer roots conj keep positive d hpc b) h

end SymPlGH.Paper.Section15Steps
