module

public import SymPlGH.Paper.Section15DualLegConjActCommute
public import SymPlGH.Paper.Section15BundlesLabelsActCoarse
public import SymPlGH.Paper.Section15ConjPairsBundle

/-!
# Lemma 15.17(a) for `J′ = J̄`: the action of a bundle on `V Vᵛ` is natural for the coarse codes

The action `υ′ = bundleActConj B ι s` of a bundle on `V Vᵛ` through the conjugate hats is, by its string form, the lists
read by `𝟙^*` after the map between strings of legs `s ν⁻¹ f′ ε (ρ ⊗ 𝟙)`: `ρ` the realisation of the bundle, a map of
carriers from the bundle to `𝒪 ⊗ T_X` (`liftReal_hom`), `𝟙` the insertion of the unit of the lists, the adjoint of
the counit (`strOnesCut`), `ε` the concatenation of strings (`strConcatTo_hom`), and `f′ = secondActRawConj`, natural
for the coarse codes given the naturality of `ι` (`secondActRawConj_hom`). So `υ′` is a map of carriers from the
bundle beside `V Vᵛ` to `V Vᵛ`, and its slices are natural for the passages of the coarse codes through `V Vᵛ` and
through the bundle (`bundleActConj_natural_coarse`); at the bundle `J′` with its inclusion `ῑ`,
`conjPairsActConj_natural_coarse`.

Paper: Lemma 15.17(a); Lemma 15.68; Lemmas 15.56, 15.57.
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
open SymPlGH.Evaluation.Odd.Codes (placeSlice passReaderNatural_of_onePassHom)
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Counit

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period}
  {finite : C.HasFiniteRawType} [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]
  (M : pair.ShoreMatrices C finite S.charts)

local notation "G" => CodeFamily.Tup (shoreFamily M) bundleSort

/-- **The lists read by `𝟙^*` beside a string of legs**: `e_g ⊗ t ↦ t`. -/
def strOnesCut (T : List Bool) : Matrix (strType q T) (G × strType q T) ℂ :=
  CodeFamily.Carrier.leftUnitorMat (strType q T) *
    (CodeFamily.Carrier.onesRow G ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ))

theorem strOnesCut_apply (T : List Bool) (y : strType q T) (h : G × strType q T) :
    strOnesCut M T y h = if h.2 = y then 1 else 0 := by
  obtain ⟨g, v⟩ := h
  simp [strOnesCut, Matrix.mul_apply, CodeFamily.Carrier.leftUnitorMat, CodeFamily.Carrier.onesRow,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
  split_ifs <;> simp

/-- **The counit of the lists beside a string of legs is natural.** -/
theorem strOnesCut_hom (T : List Bool) :
    CodeFamily.Carrier.Hom (legStrCar M T) ((shoreKindCharts M).strCarrier T) (strOnesCut M T) :=
  ((CodeFamily.Carrier.hom_counit _ (tupCarrier_rowUnit bundleSort)).kron (CodeFamily.Carrier.Hom.id _)).comp
    (CodeFamily.Carrier.hom_unitor _)

/-- **The insertion of the unit of the lists is the adjoint of the counit.** -/
theorem unitIns_eq_strOnesCut_adj (T : List Bool) :
    unitIns (F := shoreFamily M) bundleSort (strType q T) = (strOnesCut M T)ᴴ := by
  ext h y
  rw [Matrix.conjTranspose_apply, strOnesCut_apply]
  simp only [unitIns, Matrix.of_apply]
  split_ifs <;> simp

end Counit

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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)
  (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
    (d := d) hpc)
  (ι : Matrix (stringWire d (pairWord true)) B.X.Xo ℂ)

local notation "G" => CodeFamily.Tup (shoreFamily M) bundleSort

include lxfer in
/-- **The action of a bundle on `V Vᵛ` through the conjugate hats is the counit of the lists after its string form.** -/
theorem bundleActConj_eq_strOnesCut (s : ℂ) :
    bundleActConj M xfer roots conj keep positive d hpc B ι s =
      strOnesCut M [true, false] *
        (((s * ((bundleNu M B : ℝ) : ℂ)⁻¹) • secondActRawConj M xfer roots conj keep positive d hpc B ι) *
          strConcat (shoreKindCharts M) bundleSort (realPow (wordLen B.X.word)) [true, false] *
          (bundleRho M B ⊗ₖ unitIns (F := shoreFamily M) bundleSort (strType q [true, false]))) := by
  ext o ⟨l, i⟩
  rw [secondWireActionConj_eq_string_raw M xfer roots conj keep positive d lxfer hpc B ι s o l i, Matrix.mul_apply,
    Fintype.sum_prod_type]
  simp only [strOnesCut_apply, ite_mul, one_mul, zero_mul]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_ite_eq']
  simp

variable (hι : ∀ c, CommutesPass (objCodePass M xfer roots conj keep positive d B c)
  ((wordCarrier M d (pairWord true)).pass c) ι)

include lxfer hι in
/-- **The action of a bundle on `V Vᵛ` through the conjugate hats is a map of carriers** from the bundle beside
`V Vᵛ` to `V Vᵛ`, for the coarse codes, given the naturality of `ι`. -/
theorem bundleActConj_hom (s : ℂ) :
    CodeFamily.Carrier.Hom ((bundleCodeCarrier M xfer roots conj keep positive d B).tensor
        ((shoreKindCharts M).strCarrier [true, false]))
      ((shoreKindCharts M).strCarrier [true, false]) (bundleActConj M xfer roots conj keep positive d hpc B ι s) := by
  have hρ : CodeFamily.Carrier.Hom (bundleCodeCarrier M xfer roots conj keep positive d B)
      (legStrCar M (realPow (wordLen B.X.word))) (bundleRho M B) :=
    liftReal_hom M xfer roots conj keep positive d (n := 0) bundleSort hpc B.X B.i B.hi B.hii
  have hu : CodeFamily.Carrier.Hom ((shoreKindCharts M).strCarrier [true, false]) (legStrCar M [true, false])
      (unitIns (F := shoreFamily M) bundleSort (strType q [true, false])) := by
    rw [unitIns_eq_strOnesCut_adj]
    exact (strOnesCut_hom M [true, false]).adjoint
  have hε := strConcatTo_hom M (realPow (wordLen B.X.word)) [true, false]
    (realPow (wordLen B.X.word) ++ [true, false]) rfl
  have hf := CodeFamily.Carrier.Hom.smul (s * ((bundleNu M B : ℝ) : ℂ)⁻¹)
    (secondActRawConj_hom M xfer roots conj keep positive d lxfer hpc B ι hι)
  have h := (((hρ.kron hu).comp hε).comp hf).comp (strOnesCut_hom M [true, false])
  rw [bundleActConj_eq_strOnesCut M xfer roots conj keep positive d lxfer hpc B ι s]
  simpa only [Matrix.mul_assoc] using h

include lxfer hι in
/-- **Lemma 15.17(a) for `J′`, coarse naturality** (Lemma 15.68): the slices of the action `υ′` of a bundle on `V Vᵛ`
through the conjugate hats are natural for the passage of every coarse code through `V Vᵛ` and through the bundle. -/
theorem bundleActConj_natural_coarse (s : ℂ) (c : Bool) :
    SymPlGH.Even.Record.PassReaderNatural (((shoreKindCharts M).strCarrier [true, false]).pass c)
      ((bundleCodeCarrier M xfer roots conj keep positive d B).pass c)
      (placeSlice (bundleActConj M xfer roots conj keep positive d hpc B ι s)) := by
  have h := bundleActConj_hom M xfer roots conj keep positive d lxfer hpc B ι hι s c
  rw [CodeFamily.Carrier.tensor_pass] at h
  exact passReaderNatural_of_onePassHom ((commutesPass_iff_block _ _ _).1 ((commutesPass_iff_block _ _ _).2 h))

include lxfer in
/-- **Lemma 15.17(a) for `J′`, coarse naturality at the bundle of `J′`**: the action of `J′` on `V Vᵛ` through its
inclusion `ῑ` is natural for the passages of the coarse codes through `V Vᵛ` and through the bundle of `J′`. -/
theorem conjPairsActConj_natural_coarse (s : ℂ) (c : Bool) :
    SymPlGH.Even.Record.PassReaderNatural (((shoreKindCharts M).strCarrier [true, false]).pass c)
      ((bundleCodeCarrier M xfer roots conj keep positive d
        (conjPairsBundle M xfer roots conj keep positive d hpc)).pass c)
      (placeSlice (bundleActConj M xfer roots conj keep positive d hpc
        (conjPairsBundle M xfer roots conj keep positive d hpc)
        (conjPairsBundle M xfer roots conj keep positive d hpc).X.incl s)) :=
  bundleActConj_natural_coarse M xfer roots conj keep positive d lxfer hpc _ _
    (bundleIncl_code M xfer roots conj keep positive d (conjPairsBundle M xfer roots conj keep positive d hpc)) s c

end SymPlGH.Paper.Section15Steps
