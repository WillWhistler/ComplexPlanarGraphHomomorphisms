module

public import SymPlGH.Paper.Section15PairsOfLoopsLaws
public import SymPlGH.Paper.Section15PairsOfLoopsSelfPassageObjects
public import SymPlGH.Paper.Section15BundlesGradeLabelProducts
public import SymPlGH.Paper.Section15BundlesCentrePairObjects
public import SymPlGH.Paper.Section15BundlesWithProductsLaws

@[expose] public section

/-!
# Lemma 15.67 (CA4): the bundles of `J` and `J′` with their products

The product `ι^* v (ι ⊗ ι)` of the pairs of loops is the compression of the product of pairs, a map of `𝔉₁`, so it is
a map of `𝔉₀` (`pairsMul₀_F0`); so is the unit `ι^* 𝟙`. Normalised by the Gram `m₀ m₀^* = c`, the product
`c^{-1/2} m₀` and the unit `c^{1/2} ι^* 𝟙` of the bundles of `J` (`b = true`) and of `J′` (`b = false`) are nonzero
multiples of maps of `𝔉₀` and form a special dagger Frobenius algebra; with the self-passage law of the product
(Lemma 15.66) they are bundles with a product.

* `pairsMul₀_F0`: the compressed product is a map of `𝔉₀`;
* `pairLoopsScale`, `pairLoopsBundleMul`, `pairLoopsBundleUnit`: the normalised product and unit of the bundles of `J` and `J′`;
* `pairLoopsBundle_mul_F0`, `pairLoopsBundle_unit_F0`, `pairLoopsBundle_laws`, `pairLoopsBundle_productData`;
* `pairLoopsWithProduct`: **`J` and `J′` as bundles with a product**.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd SymPlGH.TwoSorted MarkedRectangularOperator
open scoped Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Fine

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left}
  {N : ℕ} {sort : Fin N → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}

/-- **The product of `J` and of `J′` is a map of `𝔉₀`**: `ι^* v (ι ⊗ ι)` is the compression of the product of
pairs, a map of `𝔉₁`. -/
theorem pairsMul₀_F0 (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    (b : Bool) :
    F0Map ((pairLoopsRange M d sort pc FP xfer conj keep b).juxt xfer conj keep
        (pairLoopsRange M d sort pc FP xfer conj keep b))
      (pairLoopsRange M d sort pc FP xfer conj keep b)
      (pairsMul₀ d b (pairLoopsRange M d sort pc FP xfer conj keep b).incl) := by
  have h := F0Map.of_raw xfer conj keep
    ((pairLoopsRange M d sort pc FP xfer conj keep b).juxt xfer conj keep
      (pairLoopsRange M d sort pc FP xfer conj keep b))
    (pairLoopsRange M d sort pc FP xfer conj keep b) (pairsMulJ_fineMap b)
  refine (congrArg _ ?_).mpr h
  exact (compress_pairsMulJ _).symm

end Fine

section Bundles

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  {pc : (shoreFamily M).Tup bundleSort → ℂ}

/-- The Gram of the product of the bundle of `J` (`b = true`) or `J′` (`b = false`) is a positive multiple of the
identity. -/
theorem pairLoopsBundle_gram (hpc : IsPlace M bundleSort pc) (b : Bool) :
    ∃ c : ℝ, 0 < c ∧ pairsMul₀ d b (pairLoopsBundle M xfer roots conj keep positive d hpc b).X.incl *
      (pairsMul₀ d b (pairLoopsBundle M xfer roots conj keep positive d hpc b).X.incl)ᴴ = (c : ℂ) • 1 :=
  pairsMul₀_gram (pairLoopsBundle M xfer roots conj keep positive d hpc b).X.iso
    (pairLoopsRange_range xfer conj keep b)

/-- The number `c` of the Gram `m₀ m₀^* = c` of the product of `J` or `J′`. -/
def pairLoopsScale (hpc : IsPlace M bundleSort pc) (b : Bool) : ℝ :=
  (pairLoopsBundle_gram M xfer roots conj keep positive d hpc b).choose

theorem pairLoopsScale_pos (hpc : IsPlace M bundleSort pc) (b : Bool) :
    0 < pairLoopsScale M xfer roots conj keep positive d hpc b :=
  (pairLoopsBundle_gram M xfer roots conj keep positive d hpc b).choose_spec.1

theorem pairLoopsScale_sqrt_ne (hpc : IsPlace M bundleSort pc) (b : Bool) :
    (((Real.sqrt (pairLoopsScale M xfer roots conj keep positive d hpc b) : ℝ) : ℂ)) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.mpr (pairLoopsScale_pos M xfer roots conj keep positive d hpc b)).ne'

/-- **The product of `J` and of `J′`** (Lemma 15.67, (CA4)): `c^{-1/2} m₀`, `m₀ = ι^* v (ι ⊗ ι)`. -/
def pairLoopsBundleMul (hpc : IsPlace M bundleSort pc) (b : Bool) :
    Matrix (pairLoopsBundle M xfer roots conj keep positive d hpc b).X.Xo
      ((pairLoopsBundle M xfer roots conj keep positive d hpc b).juxt
        (pairLoopsBundle M xfer roots conj keep positive d hpc b)).X.Xo ℂ :=
  (((Real.sqrt (pairLoopsScale M xfer roots conj keep positive d hpc b) : ℝ) : ℂ))⁻¹ •
    pairsMul₀ d b (pairLoopsBundle M xfer roots conj keep positive d hpc b).X.incl

/-- **The unit of `J` and of `J′`** (Lemma 15.67, (CA4)): `c^{1/2} ι^* 𝟙`. -/
def pairLoopsBundleUnit (hpc : IsPlace M bundleSort pc) (b : Bool) :
    Matrix (pairLoopsBundle M xfer roots conj keep positive d hpc b).X.Xo
      (unitBundle M xfer roots conj keep positive d hpc).X.Xo ℂ :=
  (((Real.sqrt (pairLoopsScale M xfer roots conj keep positive d hpc b) : ℝ) : ℂ)) •
    pairsUnit₀ d b (pairLoopsBundle M xfer roots conj keep positive d hpc b).X.incl

/-- **The product of `J` and of `J′` is a nonzero multiple of a map of `𝔉₀`.** -/
theorem pairLoopsBundle_mul_F0 (hpc : IsPlace M bundleSort pc) (b : Bool) :
    ∃ c : ℂ, c ≠ 0 ∧ F0Map ((pairLoopsBundle M xfer roots conj keep positive d hpc b).juxt
      (pairLoopsBundle M xfer roots conj keep positive d hpc b)).X
      (pairLoopsBundle M xfer roots conj keep positive d hpc b).X
      (c • pairLoopsBundleMul M xfer roots conj keep positive d hpc b) := by
  refine ⟨_, pairLoopsScale_sqrt_ne M xfer roots conj keep positive d hpc b, ?_⟩
  unfold pairLoopsBundleMul
  rw [smul_smul, mul_inv_cancel₀ (pairLoopsScale_sqrt_ne M xfer roots conj keep positive d hpc b), one_smul]
  exact pairsMul₀_F0 xfer conj keep b

/-- **The unit of `J` and of `J′` is a nonzero multiple of a map of `𝔉₀`**: `ι^* 𝟙`, the compression of the unit
`𝟙 ⊗ 𝟙` of pairs. -/
theorem pairLoopsBundle_unit_F0 (hpc : IsPlace M bundleSort pc) (b : Bool) :
    ∃ c : ℂ, c ≠ 0 ∧ F0Map (unitBundle M xfer roots conj keep positive d hpc).X
      (pairLoopsBundle M xfer roots conj keep positive d hpc b).X
      (c • pairLoopsBundleUnit M xfer roots conj keep positive d hpc b) := by
  set s : ℂ := (((Real.sqrt (pairLoopsScale M xfer roots conj keep positive d hpc b) : ℝ) : ℂ)) with hs
  refine ⟨s⁻¹, inv_ne_zero (pairLoopsScale_sqrt_ne M xfer roots conj keep positive d hpc b), ?_⟩
  have h := F0Map.of_raw xfer conj keep (unitBundle M xfer roots conj keep positive d hpc).X
    (pairLoopsBundle M xfer roots conj keep positive d hpc b).X (pairOnes_fineMap b)
  refine (congrArg _ ?_).mpr h
  show s⁻¹ • s • pairsUnit₀ d b (pairLoopsBundle M xfer roots conj keep positive d hpc b).X.incl =
    pairsUnit₀ d b (pairLoopsBundle M xfer roots conj keep positive d hpc b).X.incl * (1 : Matrix Unit Unit ℂ)
  rw [Matrix.mul_one, smul_smul, inv_mul_cancel₀ (pairLoopsScale_sqrt_ne M xfer roots conj keep positive d hpc b),
    one_smul]

/-- **The product of `J` or `J′` is unchanged when preceded by the self-passage of the object**, from the same law
for the compressed product. -/
theorem pairLoopsBundle_self (hpc : IsPlace M bundleSort pc) (b : Bool) :
    pairLoopsBundleMul M xfer roots conj keep positive d hpc b * (pairLoopsBundle M xfer roots conj keep positive d hpc b).X.cross
      (pairLoopsBundle M xfer roots conj keep positive d hpc b).X = pairLoopsBundleMul M xfer roots conj keep positive d hpc b := by
  unfold pairLoopsBundleMul
  rw [Matrix.smul_mul]
  exact congrArg _ (pairLoopsBundle_cross M xfer roots conj keep positive d hpc b)

/-- **The product and the unit of `J` and of `J′` form a special dagger Frobenius algebra** (Lemma 15.67, (CA4)). -/
theorem pairLoopsBundle_laws (hpc : IsPlace M bundleSort pc) (b : Bool) :
    SpecialDaggerFrobeniusMatrix (pairLoopsBundleMul M xfer roots conj keep positive d hpc b)
      (pairLoopsBundleUnit M xfer roots conj keep positive d hpc b) 1 :=
  pairs_laws (pairLoopsBundle M xfer roots conj keep positive d hpc b).X.iso (pairLoopsRange_range xfer conj keep b)
    (pairLoopsScale_pos M xfer roots conj keep positive d hpc b)
    (pairLoopsBundle_gram M xfer roots conj keep positive d hpc b).choose_spec.2

/-- **The data of `J` and of `J′` for their bundles with a product** (Lemma 15.67): the product and the unit are
nonzero multiples of maps of `𝔉₀`, the product is unchanged when preceded by the self-passage of the object, and
they form a special dagger Frobenius algebra. -/
theorem pairLoopsBundle_productData (hpc : IsPlace M bundleSort pc) (b : Bool) :
    (∃ c : ℂ, c ≠ 0 ∧ F0Map ((pairLoopsBundle M xfer roots conj keep positive d hpc b).juxt
      (pairLoopsBundle M xfer roots conj keep positive d hpc b)).X
      (pairLoopsBundle M xfer roots conj keep positive d hpc b).X
      (c • pairLoopsBundleMul M xfer roots conj keep positive d hpc b)) ∧
    (∃ c : ℂ, c ≠ 0 ∧ F0Map (unitBundle M xfer roots conj keep positive d hpc).X
      (pairLoopsBundle M xfer roots conj keep positive d hpc b).X
      (c • pairLoopsBundleUnit M xfer roots conj keep positive d hpc b)) ∧
    pairLoopsBundleMul M xfer roots conj keep positive d hpc b * (pairLoopsBundle M xfer roots conj keep positive d hpc b).X.cross
      (pairLoopsBundle M xfer roots conj keep positive d hpc b).X = pairLoopsBundleMul M xfer roots conj keep positive d hpc b ∧
    SpecialDaggerFrobeniusMatrix (pairLoopsBundleMul M xfer roots conj keep positive d hpc b)
      (pairLoopsBundleUnit M xfer roots conj keep positive d hpc b) 1 :=
  ⟨pairLoopsBundle_mul_F0 M xfer roots conj keep positive d hpc b,
    pairLoopsBundle_unit_F0 M xfer roots conj keep positive d hpc b,
    pairLoopsBundle_self M xfer roots conj keep positive d hpc b,
    pairLoopsBundle_laws M xfer roots conj keep positive d hpc b⟩

/-- **`J` (`b = true`) and `J′` (`b = false`) as bundles with a product** (Lemma 15.67(a), (CA4)): the normalised
compression of the product of pairs and its unit. -/
def pairLoopsWithProduct (hpc : IsPlace M bundleSort pc) (b : Bool) :
    BundleWithProduct (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc :=
  BundleWithProduct.ofObjectLaws M xfer roots conj keep positive d hpc
    (pairLoopsBundle M xfer roots conj keep positive d hpc b)
    (pairLoopsBundle_mul_F0 M xfer roots conj keep positive d hpc b)
    (pairLoopsBundle_self M xfer roots conj keep positive d hpc b)
    (pairLoopsBundle_unit_F0 M xfer roots conj keep positive d hpc b)
    (pairLoopsBundle_laws M xfer roots conj keep positive d hpc b)

end Bundles

end SymPlGH.Paper.Section15Steps
