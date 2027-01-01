module

public import SymPlGH.Paper.Section15CentreProduct
public import SymPlGH.Paper.Section15BundlesGradeLabelProducts
public import SymPlGH.Paper.Section15BundlesCentrePairObjects

@[expose] public section

/-!
# Lemma 15.67: the bundle of the centre with its product

The product `m₀ = ι^* m (ι ⊗ ι)` of the centre is the compression of the product of the doubled wire, a map of
`𝔉₁`, so it is a map of `𝔉₀` (`centreMul₀_F0`); so is the unit `ι^* 𝟙`. Normalised by the Gram `m₀ m₀^* = c`, the
product `c^{-1/2} m₀` and the unit `c^{1/2} ι^* 𝟙` of the bundle of the centre are nonzero multiples of maps of
`𝔉₀`, the product is unchanged when preceded by the self-passage of the centre, and they form a special dagger
Frobenius algebra.

* `centreMul₀_F0`: the compressed product is a map of `𝔉₀`;
* `centreScale`, `centreMul`, `centreUnit`: the normalised product and unit of the bundle of the centre;
* `centreBundle_mul_F0`, `centreBundle_unit_F0`, `centreBundle_self`, `centreBundle_laws`,
  `centreBundle_productData`: **the data of the centre for its bundle with a product**.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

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

/-- **The product of the centre is a map of `𝔉₀`**: `m₀ = ι^* m (ι ⊗ ι)` is the compression of the product of the
doubled wire, a map of `𝔉₁`. -/
theorem centreMul₀_F0 (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a)) :
    F0Map ((centreRange M d sort pc FP xfer conj keep).juxt xfer conj keep (centreRange M d sort pc FP xfer conj keep))
      (centreRange M d sort pc FP xfer conj keep) (centreMul₀ d true (centreRange M d sort pc FP xfer conj keep).incl) := by
  have h := F0Map.of_raw xfer conj keep
    ((centreRange M d sort pc FP xfer conj keep).juxt xfer conj keep (centreRange M d sort pc FP xfer conj keep))
    (centreRange M d sort pc FP xfer conj keep) (loopMulJ_fineMap true)
  refine (congrArg _ ?_).mpr h
  exact (compress_loopMulJ _).symm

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

/-- The Gram of the product of the bundle of the centre is a positive multiple of the identity. -/
theorem centreBundle_gram (hpc : IsPlace M bundleSort pc) :
    ∃ c : ℝ, 0 < c ∧ centreMul₀ d true (centreBundle M xfer roots conj keep positive d hpc).X.incl *
      (centreMul₀ d true (centreBundle M xfer roots conj keep positive d hpc).X.incl)ᴴ = (c : ℂ) • 1 :=
  centreMul₀_gram (centreBundle M xfer roots conj keep positive d hpc).X.iso (centreRange_range xfer conj keep)

/-- The number `c` of the Gram `m₀ m₀^* = c` of the product of the centre. -/
def centreScale (hpc : IsPlace M bundleSort pc) : ℝ :=
  (centreBundle_gram M xfer roots conj keep positive d hpc).choose

theorem centreScale_pos (hpc : IsPlace M bundleSort pc) : 0 < centreScale M xfer roots conj keep positive d hpc :=
  (centreBundle_gram M xfer roots conj keep positive d hpc).choose_spec.1

/-- **The product of the centre** (Lemma 15.67): `c^{-1/2} m₀`, `m₀ = ι^* m (ι ⊗ ι)`. -/
def centreMul (hpc : IsPlace M bundleSort pc) :
    Matrix (centreBundle M xfer roots conj keep positive d hpc).X.Xo
      ((centreBundle M xfer roots conj keep positive d hpc).juxt
        (centreBundle M xfer roots conj keep positive d hpc)).X.Xo ℂ :=
  (((Real.sqrt (centreScale M xfer roots conj keep positive d hpc) : ℝ) : ℂ))⁻¹ •
    centreMul₀ d true (centreBundle M xfer roots conj keep positive d hpc).X.incl

/-- **The unit of the centre** (Lemma 15.67): `c^{1/2} ι^* 𝟙`. -/
def centreUnit (hpc : IsPlace M bundleSort pc) :
    Matrix (centreBundle M xfer roots conj keep positive d hpc).X.Xo
      (unitBundle M xfer roots conj keep positive d hpc).X.Xo ℂ :=
  (((Real.sqrt (centreScale M xfer roots conj keep positive d hpc) : ℝ) : ℂ)) •
    centreUnit₀ d true (centreBundle M xfer roots conj keep positive d hpc).X.incl

theorem centreScale_sqrt_ne (hpc : IsPlace M bundleSort pc) :
    (((Real.sqrt (centreScale M xfer roots conj keep positive d hpc) : ℝ) : ℂ)) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.mpr (centreScale_pos M xfer roots conj keep positive d hpc)).ne'

/-- **The product of the centre is a nonzero multiple of a map of `𝔉₀`.** -/
theorem centreBundle_mul_F0 (hpc : IsPlace M bundleSort pc) :
    ∃ c : ℂ, c ≠ 0 ∧ F0Map ((centreBundle M xfer roots conj keep positive d hpc).juxt
      (centreBundle M xfer roots conj keep positive d hpc)).X
      (centreBundle M xfer roots conj keep positive d hpc).X (c • centreMul M xfer roots conj keep positive d hpc) := by
  refine ⟨_, centreScale_sqrt_ne M xfer roots conj keep positive d hpc, ?_⟩
  unfold centreMul
  rw [smul_smul, mul_inv_cancel₀ (centreScale_sqrt_ne M xfer roots conj keep positive d hpc), one_smul]
  exact centreMul₀_F0 xfer conj keep

/-- **The unit of the centre is a nonzero multiple of a map of `𝔉₀`**: `ι^* 𝟙`, the compression of the unit of the
doubled wire. -/
theorem centreBundle_unit_F0 (hpc : IsPlace M bundleSort pc) :
    ∃ c : ℂ, c ≠ 0 ∧ F0Map (unitBundle M xfer roots conj keep positive d hpc).X
      (centreBundle M xfer roots conj keep positive d hpc).X (c • centreUnit M xfer roots conj keep positive d hpc) := by
  set s : ℂ := (((Real.sqrt (centreScale M xfer roots conj keep positive d hpc) : ℝ) : ℂ)) with hs
  refine ⟨s⁻¹, inv_ne_zero (centreScale_sqrt_ne M xfer roots conj keep positive d hpc), ?_⟩
  have h := F0Map.of_raw xfer conj keep (unitBundle M xfer roots conj keep positive d hpc).X
    (centreBundle M xfer roots conj keep positive d hpc).X (loopOnes_fineMap true)
  refine (congrArg _ ?_).mpr h
  show s⁻¹ • s • centreUnit₀ d true (centreBundle M xfer roots conj keep positive d hpc).X.incl =
    centreUnit₀ d true (centreBundle M xfer roots conj keep positive d hpc).X.incl * (1 : Matrix Unit Unit ℂ)
  rw [Matrix.mul_one, smul_smul, inv_mul_cancel₀ (centreScale_sqrt_ne M xfer roots conj keep positive d hpc),
    one_smul]

/-- **The product of the centre is unchanged when preceded by the self-passage of the centre.** -/
theorem centreBundle_self (hpc : IsPlace M bundleSort pc) :
    centreMul M xfer roots conj keep positive d hpc * (centreBundle M xfer roots conj keep positive d hpc).X.cross
      (centreBundle M xfer roots conj keep positive d hpc).X = centreMul M xfer roots conj keep positive d hpc := by
  unfold centreMul
  rw [Matrix.smul_mul]
  exact congrArg _ (centreMul₀_self (centreBundle M xfer roots conj keep positive d hpc).X.iso
    (centreRange_range xfer conj keep))

/-- **The product and the unit of the centre form a special dagger Frobenius algebra.** -/
theorem centreBundle_laws (hpc : IsPlace M bundleSort pc) :
    SpecialDaggerFrobeniusMatrix (centreMul M xfer roots conj keep positive d hpc)
      (centreUnit M xfer roots conj keep positive d hpc) 1 :=
  centre_laws (centreBundle M xfer roots conj keep positive d hpc).X.iso (centreRange_range xfer conj keep)
    (centreScale_pos M xfer roots conj keep positive d hpc)
    (centreBundle_gram M xfer roots conj keep positive d hpc).choose_spec.2

/-- **The data of the centre for its bundle with a product** (Lemma 15.67): the product and the unit are nonzero
multiples of maps of `𝔉₀`, the product is unchanged when preceded by the self-passage of the object, and they form
a special dagger Frobenius algebra. -/
theorem centreBundle_productData (hpc : IsPlace M bundleSort pc) :
    (∃ c : ℂ, c ≠ 0 ∧ F0Map ((centreBundle M xfer roots conj keep positive d hpc).juxt
      (centreBundle M xfer roots conj keep positive d hpc)).X
      (centreBundle M xfer roots conj keep positive d hpc).X (c • centreMul M xfer roots conj keep positive d hpc)) ∧
    (∃ c : ℂ, c ≠ 0 ∧ F0Map (unitBundle M xfer roots conj keep positive d hpc).X
      (centreBundle M xfer roots conj keep positive d hpc).X (c • centreUnit M xfer roots conj keep positive d hpc)) ∧
    centreMul M xfer roots conj keep positive d hpc * (centreBundle M xfer roots conj keep positive d hpc).X.cross
      (centreBundle M xfer roots conj keep positive d hpc).X = centreMul M xfer roots conj keep positive d hpc ∧
    SpecialDaggerFrobeniusMatrix (centreMul M xfer roots conj keep positive d hpc)
      (centreUnit M xfer roots conj keep positive d hpc) 1 :=
  ⟨centreBundle_mul_F0 M xfer roots conj keep positive d hpc, centreBundle_unit_F0 M xfer roots conj keep positive d hpc,
    centreBundle_self M xfer roots conj keep positive d hpc, centreBundle_laws M xfer roots conj keep positive d hpc⟩

end Bundles

end SymPlGH.Paper.Section15Steps
