module

public import SymPlGH.Paper.Section15BundlesPaidCharts
public import SymPlGH.Paper.Section15PaidCodesPlacement
public import SymPlGH.Paper.Section15BundlesLegTensorRealisable
public import SymPlGH.Paper.Section15BundlesKeptPassages
public import SymPlGH.Paper.Section15StepsListBanksPass

/-!
# Section 15.11, Lemma 15.67: the passages of the bundles through the legs at the normalized charts

The passage `R̲_{X,V}` of a bundle through a leg, read on the coordinates of the leg, is a member at the normalized
chart of the bundle and the pin chart of the leg (`bundleLegOne_mem`): its realisable reading on the strings carries the
factor `ν_X⁻¹`. A passage carried back along a scaled member between two letters, with the square of the scale a value
of the field, is a member at the pin chart of the other letter (`transport_mem`): this places the passages of the
bundles through the right carriers of the kept grades, carried along the normalized source.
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
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure Word
open SymPlGH.TwoSorted.MarkedRectangularOperator (orderedProductChart orderedProductChart_isometry)
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period]

/-- **A passage carried back along a scaled member between two letters is a member**: for a member `H` from a letter
`R` to a letter `L` and a real `c` with `c²` a nonzero value of the field, the passage `X` through `L` carried along
`c H`, `(c H)^* ⊗ 1 · X · 1 ⊗ c H`, is a member through `R`. -/
theorem transport_mem (Cy : FramedCyclicPresentation D period)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    {I : Type} [Fintype I] [DecidableEq I] {Wd Rw Lw : Word (Letter (FramedCyclicPresentation.localPalette D period))}
    {A : Matrix (Fin (len Wd) → Fin q ⊕ Fin q) I ℂ} (hA : Aᴴ * A = 1)
    (wire : (1 : Matrix I I ℂ) ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank (shores Wd)
      (shores Wd) (currents Wd) (currents Wd) A A)
    {H : Matrix (Index (fun _ => q) Lw) (Index (fun _ => q) Rw) ℂ}
    (hH : H ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank (shores Rw) (shores Lw)
      (currents Rw) (currents Lw) (wordPinChart Rw) (wordPinChart Lw))
    {X : Matrix (Index (fun _ => q) Lw × I) (I × Index (fun _ => q) Lw) ℂ}
    (hX : X ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (Fin.append (shores Wd) (shores Lw)) (Fin.append (shores Lw) (shores Wd))
      (Fin.append (currents Wd) (currents Lw)) (Fin.append (currents Lw) (currents Wd))
      (orderedProductChart A (wordPinChart Lw)) (orderedProductChart (wordPinChart Lw) A))
    {c : ℂ} (hc : c ≠ 0) (hcr : star c = c)
    (hk : ∃ t : D.presentation.field.K, D.presentation.field.complexEmbedding t = c * c) :
    transportCodePassage (c • H)ᴴ X ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (Fin.append (shores Wd) (shores Rw)) (Fin.append (shores Rw) (shores Wd))
      (Fin.append (currents Wd) (currents Rw)) (Fin.append (currents Rw) (currents Wd))
      (orderedProductChart A (wordPinChart Rw)) (orderedProductChart (wordPinChart Rw) A) := by
  have h1 := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_parallel wire hH
  have h2 := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_series
    (by convert orderedProductChart_isometry _ _ hA (wordPinChart_iso Lw)) h1 hX
  have h3 := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_series
    (by convert orderedProductChart_isometry _ _ (wordPinChart_iso Lw) hA) h2
    ((FramedCyclicPresentation.localPalette D period).currentCodeMapBank_parallel (local_adjoint Cy conj keep hH) wire)
  obtain ⟨t, ht⟩ := hk
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [map_zero] at ht
    exact mul_ne_zero hc hc ht.symm
  have h4 := SymPlGH.Evaluation.Odd.Record.currentCodeMapBank_smul _ h3 ht0
  rw [ht] at h4
  convert h4 using 1
  unfold transportCodePassage
  rw [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_smul, hcr, Matrix.smul_kronecker,
    Matrix.kronecker_smul]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]

variable {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)

/-- A leg fits the left letter of its current. -/
theorem legWord_fits (b : Bool) :
    ((shoreKindCharts M).legWord b).Fits
      (.letter (false, (shoreKindCharts M).legCurrent b) : Word (Letter (FramedCyclicPresentation.localPalette D period))) where
  len_eq := rfl
  shores_eq := by
    funext j
    rw [Fin.fin_one_eq_zero j]
    rfl
  currents_eq := by
    funext j
    rw [Fin.fin_one_eq_zero j]
    rfl

theorem legWord_chartOn (b : Bool) : ((shoreKindCharts M).legWord b).chartOn (legWord_fits M b) =
    wordPinChart (.letter (false, (shoreKindCharts M).legCurrent b) :
      Word (Letter (FramedCyclicPresentation.localPalette D period))) := by
  ext z x
  rfl

variable {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  {xfer : FineToLocal D period M.X hl hr}
  {roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n}
  {conj : D.presentation.field.K →+* D.presentation.field.K}
  {keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a)}
  {positive : 0 < q} {d : FineCodeData M.X S.charts.right S.charts.left}
  {pc : (shoreFamily M).Tup bundleSort → ℂ} {hpc : IsPlace M bundleSort pc}
  (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
    (d := d) hpc)

/-- **The passage of a bundle through a leg is a member at the normalized chart and the pin chart of the leg**
(Lemma 15.57): its realisable reading `ν_X⁻¹ (1 ⊗ ρ) R̲_{X,V} (ρ^* ⊗ 1)` is `(1 ⊗ ρ̂) R̲_{X,V} (ρ̂^* ⊗ 1)`. -/
theorem bundleLegOne_mem (lxfer : LocalToFine D period M.X hl hr) (b : Bool) :
    reindexCarrierPassage (legEquiv b) (bundlePassB M xfer roots conj keep positive d B [b]) ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (Fin.append (shores (bundleAmb M (wordLen B.X.word)))
        (shores (.letter (false, (shoreKindCharts M).legCurrent b) :
          Word (Letter (FramedCyclicPresentation.localPalette D period)))))
      (Fin.append (shores (.letter (false, (shoreKindCharts M).legCurrent b) :
          Word (Letter (FramedCyclicPresentation.localPalette D period))))
        (shores (bundleAmb M (wordLen B.X.word))))
      (Fin.append (currents (bundleAmb M (wordLen B.X.word)))
        (currents (.letter (false, (shoreKindCharts M).legCurrent b) :
          Word (Letter (FramedCyclicPresentation.localPalette D period)))))
      (Fin.append (currents (.letter (false, (shoreKindCharts M).legCurrent b) :
          Word (Letter (FramedCyclicPresentation.localPalette D period))))
        (currents (bundleAmb M (wordLen B.X.word))))
      (orderedProductChart (bundleChartA M B) (wordPinChart (.letter (false, (shoreKindCharts M).legCurrent b))))
      (orderedProductChart (wordPinChart (.letter (false, (shoreKindCharts M).legCurrent b))) (bundleChartA M B)) := by
  have h := bundleLeg_tensor_realisable M xfer roots conj keep positive d B lxfer b
  have hb := h.bank ((bundleAmb_fits M (wordLen B.X.word)).tensor (legWord_fits M b))
    ((legWord_fits M b).tensor (bundleAmb_fits M (wordLen B.X.word)))
  rw [WordChart.chartOn_tensor (bundleAmb_fits M (wordLen B.X.word)) (legWord_fits M b),
    WordChart.chartOn_tensor (legWord_fits M b) (bundleAmb_fits M (wordLen B.X.word)), legWord_chartOn,
    shores_tensor, shores_tensor, currents_tensor, currents_tensor] at hb
  have hP : wordPinChart (.letter (false, (shoreKindCharts M).legCurrent b) :
      Word (Letter (FramedCyclicPresentation.localPalette D period))) =
      wordPinChart (.letter (false, (shoreKindCharts M).legCurrent b) :
        Word (Letter (FramedCyclicPresentation.localPalette D period))) * (1 : Matrix (Fin q) (Fin q) ℂ) :=
    (Matrix.mul_one _).symm
  rw [hP, ← orderedProductChart_mul_kronecker, ← orderedProductChart_mul_kronecker]
  apply bank_of_sandwich
  convert hb using 1
  unfold bundleNormReal
  rw [Matrix.kronecker_smul, Matrix.smul_kronecker, Matrix.conjTranspose_smul, star_sqrtNu_inv,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  rw [← sqrtNu_sq M B, mul_inv]

end SymPlGH.Paper.Section15Steps
