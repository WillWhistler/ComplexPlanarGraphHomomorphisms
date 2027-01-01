module

public import SymPlGH.Paper.Section15ChartActionNaturalString
public import SymPlGH.Paper.Section15PrintedFamilyLiftPositivity
public import SymPlGH.Paper.Section15BundlesLabelsActActual

/-!
# Realisability of the chart action on the doubled wire

Read the action between strings of legs through the realisation of the bundle.
Changing to its normalized word chart introduces a nonzero scalar.
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces
open scoped Matrix Kronecker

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

local notation "DW" => KindCharts.legString (shoreKindCharts M) [false, true]

private theorem chart_bundle_factor (hpc : IsPlace M bundleSort pc)
    (Z : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc)
    (X : Matrix (Fin q × Fin q)
      (((shoreFamily M).Tup bundleSort × strType q (realPow (wordLen Z.X.word))) × (Fin q × Fin q)) ℂ)
    (hX : ((bundleChart M (wordLen Z.X.word)).tensor (doubledWC M)).Realisable (doubledWC M) X)
    {κ : ℂ} (hκ : κ ≠ 0) {υ : Matrix (Fin q × Fin q) (Z.L × (Fin q × Fin q)) ℂ}
    (hυ : υ = κ • (X * (bundleRho M Z ⊗ₖ (1 : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)))) :
    ∃ c : ℂ, c ≠ 0 ∧ ((bundleWC M Z).tensor (doubledWC M)).Realisable (doubledWC M) (c • υ) := by
  have hbank := bundleAct_mem_of_factor M Z (doubledWC M)
    (doubledWC_wire M positive (C := C)) (doubledAmb_fits M) X hX hκ hυ
  refine ⟨(κ * (Real.sqrt (bundleNu M Z) : ℂ))⁻¹, inv_ne_zero (mul_ne_zero hκ (sqrtNu_ne M Z)), ?_⟩
  have hfit : (bundleWC M Z).Fits (bundleAmb M (wordLen Z.X.word)) := ⟨rfl, rfl, rfl⟩
  have he : (bundleWC M Z).chartOn hfit = bundleChartA M Z := by rfl
  refine WordChart.realisable_of_bank (hfit.tensor (doubledAmb_fits M)) (doubledAmb_fits M) ?_
  rw [WordChart.chartOn_tensor hfit (doubledAmb_fits M), shores_tensor, currents_tensor, he]
  exact hbank

omit [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] in
private theorem chart_reindex_action {L : Type} [Fintype L] [DecidableEq L]
    (W : WordChart (FramedCyclicPresentation.localPalette D period) L)
    {υ : Matrix (Fin q × Fin q) (L × (Fin q × Fin q)) ℂ}
    (hυ : (W.tensor (doubledWC M)).Realisable (doubledWC M) υ) :
    (W.tensor DW).Realisable DW (υ.submatrix (fun p => (p.1, p.2.1)) (Prod.map id fun p => (p.1, p.2.1))) := by
  have h := (hυ.reindex_in ((Equiv.refl L).prodCongr (doubledLegEquiv q).symm)).reindex_out
    (doubledLegEquiv q).symm
  have he : (doubledWC M).reindex (doubledLegEquiv q).symm = DW := by
    unfold doubledWC WordChart.reindex
    congr 1
  rw [tensor_reindex_right, he] at h
  exact h

/-- The unnumbered action of the chart object is realisable, up to a nonzero
scalar, from the normalized bundle chart beside the doubled wire. -/
theorem chartAction_word_realisable (hpc : IsPlace M bundleSort pc) :
    ∃ c : ℂ, c ≠ 0 ∧
      ((bundleWC M (zeroAlgPairBundle M xfer roots conj keep positive d hpc)).tensor DW).Realisable
        DW (c • chartAction M xfer roots conj keep positive d hpc) := by
  let Z := zeroAlgPairBundle M xfer roots conj keep positive d hpc
  let υ := liftPairAct Z.base (pairHatAct d true (chartIncl M xfer roots conj keep positive d hpc))
  have hυ := act_eq_pairRead M (chartRealStr M xfer roots conj keep positive d hpc)
    (chartActString M xfer roots conj keep positive d hpc)
    (chartReal M xfer roots conj keep positive d hpc) υ
    (fun o l i => chartAction_eq_chartActString M xfer roots conj keep positive d hpc o i l)
  rw [chartActString, pairRead_smul, Matrix.smul_mul] at hυ
  have hs := inv_ne_zero (chartActScale_ne M xfer roots conj keep positive d hpc)
  have hread := pairRead_realisable M xfer roots conj keep positive _
    (chartActRaw_realisable M xfer roots conj keep positive d hpc)
  obtain ⟨c, hc, hact⟩ := chart_bundle_factor M xfer roots conj keep positive d hpc Z _ hread hs hυ
  have hreindex := chart_reindex_action M (bundleWC M Z) hact
  refine ⟨c, hc, hreindex.of_eq ?_⟩
  rfl

end SymPlGH.Paper.Section15Steps
