module

public import SymPlGH.Paper.Section15PiecesChartPairClosed
public import SymPlGH.Paper.Section15PiecesChartProductLift

/-!
# Unit of the unscaled chart product

The grade-zero projection fixes the all-ones vector in each factor. Its
tensor square therefore fixes the unit of the pair product. Compressing
gives both unit laws, and the raw unit lifts by rule (L2).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

section Units

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette Hc S T} {CR : MaskedHadamardClassNumbering Hc S}
  {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)
  {K : Type} [Fintype K] [DecidableEq K]

private theorem chart_gradePair_ones :
    ((gradeZeroProj d (loopWord true) ⊗ₖ gradeZeroProj d (loopWord true)).submatrix
      (pairSplit d true) (pairSplit d true)) *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1 := by
  funext y
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, mul_one]
  let P := gradeZeroProj d (loopWord true)
  let e := pairSplit d true
  rw [Fintype.sum_equiv e _ (fun p => P (e y).1 p.1 * P (e y).2 p.2) (fun _ => rfl),
    Fintype.sum_prod_type]
  simp only [P, ← Finset.mul_sum, gradeZeroProj_row_sum, mul_one]

/-- The compressed all-ones vector is a left unit for the chart product. -/
theorem chart_pairsMul₀_left_unit {ι : Matrix (stringWire d (pairWord true)) K ℂ}
    (hι : ιᴴ * ι = 1)
    (hp : ι * ιᴴ = (gradeZeroProj d (loopWord true) ⊗ₖ gradeZeroProj d (loopWord true)).submatrix
      (pairSplit d true) (pairSplit d true)) :
    pairsMul₀ d true ι * insertLeftUnit (pairsUnit₀ d true ι) = 1 :=
  compress_left_unit hι hp (chart_gradePair_ones d) (pairsMul_ones_left true)

/-- The same compressed vector is a right unit. -/
theorem chart_pairsMul₀_right_unit {ι : Matrix (stringWire d (pairWord true)) K ℂ}
    (hι : ιᴴ * ι = 1)
    (hp : ι * ιᴴ = (gradeZeroProj d (loopWord true) ⊗ₖ gradeZeroProj d (loopWord true)).submatrix
      (pairSplit d true) (pairSplit d true)) :
    pairsMul₀ d true ι * insertRightUnit (pairsUnit₀ d true ι) = 1 :=
  compress_right_unit hι hp (chart_gradePair_ones d) (pairsMul_ones_right true)

end Units

open SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Structure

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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "ZPair" => zeroAlgPairBundle M xfer roots conj keep positive d hpc

/-- The unscaled unit is itself a map of `𝔉₀`. -/
theorem chartUnit_F0 :
    F0Map (unitBundle M xfer roots conj keep positive d hpc).X (ZPair).X
      (pairsUnit₀ d true (ZPair).X.incl) := by
  have h := F0Map.of_raw xfer conj keep (unitBundle M xfer roots conj keep positive d hpc).X
    (ZPair).X (pairOnes_fineMap true)
  refine (congrArg _ ?_).mpr h
  exact (Matrix.mul_one (pairsUnit₀ d true (ZPair).X.incl)).symm

/-- Rule (L2) lifts the unscaled unit to the bundle of the two grade-zero factors. -/
theorem chartUnitLift_exists :
    ∃ ul : Matrix (ZPair).L (unitBundle M xfer roots conj keep positive d hpc).L ℂ,
      IsLiftOf (unitBundle M xfer roots conj keep positive d hpc).base (ZPair).base
        (pairsUnit₀ d true (ZPair).X.incl) ul := by
  have hR := Corner.stringPass_capConcat M (transfer_finitePowerRays M xfer roots conj keep positive 0 0)
  have hC := Corner.colCut_capConcat_place M xfer roots conj keep positive
  obtain ⟨ul, hul, _⟩ := (Corner.bothSides_rule_L2 M xfer roots conj keep positive d hR hC hpc
    (unitBundle M xfer roots conj keep positive d hpc).base (ZPair).base).1 _
      (chartUnit_F0 M xfer roots conj keep positive d hpc)
  exact ⟨ul, hul⟩

end SymPlGH.Paper.Section15Steps
