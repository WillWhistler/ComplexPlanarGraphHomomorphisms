module

public import SymPlGH.Paper.Section15Lemma1575AssemblyDefs

/-!
# Lemma 15.75 · Agreement of a numbered cut on the chart bundle

The cut lies in the numbered algebra, so its left multiplication is natural
for passage through every bundle. Specializing to the grade-zero pair
identifies the two actions used by the chart.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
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
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

variable {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords}
  {k : ℕ} (R : Cs.FrameResolution k)

local notation "Wc" => partCFamily M xfer roots conj keep positive d hpc
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc
local notation "U₀" => bundleJointCarrier lxfer Wc Z₀

/-- A numbered cut is a central projection whose two actions on the chart bundle agree. -/
theorem chart_string_agreement (O : OuterOpening (shoreFamily M)) {k₀ e : Fin k → ℂ}
    (h : IsNumberedCutUnder M xfer roots conj keep positive d lxfer Wc R O k₀ e) :
    IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e ∧
      leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (Z₀).L (Z₀).L ℂ) =
        SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R U₀) e := by
  obtain ⟨hc, hp⟩ := (inNumberedC_iff M xfer roots conj keep positive d lxfer Wc R O e).mp h.1
  exact ⟨⟨hc, h.2.2.1, h.2.1⟩, ((agree_iff_passNatural R U₀ e hc).mpr (hp Z₀)).symm⟩

end SymPlGH.Paper.Section15Steps
