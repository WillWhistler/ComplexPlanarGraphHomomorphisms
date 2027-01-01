module

public import SymPlGH.Paper.Section15DualLegCornerBraid
public import SymPlGH.Paper.Section15BundlesLabelsActCoarse

/-!
# Lemma 15.17(a), `J′`: the cut passages of the object of a bundle are natural for the coarse codes

For a bundle, the cut passage `c_T` of its object through the string `T` returning to the place, at every string of
legs `T`, is natural for the passage of every coarse code `c` through the object and through `𝒪 ⊗ T`
(`cutCompAt_code`): the Yang–Baxter relation of the further list `![c]` (`cutCompAt_rho_braid`) read at the code `c`.

Paper: Lemma 15.17(a); Lemma 15.43, (L3); Lemmas 15.56, 15.68.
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
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : SymPlGH.Evaluation.Odd.Record.ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period}
  {finite : C.HasFiniteRawType} [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]
  (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} {hpc : IsPlace M bundleSort pc}
  (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
    (d := d) hpc) (c : Bool)

/-- **The cut passage of the object of a bundle through `𝒪 ⊗ T` is natural for the coarse codes**, at every string
of legs `T`: for every coarse code `c`, `c_T` commutes with the passage of `c` through the object and then through
`𝒪 ⊗ T`, and through `𝒪 ⊗ T` and then the object. -/
theorem cutCompAt_code (T : List Bool) :
    CommutesPass (successiveCarrierPassage (objCodePass M xfer roots conj keep positive d B c)
        (((SymPlGH.Paper.Section15.tupCarrier (shoreFamily M) bundleSort).tensor
          ((shoreKindCharts M).strCarrier T)).pass c))
      (successiveCarrierPassage (((SymPlGH.Paper.Section15.tupCarrier (shoreFamily M) bundleSort).tensor
          ((shoreKindCharts M).strCarrier T)).pass c) (objCodePass M xfer roots conj keep positive d B c))
      (cutComp d B.X.word B.X.incl (finePassOf (Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc T))
        (returning (shoreKindCharts M) bundleSort pc T)) := by
  have h : CommutesPass (successiveCarrierPassage (objRhoOf M d B.X.word B.X.incl ![c])ᴴ
        (longStrPass (shoreKindCharts M) bundleSort ![c] T))
      (successiveCarrierPassage (longStrPass (shoreKindCharts M) bundleSort ![c] T)
        (objRhoOf M d B.X.word B.X.incl ![c])ᴴ)
      (cutComp d B.X.word B.X.incl (finePassOf (Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc T))
        (returning (shoreKindCharts M) bundleSort pc T)) :=
    cutCompAt_rho_braid M xfer roots conj keep positive d ![c] hpc B.X
      (GradeZeroRange.longer_keepsAll M xfer roots conj keep positive d bundleSort ![c] hpc B.X) T
  rw [longStrPass_one, objRhoOf_one, successive_reindexLabel, successive_reindexLabel] at h
  exact commutesPass_of_reindexLabel _ h

end SymPlGH.Paper.Section15Steps
