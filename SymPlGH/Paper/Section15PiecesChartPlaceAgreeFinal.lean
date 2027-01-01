module

public import SymPlGH.Paper.Section15PiecesChartPlaceAgreeInputs
public import SymPlGH.Paper.Section15PiecesChartSummandPlaceBalance

/-!
# Every active pair lies at one common place (Lemma 15.72, Step 8)

The bundled product vanishes on the product of two lifts at different places (`thetaPairBalanceVanishes_holds`), so
every active pair lies at one common place once the lifts cut by `e` are maps of the calculus and ideals for the
bundled product.

* `cutSummand_common_place`: **every active pair lies at one common place** (`hpt′`).

Paper: Lemma 15.72 (Step 8: the lifts are ideals for the bundled product; under `e` each of the two numbered summands
lies in the lift at one place; the two places are one place); Lemma 15.67; (11c); (15.bundlesum).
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
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes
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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (hper : 2 < period)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "HA" => (zeroAlgCode M xfer roots conj keep positive d hpc).H

set_option quotPrecheck false in
set_option hygiene false in
local notation "BA" => gradeZeroAlgBundle M xfer roots conj keep positive d hpc

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option maxHeartbeats 1600000 in
/-- **Every active pair lies at one common place** (Lemma 15.72, Step 8; `hpt′`): at a central projection `e` of
`𝒩` whose two actions agree on the lifts and pass the bundle of `𝔄`, with signed coordinates `ω` of the calculus of
the lifts at `e` and a fine cut, if the parts `Θ′_c` are maps of the lifts and the lifts cut by `e` are ideals for the
bundled product, then for every pair `i, j` on which the chart of `G` cut by `e` is not zero, both summands lie in the
lift at one place `(l, r)`. -/
theorem cutSummand_common_place (O : OuterOpening (shoreFamily M)) {e : Fin k → ℂ}
    (hcp : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (hpass : HMul.hMul (bundleObjectPass R (gradeZeroAlgBundle M xfer roots conj keep positive d hpc))
        (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix HA HA ℂ)) =
      HMul.hMul ((1 : Matrix HA HA ℂ) ⊗ₖ leftMulR (frobRegAlg R) e)
        (bundleObjectPass R (gradeZeroAlgBundle M xfer roots conj keep positive d hpc)))
    (hC : ∀ W : List (LiftObj M xfer roots conj keep positive d hpc),
      wordRight M xfer roots conj keep positive d lxfer hpc R W e = wordLeft M xfer roots conj keep positive d lxfer hpc R W e)
    (ω : CutSignedCoords (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e))
    (hΘ : ∀ l r, O.sort l = false → O.sort r = true →
      IsLiftMap M xfer roots conj keep positive d lxfer hpc hper R (B := BA) (B' := BA)
        (zeroAlgTheta M xfer roots conj keep positive d lxfer hpc R O l r))
    (hI : ZeroAlgThetaCutIdeal M xfer roots conj keep positive d lxfer hpc R O e)
    (cF : FineCut d) {g : ℕ} (hg0 : 0 < g) (hg : (cF.vacuum.V.dB : ℂ) = g)
    {G : Matrix (Fin k × strType q [false, true]) (Fin k × strType q [false, true]) ℂ} :
    ∀ i j : Cs.X centreSortJ, (∃ a ∈ chartDomain M xfer roots conj keep positive d lxfer hpc R e i j,
      pieceChartN M xfer roots conj keep positive d lxfer hpc R e G a ≠ 0) →
    ∃ l r, O.sort l = false ∧ O.sort r = true ∧
      CutSummandAtPlace M xfer roots conj keep positive d lxfer hpc R O e i l r ∧
        CutSummandAtPlace M xfer roots conj keep positive d lxfer hpc R O e j l r :=
  cutSummand_common_place_of_readings M xfer roots conj keep positive d lxfer hpc hper R hcp.2.1 hcp.2.2 hcp.1 hC ω O
    hcp hpass (thetaPairBalanceVanishes_holds M xfer roots conj keep positive d lxfer hpc R O) hΘ hI cF hg0 hg

end SymPlGH.Paper.Section15Steps
