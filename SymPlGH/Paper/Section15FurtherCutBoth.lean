module

public import SymPlGH.Paper.Section15Lemma1571ClosedSelector
public import SymPlGH.Paper.Section15FurtherCutSelect
public import SymPlGH.Paper.Section15FurtherCutJoin
public import SymPlGH.Paper.Section15FurtherCutRight
public import SymPlGH.Paper.Section15Lemma1517Assembly

/-! The further cuts by the two numbered centre labels of Lemma 15.69. -/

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
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Family

open SymPlGH.Evaluation.Odd.Codes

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

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wc" => partCFamily M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "ZW" => centreWithProduct M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "JW" => pairLoopsWithProduct M xfer roots conj keep positive d hpc true

set_option quotPrecheck false in
set_option hygiene false in
local notation "ρ" => pieceAction M xfer roots conj keep positive d lxfer hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "DW" => strType q [false, true]

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "GG" => pieceProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "LC" => leftCut M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "NL" => numLeft M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Q₁" => centreLabelFirst M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Q₂" => centreLabelSecond M xfer roots conj keep positive d lxfer hpc R


variable (hper : 2 < period)

local notation "LE" => leftEndProj M xfer roots conj keep positive d lxfer hpc R
local notation "DR" => DoubledNumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R


local notation "RE" => rightEndProj M xfer roots conj keep positive d lxfer hpc R
local notation "NR" => numRight M xfer roots conj keep positive d lxfer hpc R
local notation "CP" => R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
local notation "LL" => liftL M xfer roots conj keep positive d hpc k
local notation "IW" => IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R
local notation "LW" => wordLeft M xfer roots conj keep positive d lxfer hpc R
local notation "A" => frobRegAlg R
local notation "NZ" => NumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R
local notation "INC" => InNumberedC M xfer roots conj keep positive d lxfer Wc R

set_option maxHeartbeats 2000000

/-- Combining the restrictions given by the two traces gives one closed
element on the union of the two supports. -/
theorem numberedFurtherCut_of_selector (O : OuterOpening (shoreFamily M))
    (x : Cs.X pieceSort) {r : ℂ} (hr : r ≠ 0)
    (hR : Codes.ptrR (GG x) = r • leftMulR A (LE (GG x)))
    (hL : Codes.ptrL (CP * GG x * (CP)ᴴ) = r • leftMulR A (RE (GG x)))
    {Q : Matrix (Fin k × DW) (Fin k × DW) ℂ}
    (hQ : FurtherCutSelector M xfer roots conj keep positive d lxfer hpc R hper O x Q) :
    NumberedFurtherCut M xfer roots conj keep positive d lxfer hpc R hper x Q := by
  obtain ⟨hreal, hq, hi, hc, g, hg, hs, hpass⟩ := hQ
  obtain ⟨ht,hadj,hi',hl,hr'⟩ := furtherCut_projection M xfer roots conj keep positive d lxfer hpc R hper
    x hreal hq hi hc
  have hv := furtherCut_left_trace M xfer roots conj keep positive d lxfer hpc R hper x hr hR ht hs
  obtain ⟨hs', hv', -⟩ := piece_selector_right M xfer roots conj keep positive d lxfer hpc R hper
    x _ g ht hg.1 hpass hs hr hL
  obtain ⟨z,hz,hdiag,hz₁,hz₂⟩ := furtherCut_join_supports M xfer roots conj keep positive d lxfer hpc R hper
    O x g _ _ hg rfl rfl hv hv'
  exact ⟨ht,hadj,hi',hl,hr',hc,z,hz,hdiag,hs.trans hz₁.symm,hs'.trans hz₂.symm⟩

/-- The further cuts by the centre at each of the two letters. -/
theorem numberedFurtherCut_both (x : Cs.X pieceSort) {r : ℂ} (hr : r ≠ 0)
    (hR : Codes.ptrR (GG x) = r • leftMulR A (LE (GG x)))
    (hL : Codes.ptrL (CP * GG x * (CP)ᴴ) = r • leftMulR A (RE (GG x)))
    (i : Cs.X centreSortJ) :
    NumberedFurtherCut M xfer roots conj keep positive d lxfer hpc R hper x (Q₁ i) ∧
    NumberedFurtherCut M xfer roots conj keep positive d lxfer hpc R hper x (Q₂ i) := by
  obtain ⟨O⟩ := shoreFamily_outerOpening_nonempty M hpc
  exact ⟨numberedFurtherCut_of_selector M xfer roots conj keep positive d lxfer hpc R hper O x hr hR hL
      (centreLabelFirst_further_selector M xfer roots conj keep positive d lxfer hpc R hper O x i),
    numberedFurtherCut_of_selector M xfer roots conj keep positive d lxfer hpc R hper O x hr hR hL
      (centreLabelSecond_further_selector M xfer roots conj keep positive d lxfer hpc R hper O x i)⟩

end Family

end SymPlGH.Paper.Section15Steps
