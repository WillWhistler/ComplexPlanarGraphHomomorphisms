module

public import SymPlGH.Paper.Section15FurtherCutBoth
public import SymPlGH.Paper.Section15FurtherCutAgree
public import SymPlGH.Paper.Section15GramAllBasesCell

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

/-- Both conclusions at a numbered piece, including its restrictions to the
minimal central blocks on each side. -/
def NumberedFurtherCutFull (x : Cs.X pieceSort) (Q : Matrix (Fin k × DW) (Fin k × DW) ℂ) : Prop :=
  NumberedFurtherCut M xfer roots conj keep positive d lxfer hpc R hper x Q ∧
  ∀ e, (frobNumberingAlgebra R).IsCentralProj e →
    (∀ e', (frobNumberingAlgebra R).IsCentralProj e' → (frobNumberingAlgebra R).Le e' e → e' = 0 ∨ e' = e) →
    (NL e * (Q * GG x) ≠ 0 → NL e * (Q * GG x) = NL e * GG x) ∧
    (NR e * (Q * GG x) ≠ 0 → NR e * (Q * GG x) = NR e * GG x)

theorem numberedFurtherCutFull_of_cut {x : Cs.X pieceSort} {Q : Matrix (Fin k × DW) (Fin k × DW) ℂ}
    (h : NumberedFurtherCut M xfer roots conj keep positive d lxfer hpc R hper x Q) :
    NumberedFurtherCutFull M xfer roots conj keep positive d lxfer hpc R hper x Q :=
  ⟨h, numberedFurtherCut_agree M xfer roots conj keep positive d lxfer hpc R hper h⟩

end Family

section Cells

open SymPlGH.Assembly.OuterJoin SymPlGH.Paper.Section15 SymPlGH.Evaluation.Odd.Record.RNatCell

set_option maxHeartbeats 4000000 in
/-- Lemma 15.69, the further cut by either insertion of the centre. -/
theorem furtherCut_at_cell :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
      (_ : D.ConjugationRoots)
      (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
      [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
      {pc : CodeFamily.Tup (shoreFamily cell.M) bundleSort → ℂ} (hpc : IsPlace cell.M bundleSort pc)
      {Cs : (jointFamily cell.lxfer (partCFamily cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive
        cell.d.conjMirror hpc)).Coords} {k : ℕ} (Rs : Cs.FrameResolution k) (x : Cs.X pieceSort) (i : Cs.X centreSortJ),
      NumberedFurtherCutFull cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive cell.d.conjMirror cell.lxfer
          hpc Rs (two_lt_two_pow hs) x
        (centreLabelFirst cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive cell.d.conjMirror cell.lxfer
          hpc Rs i) ∧
      NumberedFurtherCutFull cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive cell.d.conjMirror cell.lxfer
          hpc Rs (two_lt_two_pow hs) x
        (centreLabelSecond cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive cell.d.conjMirror cell.lxfer
          hpc Rs i) := by
  intro q P Rp D s C hs finite roots pair _ _ S cell pc hpc Cs k Rs x i
  have hr : (cell.hostDB : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hostDB_pos cell).ne'
  obtain ⟨hR,hL,-⟩ := RNatCell.lemma_15_69_full.2 C hs finite roots pair S cell hpc Rs x
  obtain ⟨h₁,h₂⟩ := numberedFurtherCut_both cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive cell.d.conjMirror cell.lxfer
          hpc Rs (two_lt_two_pow hs) x hr hR hL i
  exact ⟨numberedFurtherCutFull_of_cut cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive cell.d.conjMirror cell.lxfer
          hpc Rs (two_lt_two_pow hs) h₁,
    numberedFurtherCutFull_of_cut cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive cell.d.conjMirror cell.lxfer
          hpc Rs (two_lt_two_pow hs) h₂⟩

/-- Lemma 15.69, the trace, Gram and end-projection assertions together with
the realisable further cuts on the first and second letters. -/
theorem lemma_15_69_with_further_cuts :
    (type_of% @RNatCell.lemma_15_69_full ∧ type_of% @pieces_b_gram_all) ∧ type_of% @furtherCut_at_cell :=
  ⟨lemma_15_69_all_bases, @furtherCut_at_cell⟩

/-- **Lemma 15.69 (Step 6: the counts).** The printed statement: `SymPlGH.Paper.Section15Steps.lemma_15_69_with_further_cuts`. -/
alias _root_.SymPlGH.Paper.Section15.RNatCell.pieces_b_bundle := SymPlGH.Paper.Section15Steps.lemma_15_69_with_further_cuts

end Cells



end SymPlGH.Paper.Section15Steps
