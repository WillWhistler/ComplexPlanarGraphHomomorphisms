module

public import SymPlGH.Paper.Section15Lemma1571UniqueBetween
public import SymPlGH.Paper.Section15Lemma1571ClosedBlocks

/-!
# Lemma 15.71 with the unique pair of numbered summands

At the same cell, place and numbering, the closed-diagram theorem supplies the
chart and dimension formula, the numbered summands index the even central blocks
bijectively, and a unique ordered pair of labels fixes each nonzero cut piece.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Algebra.SuperStar
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

open SymPlGH.Paper.Section15 SymPlGH.Evaluation.Odd.Record.RNatCell

set_option quotPrecheck false in
set_option hygiene false in
local notation "NCP" => IsNumCentralProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer
  hpc Rs

set_option quotPrecheck false in
set_option hygiene false in
local notation "InC" => InNumberedC Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer
  (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc) Rs O

set_option quotPrecheck false in
set_option hygiene false in
local notation "CDS" h:max e:max => ClosedLiftDiagramsScalarOn Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
  Yc.lxfer hpc h Rs e

set_option quotPrecheck false in
set_option hygiene false in
local notation "GG" => pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs

set_option quotPrecheck false in
set_option hygiene false in
local notation "LCt" => leftCut Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs

set_option quotPrecheck false in
set_option hygiene false in
local notation "Q₁c" => centreLabelFirst Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer
  hpc Rs

set_option quotPrecheck false in
set_option hygiene false in
local notation "Q₂c" => centreLabelSecond Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer
  hpc Rs

set_option quotPrecheck false in
set_option hygiene false in
local notation "Kc" => cutLiftCalc Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc
  (two_lt_two_pow hs) Rs

set_option quotPrecheck false in
set_option hygiene false in
local notation "Agr" => chart_word_agree_of_inNumberedC Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive
  Yc.d.conjMirror Yc.lxfer hpc Rs O

set_option quotPrecheck false in
set_option hygiene false in
local notation "SFA" => signedFibreAlg Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc
  (two_lt_two_pow hs) Rs

set_option quotPrecheck false in
set_option hygiene false in
local notation "SEl" => summandElt Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc
  (two_lt_two_pow hs) Rs

open SymPlGH.Assembly.OuterJoin

set_option maxHeartbeats 1500000 in
/-- Lemma 15.71 at the printed presentation. The block bijection holds for every
numbered central projection. The fixing pair is unique at each nonzero piece
under the printed closed-diagram hypothesis. -/
theorem lemma_15_71_printed_full_blocks_and_unique :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
      (_ : D.ConjugationRoots)
      (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
      [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (Yc : RNatCell S C finite)
      {pc : CodeFamily.Tup (shoreFamily Yc.M) bundleSort → ℂ} (hpc : IsPlace Yc.M bundleSort pc)
      {Cs : (jointFamily Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive
        Yc.d.conjMirror hpc)).Coords} {k : ℕ} (Rs : Cs.FrameResolution k) (O : OuterOpening (shoreFamily Yc.M)),
      (Lemma1571PrintedClosed Yc (two_lt_two_pow hs) hpc Rs O ∧
       ∀ (e : Fin k → ℂ) (hc : NCP e) (hC : InC e)
         (ω : CutSignedCoords (Kc e))
         (Z : (SFA hc.2.1 hc.2.2 hc.1 (Agr hC) ω).EvenBlocks),
         ∃ σ : Cs.X centreSortJ ≃ Fin Z.r, ∀ i,
           SEl hc.2.1 hc.2.2 hc.1 (Agr hC) ω i = Z.z (σ i)) ∧
      ∀ (x : Cs.X pieceSort) (e : Fin k → ℂ), NCP e →
        InC e → CDS (two_lt_two_pow hs) e → LCt e (GG x) ≠ 0 →
          ∃! p : Cs.X centreSortJ × Cs.X centreSortJ,
            Q₁c p.1 * LCt e (GG x) = LCt e (GG x) ∧ Q₂c p.2 * LCt e (GG x) = LCt e (GG x) := by
  intro q P Rp D s C hs finite roots pair _ _ S Yc pc hpc Cs k Rs O
  have h := lemma_15_71_printed_full_of_printed_closed C hs finite roots pair S Yc hpc Rs O
  exact ⟨⟨h, fun e hc hC ω Z => lemma_15_71_block_equiv Yc (two_lt_two_pow hs) hpc Rs O hc hC ω Z⟩,
    Lemma1571PrintedClosed.existsUnique_between Yc (two_lt_two_pow hs) hpc Rs O h⟩


end SymPlGH.Paper.Section15Steps
