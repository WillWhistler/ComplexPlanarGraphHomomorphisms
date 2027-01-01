module

public import SymPlGH.Paper.Section15Lemma1571ClosedFull

/-!
# The two numbered summands of a piece in Lemma 15.71

Under the given cut, exactly one ordered pair of centre labels fixes the
piece at its first and second letters.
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

/-- A unique active pair gives a unique pair satisfying any equivalent condition. -/
theorem existsUnique_pair_of_active_iff {ι κ : Type*} {active between : ι → κ → Prop}
    (hiff : ∀ i j, active i j ↔ between i j)
    (hu : ∀ i j i' j', active i j → active i' j' → i = i' ∧ j = j')
    (hex : ∃ i j, active i j) : ∃! p : ι × κ, between p.1 p.2 := by
  obtain ⟨i, j, hij⟩ := hex
  refine ⟨(i, j), (hiff i j).mp hij, ?_⟩
  rintro ⟨x, y⟩ hxy
  obtain ⟨hx, hy⟩ := hu x y i j ((hiff x y).mpr hxy) hij
  exact Prod.ext hx hy

section Cell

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

section Generic

variable {q₀ : ℕ} {P : Presentation q₀ q₀} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S₀ : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Yc : RNatCell S₀ C finite)
  (hper : 2 < period)
  {pc : CodeFamily.Tup (shoreFamily Yc.M) bundleSort → ℂ} (hpc : IsPlace Yc.M bundleSort pc)
  {Cs : (jointFamily Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
    hpc)).Coords} {k : ℕ} (Rs : Cs.FrameResolution k) (O : OuterOpening (shoreFamily Yc.M))

set_option maxHeartbeats 1500000 in
/-- Extract the unique pair of fixing centre labels from the closed statement at any cell. -/
theorem Lemma1571PrintedClosed.existsUnique_between
    (h : Lemma1571PrintedClosed Yc hper hpc Rs O)
    (x : Cs.X pieceSort) (e : Fin k → ℂ) (hc : NCP e) (hC : InC e)
    (hdiag : CDS hper e) (hne : LCt e (GG x) ≠ 0) :
    ∃! p : Cs.X centreSortJ × Cs.X centreSortJ,
      Q₁c p.1 * LCt e (GG x) = LCt e (GG x) ∧ Q₂c p.2 * LCt e (GG x) = LCt e (GG x) := by
  obtain ⟨⟨_, _, _, _, _, i, j, ha, _⟩, hiff, hu⟩ := h x e hc hC hdiag hne
  exact existsUnique_pair_of_active_iff hiff hu ⟨i, j, ha⟩

end Generic

open SymPlGH.Assembly.OuterJoin

set_option maxHeartbeats 1500000 in
/-- The unique ordered pair in Lemma 15.71 for every cell of the printed presentation. -/
theorem lemma_15_71_printed_unique_between :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
      (_ : D.ConjugationRoots)
      (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
      [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (Yc : RNatCell S C finite)
      {pc : CodeFamily.Tup (shoreFamily Yc.M) bundleSort → ℂ} (hpc : IsPlace Yc.M bundleSort pc)
      {Cs : (jointFamily Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive
        Yc.d.conjMirror hpc)).Coords} {k : ℕ} (Rs : Cs.FrameResolution k) (O : OuterOpening (shoreFamily Yc.M))
      (x : Cs.X pieceSort) (e : Fin k → ℂ), NCP e →
      InNumberedC Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer
        (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc) Rs O e →
      CDS (two_lt_two_pow hs) e → LCt e (GG x) ≠ 0 →
        ∃! p : Cs.X centreSortJ × Cs.X centreSortJ,
          Q₁c p.1 * LCt e (GG x) = LCt e (GG x) ∧ Q₂c p.2 * LCt e (GG x) = LCt e (GG x) := by
  intro q P Rp D s C hs finite roots pair _ _ S Yc pc hpc Cs k Rs O
  exact Lemma1571PrintedClosed.existsUnique_between Yc (two_lt_two_pow hs) hpc Rs O
    (lemma_15_71_printed_full_of_printed_closed C hs finite roots pair S Yc hpc Rs O)

end Cell


end SymPlGH.Paper.Section15Steps
