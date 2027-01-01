module

public import SymPlGH.Paper.Section15Lemma1571Cell
public import SymPlGH.Paper.Section15PiecesChartSignedPairBuild

/-!
# The numbered summands index the even central blocks bijectively

The summand elements add to the unit. Once they are each identified with an
even block, multiplying the sum by a block counts its occurrences.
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
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Algebra.SuperStar
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid


/-- A family of block units summing to the unit contains every block exactly once. -/
theorem numbered_blocks_equiv_of_sum {A : FinSuperStarAlgebra} (Z : A.EvenBlocks)
    {I : Type} [Fintype I] (p : I → Fin A.N → ℂ) (hs : ∑ i, p i = A.u)
    (hp : ∀ i, ∃ l, p i = Z.z l) : ∃ σ : I ≃ Fin Z.r, ∀ i, p i = Z.z (σ i) := by
  classical
  choose f hf using hp
  have hu (l : Fin Z.r) : ∃! i, f i = l := by
    have he := congrArg (A.mul (Z.z l)) hs
    rw [A.mul_one', A.mul_sum] at he
    simp only [hf, Z.orth] at he
    rw [← Finset.sum_filter, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ] at he
    have hc : (Finset.univ.filter fun i => l = f i).card = 1 := by
      have hcard := smul_left_injective ℂ (Z.ne l) (he.trans (one_smul ℂ _).symm)
      exact_mod_cast hcard
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hc
    have h (j : I) : l = f j ↔ j = i := by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] using
        (show j ∈ (Finset.univ.filter fun i => l = f i) ↔ j ∈ ({i} : Finset I) by rw [hi])
    exact ⟨i, ((h i).mpr rfl).symm, fun j hj => (h j).mp hj.symm⟩
  have hb : Function.Bijective f := ⟨fun i j h => (hu _).unique h rfl, fun l => (hu l).exists⟩
  exact ⟨Equiv.ofBijective f hb, hf⟩

private theorem block_submatrix_sum {I X Y : Type} [Fintype I]
    (p : I → Matrix X X ℂ) (u : Y ≃ X) :
    ∑ i, (p i).submatrix u u = (∑ i, p i).submatrix u u := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.submatrix_apply]

section Cell

open SymPlGH.Paper.Section15 SymPlGH.Evaluation.Odd.Record.RNatCell

variable {q₀ : ℕ} {P : Presentation q₀ q₀} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S₀ : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Yc : RNatCell S₀ C finite)
  (hper : 2 < period)
  {pc : CodeFamily.Tup (shoreFamily Yc.M) bundleSort → ℂ} (hpc : IsPlace Yc.M bundleSort pc)
  {Cs : (jointFamily Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
    hpc)).Coords} {k : ℕ} (Rs : Cs.FrameResolution k) (O : OuterOpening (shoreFamily Yc.M))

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
local notation "Kc" => cutLiftCalc Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc
  hper Rs

set_option quotPrecheck false in
set_option hygiene false in
local notation "BA" => gradeZeroAlgBundle Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Agr" => chart_word_agree_of_inNumberedC Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive
  Yc.d.conjMirror Yc.lxfer hpc Rs O

set_option quotPrecheck false in
set_option hygiene false in
local notation "SFA" => signedFibreAlg Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc
  hper Rs

set_option quotPrecheck false in
set_option hygiene false in
local notation "SEl" => summandElt Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc
  hper Rs


local notation "SW" => zeroAlgSummandWord Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs
local notation "SC" => summandCut Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs

/-- In every system of signed coordinates the numbered summand elements sum to the unit. -/
theorem numbered_summandElt_sum {e : Fin k → ℂ} (hc : NCP e) (hC : InC e)
    (ω : CutSignedCoords (Kc e)) :
    ∑ i, SEl hc.2.1 hc.2.2 hc.1 (Agr hC) ω i = (SFA hc.2.1 hc.2.2 hc.1 (Agr hC) ω).u := by
  have hw : ∑ i, SW i = 1 := by
    unfold zeroAlgSummandWord
    rw [block_submatrix_sum, zeroAlgSummand_sum, Matrix.submatrix_one_equiv]
  have hsc : ∑ i, SC e i = (Kc e).idm [BA] := by
    unfold summandCut
    rw [← Matrix.mul_sum, hw, Matrix.mul_one]
    rfl
  unfold summandElt
  rw [← Matrix.sum_mulVec, block_submatrix_sum, ← map_sum, hsc, ω.id, Matrix.submatrix_one_equiv,
    Matrix.one_mulVec]

/-- Lemma 15.71 identifies the numbered summands with all even central blocks. -/
theorem lemma_15_71_block_equiv {e : Fin k → ℂ} (hc : NCP e) (hC : InC e)
    (ω : CutSignedCoords (Kc e)) (Z : (SFA hc.2.1 hc.2.2 hc.1 (Agr hC) ω).EvenBlocks) :
    ∃ σ : Cs.X centreSortJ ≃ Fin Z.r, ∀ i, SEl hc.2.1 hc.2.2 hc.1 (Agr hC) ω i = Z.z (σ i) := by
  apply numbered_blocks_equiv_of_sum Z _ (numbered_summandElt_sum Yc hper hpc Rs O hc hC ω)
  intro i
  have hsp := signedFibreAlg_special Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc
    hper Rs hc.2.1 hc.2.2 hc.1 (Agr hC) ω
  have hk := signedFibreAlg_blocks_k Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc
    hper Rs hc.2.1 hc.2.2 hc.1 (Agr hC) ω Yc.jFineCut (hostDB_pos Yc) (hostDB_eq_jFineCut_vacuum Yc)
  exact eq_block_of_τ hsp Z (hostDB_pos Yc) (hk Z)
    (summandElt_evenCentral Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc
      hper Rs hc.2.1 hc.2.2 hc.1 (Agr hC) ω i)
    (summandElt_idem Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs hc hC ω i)
    ((summandElt_τ_vacuum Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
      Yc.lxfer hpc hper Rs hc.2.1 hc.2.2 hc.1 (Agr hC) ω Yc.jFineCut i).trans (hostDB_eq_jFineCut_vacuum Yc))

end Cell

end SymPlGH.Paper.Section15Steps
