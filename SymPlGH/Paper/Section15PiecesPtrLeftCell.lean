module

public import SymPlGH.Paper.Section15PiecesPartialTraces1572
public import SymPlGH.Paper.Section15PiecesCarriedTrace

/-!
# The closure of a piece from the left at a cell

At a cell, for every numbering of the family of Lemma 15.67(a), the partial trace over the doubled wire of a piece
`G = Θ_x`, carried to `Vᵛ V ⊗ 𝒩` by the passage of `𝒩` through the doubled wire, is `d L_(sp)`, with `d` the residual
dimension (the block dimension of the host of the cell) and `sp` the right end projection of `G` (`pieceProj_ptrLeft`).

Paper: Lemma 15.72 (the right weight of a piece); Lemma 15.17(b), Step 6 (the other partial trace).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15

namespace RNatCell

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Decision.Spaces.Pair SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Record
  SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Odd.Selection SymPlGH.Evaluation.Symmetric
open SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Evaluation.Odd.Record.RNatCell SymPlGH.Paper.Section15Steps

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q₀ : ℕ} {P : Presentation q₀ q₀} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S₀ : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Yc : RNatCell S₀ C finite)

set_option quotPrecheck false

set_option hygiene false in
local notation "ZB" => centreCutBlocks (FineCut.centreCutCopiesAt Yc.jFineCut)

variable (hper : 2 < period) (Hg : CellLetterData Yc Yc.gradeWordCode Yc.gradeLetterPasses)
  (Hz : CellLetterData Yc (zWordCode Yc) (centreLetterPasses Yc)) (comp : Fin 2 → CellSortCode Yc) (kc : Fin 2 → ℕ)
  (Dd : ∀ j, CellDiagData Yc (Yc.cellSorts Hg Hz comp (.comp j)).K (Yc.cellSorts Hg Hz comp (.comp j)).Pw (kc j))

set_option hygiene false in
local notation "DtS" => cellCodes Yc (Yc.sortsLeftD hper (Yc.cellSorts Hg Hz comp) kc Dd)

set_option hygiene false in
local notation "Fq" => jointFamily Yc.lxfer
  (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc)

set_option hygiene false in
local notation "Gp" => pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc R x

/-- **The closure of a piece from the left is `d` times its right end projection** (Lemma 15.72, the right weight;
Lemma 15.17(b), Step 6, the other partial trace): at a cell, the partial trace over the doubled wire of the piece
`G = Θ_x` carried to `Vᵛ V ⊗ 𝒩` by the passage is `d L_(sp)`, with `sp` the right end projection of `G`. -/
theorem pieceProj_ptrLeft (L : CrossLaws (DtS)) (a : Fin (ZB).r)
    {pc : CodeFamily.Tup (shoreFamily Yc.M) bundleSort → ℂ} (hpc : IsPlace Yc.M bundleSort pc)
    {Cs : (Fq).Coords} {k : ℕ} (R : Cs.FrameResolution k) (x : Cs.X pieceSort) :
    SymPlGH.Evaluation.Odd.Codes.ptrL
      (R.carrierPass (doubledCarrier Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc) *
        Gp * (R.carrierPass (doubledCarrier Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
          Yc.lxfer hpc))ᴴ) =
      (Yc.hostDB : ℂ) • leftMulR (frobRegAlg R)
        (rightEndProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc R (Gp)) :=
  pieceProj_ptrLeft_of (Nat.cast_ne_zero.mpr (hostDB_pos Yc).ne') (by simp)
    (carriedTrace_mul_self Yc hper Hg Hz comp kc Dd L a hpc) (pieceAction_natural_cell Yc hpc) x

end RNatCell

end SymPlGH.Paper.Section15
