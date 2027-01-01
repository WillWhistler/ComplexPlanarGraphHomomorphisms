module

public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedSortedIota
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedBundleCarried
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedLiftLaws
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortsBundleLeft
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortsRelationsDiag
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellPin.Notation

/-!
# The laws of the lift read with the points of positive rank in the word (Section 15)

See Section 15.

For a full-power representative `G` of the passage of the frame, the lift of `G` through the presentation of the
frame with the pairs, read with the points of the pairs of positive rank in the word (`sortedWordEquiv`):
* `FrameChain.adjoinedLift_sorted_idem`: is idempotent (`adjoinedLift_idem`);
at the codes of the cell with the comparison codes on their pin-summed sub-codes (`sortsLeftD`), for coordinates
ranking the comparison codes positively:
* `RNatCell.sortsLeftD_lift_tailConst`: the lift commutes with the left multiplications by the elements that do not
  depend on the pairs of positive rank (`adjoinedLift_comm_adjoinedTailConst`, `RelLeft` at the bundle codes);
* `RNatCell.sortsLeftD_lift_sorted_iota`: the lift so read commutes with the regular projection of the frame with the
  bundle pairs (`adjoinedLift_sorted_iota`);
* `RNatCell.sortsLeftD_lift_sorted_idem`: the lift so read is idempotent.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 1024

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd SymPlGH.Decision.Spaces
open scoped Kronecker

namespace FrameChain

variable (F : CodeFamily Bool) {τ : Type} [Fintype τ] [DecidableEq τ] (G : FrobCodeFamily τ)
  (M : FrobMixedCrossing F.toFrob G) (C : (F.toFrob.sum G M).Coords) (O : OuterOpening F)
  {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)] (Pcar : ∀ a, F.Carrier (Yl a))
  {I : τ → Type} [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)] (emb : ∀ t, Matrix (I t) (G.code t).H ℂ)
  (lw : τ → Word L) (eI : ∀ t, I t ≃ (F.X false × F.X true) × Fine.wordTy Yl (lw t))
  {Y : Type} [Fintype Y] [DecidableEq Y]
  {k' : ℕ} (R'' : C.FrameResolution k') {c : Matrix (Y × C.frameCode.H) (C.frameCode.H × Y) ℂ}
  {Jp : Matrix (Fin k' × Y) (Fin k' × Y) ℂ} {Gm : Matrix (C.frameCode.H × Y) (C.frameCode.H × Y) ℂ}

/-- **The lift of a full-power representative, read with the points of positive rank in the word, is idempotent.** -/
theorem adjoinedLift_sorted_idem (hemb : ∀ t, (emb t)ᴴ * emb t = 1)
    (hG : Record.FullPowerRep C.fullMul c R''.ι Jp Gm) :
    (adjoinedLift F G M C O Pcar emb lw eI Gm).submatrix
        (sortedWordEquiv F O C.RankZero (Fine.wordTy Yl (newCellWord F G M C lw)) Y)
        (sortedWordEquiv F O C.RankZero (Fine.wordTy Yl (newCellWord F G M C lw)) Y) *
      (adjoinedLift F G M C O Pcar emb lw eI Gm).submatrix
        (sortedWordEquiv F O C.RankZero (Fine.wordTy Yl (newCellWord F G M C lw)) Y)
        (sortedWordEquiv F O C.RankZero (Fine.wordTy Yl (newCellWord F G M C lw)) Y) =
      (adjoinedLift F G M C O Pcar emb lw eI Gm).submatrix
        (sortedWordEquiv F O C.RankZero (Fine.wordTy Yl (newCellWord F G M C lw)) Y)
        (sortedWordEquiv F O C.RankZero (Fine.wordTy Yl (newCellWord F G M C lw)) Y) := by
  rw [Matrix.submatrix_mul_equiv, adjoinedLift_idem F G M C O Pcar emb lw eI R'' hemb hG]

end FrameChain

end SymPlGH.Evaluation.Odd.Codes

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (hper : 2 < period) (sc : RNatSort → CellSortCode Y) (kc : Fin 2 → ℕ)
  (Dd : ∀ j, CellDiagData Y (sc (.comp j)).K (sc (.comp j)).Pw (kc j))
  (L : CrossLaws (cellCodes Y (Y.sortsLeftD hper sc kc Dd)))
  {Cd : (openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).family.Coords} {k' : ℕ}
  (R' : Cd.FrameResolution k') {Wt : Type} [Fintype Wt] [DecidableEq Wt]
  {c : Matrix (Wt × Cd.frameCode.H) (Cd.frameCode.H × Wt) ℂ} {Jp : Matrix (Fin k' × Wt) (Fin k' × Wt) ℂ}
  {Gm : Matrix (Cd.frameCode.H × Wt) (Cd.frameCode.H × Wt) ℂ}

open scoped Notation.NY_3 Notation.YB Notation.PcY Notation.CBaseY Notation.TAY_4 Notation.eI_emb

set_option hygiene false in
local notation "XL" => FrameChain.adjoinedLift S.outer (NY).G (NY).mixed Cd Y.O (PcY) (emb)
  (fun t => (CBaseY) (sc t).U) (eI) Gm

set_option hygiene false in
local notation "XS" => (XL).submatrix (sortedWordEquiv S.outer Y.O Cd.RankZero (TAY) Wt)
  (sortedWordEquiv S.outer Y.O Cd.RankZero (TAY) Wt)

set_option hygiene false in
local notation "KJ" => adjoinedSort S.outer Y.O (Fintype.card (Σ t, Cd.X (Sum.inr t)))

open scoped Notation.KB Notation.AD_2

include L in
/-- **The lift commutes with the left multiplications by the elements that do not depend on the pairs of positive
rank** (Section 15), at the codes with the pin-summed comparison sub-codes, for coordinates ranking the
comparison codes positively: `RelLeft` at the bundle codes (`sortsLeftD_relLeftOn_rank`), `RelCross`, `RelMix`. -/
theorem sortsLeftD_lift_tailConst (hrank : ∀ j, Cd.rank (Sum.inr (.comp j)) ≠ 0)
    (hG : FullPowerRep Cd.fullMul c R'.ι Jp Gm) (v : S.outer.Tup (KB) → ℂ) :
    ((leftMulM (S.outer.frameMul (KJ)) (adjoinedTailConst S.outer Y.O (card_sorted_add Cd.RankZero).symm v) ⊗ₖ
        (1 : Matrix (TAY) (TAY) ℂ)) ⊗ₖ (1 : Matrix Wt Wt ℂ)) * XL =
      XL * ((leftMulM (S.outer.frameMul (KJ)) (adjoinedTailConst S.outer Y.O (card_sorted_add Cd.RankZero).symm v)
        ⊗ₖ (1 : Matrix (TAY) (TAY) ℂ)) ⊗ₖ (1 : Matrix Wt Wt ℂ)) :=
  FrameChain.adjoinedLift_comm_adjoinedTailConst S.outer (NY).G (NY).mixed Cd Y.O (PcY) (emb)
    (fun t => (CBaseY) (sc t).U) (eI) (Y.sortsRelD hper sc kc Dd) R'
    (fun t => (cellCodes Y (Y.sortsLeftD hper sc kc Dd) t).embIso) hG
    (sortsLeftD_relLeftOn_rank Y hper sc kc Dd L Cd hrank) (sortsLeftD_relCross Y hper sc kc Dd L)
    (sortsLeftD_relMix Y hper sc kc Dd L) (card_sorted_add Cd.RankZero).symm
    (fun jj h => FrameChain.newPoint_rankZero jj h) v

/-- **The lift read with the points of positive rank in the word commutes with the regular projection of the frame with
the bundle pairs** (Section 15). -/
theorem sortsLeftD_lift_sorted_iota (hG : FullPowerRep Cd.fullMul c R'.ι Jp Gm) :
    (((adjoinedIota S.outer Y.O {a // Cd.RankZero a} (Fintype.equivFin _) *
        (adjoinedIota S.outer Y.O {a // Cd.RankZero a} (Fintype.equivFin _))ᴴ) ⊗ₖ (1 : Matrix (AD) (AD) ℂ)) ⊗ₖ
        (1 : Matrix Wt Wt ℂ)) * XS =
      XS * (((adjoinedIota S.outer Y.O {a // Cd.RankZero a} (Fintype.equivFin _) *
        (adjoinedIota S.outer Y.O {a // Cd.RankZero a} (Fintype.equivFin _))ᴴ) ⊗ₖ (1 : Matrix (AD) (AD) ℂ)) ⊗ₖ
        (1 : Matrix Wt Wt ℂ)) :=
  FrameChain.adjoinedLift_sorted_iota S.outer Y.O (NY).G (NY).mixed Cd (PcY) (emb)
    (fun t => (CBaseY) (sc t).U) (eI) R' hG

/-- **The lift read with the points of positive rank in the word is idempotent** (Section 15). -/
theorem sortsLeftD_lift_sorted_idem (hG : FullPowerRep Cd.fullMul c R'.ι Jp Gm) : XS * XS = XS :=
  FrameChain.adjoinedLift_sorted_idem S.outer (NY).G (NY).mixed Cd Y.O (PcY) (emb)
    (fun t => (CBaseY) (sc t).U) (eI) R' (fun t => (cellCodes Y (Y.sortsLeftD hper sc kc Dd) t).embIso) hG

end RNatCell

end SymPlGH.Evaluation.Odd.Record
