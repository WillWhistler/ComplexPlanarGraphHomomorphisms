module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCompJCut
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeSourcesBridges
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentNaturalOwn
public import SymPlGH.Evaluation.Odd.Record.Cell.CellHeadCutsOwn
public import SymPlGH.Evaluation.Odd.Record.CompJPinBraid
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinActOnSquare
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The pin and passage premises of the action by places of the comparison code on the cut range (Lemma 15.17)

See Section 15.

* `cellWvCodePass_pin_natural`: **the passage of a new code of an opened family through `Wᵛ` is natural for the
  passage of the pins through `Wᵛ`**: the braid relation of the code with the pins and the letter `l(L, −1)`;
* `OpenedCode.pinLiteral_of_P_one`: **a new code with identity projection passes the pins with the literal row at the
  copied pair**: its mixed point flips at the copied points;
* `RNatCell.jCutRealized`, `RNatCell.jCutRealized_bridge`: the comparison code on the cut range realized on the word
  of its realization list, with the bridge of the code on the cut range;
* `RNatCell.oldCodes_passV`: the passages through `V` of the opened codes of the cell are the passages through `W`
  restricted along the unitaries of the source.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

section Opened

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

/-- **A new code with identity projection passes the pins with the literal row at the copied pair**
(Section 15): the passage of the code through the pins, the inverses of the passages of the two outer codes through it,
has the row `[k = h ∧ u = t₀]` at the copied pair `t₀`, by the mixed point flips at the copied points. -/
theorem OpenedCode.pinLiteral_of_P_one (O : OpenedCode S) (hP : O.code.P = 1) (k h : O.code.H)
    (u : oneSlotPt S) :
    successiveCarrierPassage (oldMix S O.code O.word O.emb false)ᴴ (oldMix S O.code O.word O.emb true)ᴴ
        (RNatCell.cellPairPt S, k) (h, u) = if k = h ∧ u = RNatCell.cellPairPt S then 1 else 0 :=
  literalRow_successive (literalRow_adjoint_of_flip (O.copiedFlip_of_P_one hP false))
    (literalRow_adjoint_of_flip (O.copiedFlip_of_P_one hP true)) k h u

end Opened

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

/-- **The passage of a new code through `Wᵛ` is natural for the passage of the pins through `Wᵛ`** (Lemma 15.17, the
braid relations, Lemma 15.17): the passage of the carrier of `l(L, −1)` through the code is the half-passage of the
code through the letter, which is its passage through `Wᵛ`. -/
theorem cellWvCodePass_pin_natural {τ : Type} [Fintype τ] [DecidableEq τ] (Dt : τ → OpenedCode S)
    (L : CrossLaws Dt) (t : τ) (a b : (Dt t).code.H) :
    passageBlock (successiveCarrierPassage (cellWvCodePass Y (Dt t))
        (successiveCarrierPassage (oldMix S (Dt t).code (Dt t).word (Dt t).emb false)ᴴ
          (oldMix S (Dt t).code (Dt t).word (Dt t).emb true)ᴴ)) a b * cellWvPassQ (S := S) =
      cellWvPassQ (S := S) * passageBlock (successiveCarrierPassage (successiveCarrierPassage
        (oldMix S (Dt t).code (Dt t).word (Dt t).emb false)ᴴ (oldMix S (Dt t).code (Dt t).word (Dt t).emb true)ᴴ)
          (cellWvCodePass Y (Dt t))) a b := by
  have hP := ((openedNewCodes_chargedSel_pass_inr Dt L _ (Charged.isKeptD_negOne period false) t).trans
    ((Dt t).letterPass_kept _ (Charged.isKeptD_negOne period false)).symm).trans (cellWvCodePass_eq Y (Dt t)).symm
  have e := familyPin_pairPassage_natural Dt L (Sum.inr t) a b
  rw [hP] at e
  exact e

/-- **The passages through `V` of the opened codes of the cell are the passages through `W` restricted along the
unitaries of the source** (Lemma 15.17): so they are defined. -/
theorem cellCodes_passV (Lc : RNatSort → LeftOpenedCode S) (t : RNatSort) (m : Charged.KeptGrade period) :
    (cellCodes Y Lc t).passV m = restrictProbePassage (srcMat D m) ((cellCodes Y Lc t).passW m) :=
  rfl

open scoped Notation.ExtCY_2 Notation.CoY

variable (Dm : (CoY) ⟶ (CoY)) (n : ℕ) (h : Y.JCutCodeLaws Dm n)
  (hs : ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = Y.jScale n)
  (hE : Y.JCutWireNat Dm) (hper : 2 < period)

/-- **The comparison code on the cut range realized on the word of its realization list** (Section 15), at
either fused letter: the realization of the code on the cut range. -/
def jCutRealized (i : Fin 2) :
    RealizedCode (onePairRead Y) (Y.oldCodes hper (Y.jCutComp Dm n h hs hE) (RNatSort.comp i)) :=
  Y.sortRealized (Y.jCutSortCodeOld Dm n h hs hE) hper

/-- **The realization of the comparison code on the cut range is bridged** (Lemma 15.17): by the bridge of the code on
the cut range to the word of the two total-zero lifts. -/
theorem jCutRealized_bridge (i : Fin 2) : RealizedBridge Y (Y.jCutRealized Dm n h hs hE hper i) :=
  realizedBridge_of_sortBridge Y (Y.jCutBridge Dm n h hs hE) hper

/-- **The comparison code on the cut range has identity projection at its opened word** (Lemma 15.17). -/
theorem jCutCodes_P (i : Fin 2) : (Y.oldCodes hper (Y.jCutComp Dm n h hs hE) (RNatSort.comp i)).code.P = 1 :=
  rfl

/-- **The comparison code on the cut range passes the pins with the literal row at the copied pair** (Lemma 15.17). -/
theorem jCut_pinLiteral (i : Fin 2) (k g : (Y.oldCodes hper (Y.jCutComp Dm n h hs hE) (RNatSort.comp i)).code.H)
    (u : oneSlotPt S) :
    successiveCarrierPassage (oldMix S (Y.oldCodes hper (Y.jCutComp Dm n h hs hE) (RNatSort.comp i)).code
        (Y.oldCodes hper (Y.jCutComp Dm n h hs hE) (RNatSort.comp i)).word
        (Y.oldCodes hper (Y.jCutComp Dm n h hs hE) (RNatSort.comp i)).emb false)ᴴ
      (oldMix S (Y.oldCodes hper (Y.jCutComp Dm n h hs hE) (RNatSort.comp i)).code
        (Y.oldCodes hper (Y.jCutComp Dm n h hs hE) (RNatSort.comp i)).word
        (Y.oldCodes hper (Y.jCutComp Dm n h hs hE) (RNatSort.comp i)).emb true)ᴴ (cellPairPt S, k) (g, u) =
      if k = g ∧ u = cellPairPt S then 1 else 0 :=
  OpenedCode.pinLiteral_of_P_one _ (Y.jCutCodes_P Dm n h hs hE hper i) k g u

end RNatCell

end SymPlGH.Evaluation.Odd.Record
