module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJMiddleRead
public import SymPlGH.Evaluation.Odd.Record.Notation
public import SymPlGH.Evaluation.Odd.Record.CompJBraidSquare
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# Passages through concatenated words and through the letter `Wᵛ` of the first fused letter (Lemma 15.17)

Lemma 15.17 (old naturality),
Lemma 15.17, Lemma 13.19 (the passage through a word is the successive passage through its letters).

The passage of an object through a concatenation of words is the successive passage through the two words
(`listCable_append_apply`, `listCable_split`). The letter `Wᵛ = l(false, −1)` of the first fused letter, the first
letter of its pair, is passed by an outer code as `Wᵛ` and by a new code by its half-passage at `Wᵛ`
(`pairSecond_pass_inl`, `pairSecond_pass_inr`). At the cell, the action `jPassG` of the coordinates of the word of
two host letters is read on the opened word of a comparison code realized there (`jPassGOn`, `jPassGOn_eq_pinRead`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Kronecker

section Words

variable {q : ℕ} {period : ℕ} [NeZero period] {K : Type} [Fintype K] [DecidableEq K]
  (f : Fin (Charged.dLetters period) → Matrix (Fin q × K) (K × Fin q) ℂ)

end Words

section Pair

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {τ : Type} [Fintype τ] [DecidableEq τ] {Dt : τ → OpenedCode S}
  (L : CrossLaws Dt)

/-- **The letter `Wᵛ` of the pair of the first fused letter passes an outer code as `Wᵛ`.** -/
theorem pairSecond_pass_inl (o : Bool) :
    (chargedSel period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W'
        (Charged.chargeOf period (Charged.dletter period false Degree.negOne))).pass (Sum.inl o) =
      (chargedDCarrier period S.V S.W (Charged.dletter period false Degree.negOne)).pass o :=
  ((openedNewCodes Dt L).chargedSel_pass_inl (Charged.dletter period false Degree.negOne)
    (Charged.isKeptD_negOne period false) o).trans (chargedSel_toFrob_pass period S.V S.W _ o)

/-- **The letter `Wᵛ` of the pair of the first fused letter passes a new code by its half-passage at `Wᵛ`.** -/
theorem pairSecond_pass_inr (t : τ) :
    (chargedSel period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W'
        (Charged.chargeOf period (Charged.dletter period false Degree.negOne))).pass (Sum.inr t) =
      (Dt t).letterPass (Charged.dletter period false Degree.negOne) :=
  (((openedNewCodes Dt L).chargedSel_pass_inr (Charged.dletter period false Degree.negOne)
    (Charged.isKeptD_negOne period false) t).trans
      (openedNewCodes_passSel Dt L _ (Charged.isKeptD_negOne period false) t)).trans
    ((Dt t).letterPass_kept _ (Charged.isKeptD_negOne period false)).symm

end Pair

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.EActY Notation.ExtCY_2 Notation.AlphY

end RNatCell

end SymPlGH.Evaluation.Odd.Record
