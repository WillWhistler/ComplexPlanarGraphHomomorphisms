module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleLetterLeft
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedPlacement
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The new codes of the cell pass the letters `W`, `Wᵛ` by their compressed half-passages (Lemma 15.17)

Lemma 15.17 (the half-passages of the bundles through `V` and `Vᵛ`), Lemma 15.17 (the physical
legs are words on `W_1` and `W_{N−1}`), Lemma 15.16.

A code realized in an opened word passes the letter of charge `±1` of `W` or `Wᵛ` by its half-passage through the left
carrier of the kept grade `1` or `N − 1` (`OpenedCode.letterPass_wire`). For the codes of the cell given at the left
letters, on their ranges (`cellLeftOpenedCode`), this is the compressed half-passage through the letter
(`cellLeftOpenedCode_letterPass_wire`); so the new codes of the cell pass the carrier of the charged letter of `W` or
`Wᵛ` by the compressed half-passage of the code through the letter (`cellNewCodes_passSel_wire`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces
  SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Odd.Detectors.Alpha
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

/-- **The selected carrier of the charged letter of `W` or `Wᵛ`** is the left carrier of the grade of its charge. -/
theorem chargedSel_wire {α : Type} (V W : ℕ → α) (b : Bool) :
    chargedSel period V W (Charged.chargeOf period (shoreDLetter period (wireLetter b))) =
      W (cond b (-1 : ZMod period) 1).val := by
  cases b
  · show chargedSel period V W (Charged.chargeOf period (Charged.dletter period false Degree.one)) = _
    rw [Charged.chargeOf_dletter]
    unfold chargedSel
    rw [Charged.letterEquiv_letter]
    rfl
  · show chargedSel period V W (Charged.chargeOf period (Charged.dletter period false Degree.negOne)) = _
    rw [Charged.chargeOf_dletter]
    unfold chargedSel
    rw [Charged.letterEquiv_letter]
    rfl

/-- **A code realized in an opened word passes the letter of `W` or `Wᵛ` by its half-passage through the left carrier
of the grade `1` or `N − 1`.** -/
theorem OpenedCode.letterPass_wire (O : OpenedCode S) (b : Bool) :
    O.letterPass (shoreDLetter period (wireLetter b)) =
      O.passW (cond b (Charged.KeptGrade.last period) (Charged.KeptGrade.one period)) := by
  rw [OpenedCode.letterPass, chargedSel_wire, ← RNatCell.keptGrade_wire_val (period := period) b]
  exact dite_eq_left (cond b (Charged.KeptGrade.last period) (Charged.KeptGrade.one period)).2

namespace RNatCell

variable {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.AlphY

/-- **A code of the cell given at the left letters passes the letter of `W` or `Wᵛ` by its compressed half-passage
through the letter** (Lemma 15.17), for a period above `2`. -/
theorem cellLeftOpenedCode_letterPass_wire {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
    {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)
    {Pi : aread (AlphY).obj U ⟶ aread (AlphY).obj U} (Pw : LetterPasses (AlphY) U e.hom Pi mu.hom u.hom)
    (hper : 2 < period) (Hd : CellLetterData Y K Pw) (b : Bool) :
    ((cellLeftOpenedCode Y K Pw hper Hd).toOpenedCode Y.M Y.conj Y.keep Y.xfer).letterPass
        (shoreDLetter period (wireLetter b)) =
      K.code.compressPass K.rangeIso (letterTq Y Pw b) := by
  rw [OpenedCode.letterPass_wire]
  exact passWc_wire Y K Pw hper b

end RNatCell

end SymPlGH.Evaluation.Odd.Record
