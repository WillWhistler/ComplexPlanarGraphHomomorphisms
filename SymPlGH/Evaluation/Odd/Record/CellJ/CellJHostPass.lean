module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJSelfPassHost
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJMul
public import SymPlGH.Evaluation.Odd.Detectors.WordDensity
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The passage of the lift word through the pair of host letters (Section 15)

Section 15 (the passage of a lift through a word is the cable of its passages through the
letters), Lemma 15.17.

* `RNatCell.codePairLetter_map`: the passage of the word of the two total-zero lifts through a letter of the alphabet
  of the lifts is the product of the passages of the two lifts;
* `RNatCell.jWordPass_eq`: **the passage of `X_t ⊗ X_f` through the word `(P_R P_L)(P_R P_L)` is the cable of two
  copies of the passage `cellJPass` of `X_t ⊗ X_f` through the host** (the two cablings interchanged,
  `cable_tensorLeft_map`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.Alpha

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ExtCY_2 Notation.LObjY Notation.AlphY Notation.EActY Notation.FullCY Notation.EDagY Notation.InclY
  Notation.InclIso Notation.InclAct Notation.RY Notation.HCY Notation.JPassY

/-- **The passage of the word of the two total-zero lifts through a letter of the alphabet of the lifts is the product
of the passages of the two lifts.** -/
theorem codePairLetter_map (z : Bool ⊕ (Bool ⊕ (Bool ⊕ Bool))) :
    (((Y.cellCodeAlphabet).rLetters (HCY).rule) z).map =
      (((Y.cellCodeFamily).letters (.inr true) z).tensorLeft ((Y.cellCodeFamily).letters (.inr false) z)).map := by
  have rT := Passage.rule_tensorLeft _ _ _ ((Y.cellCodeFamily).rule (.inr true) z)
    ((Y.cellCodeFamily).rule (.inr false) z)
  have h1 : (((Y.cellCodeAlphabet).rLetters (HCY).rule) z).map =
      ((((ExtCY).cablePassage ((Y.cellCodeFamily).q (.inr true)) ((Y.cellCodeAlphabet).word z)).tensorLeft
        ((ExtCY).cablePassage ((Y.cellCodeFamily).q (.inr false)) ((Y.cellCodeAlphabet).word z))).restrictCarrier
          ((Y.cellCodeAlphabet).ι z) ((Y.cellCodeAlphabet).ι_iso z) rT).map := by
    exact congrArg (fun w => (_ ◁ (Y.cellCodeAlphabet).ι z) ≫ w ≫
      ((EDagY).adjoint ((Y.cellCodeAlphabet).ι z) ▷ _))
      (Detectors.Alpha.cablePassage_tensorLeft_map (D := ExtCY) ((Y.cellCodeFamily).q (.inr true))
        ((Y.cellCodeFamily).q (.inr false)) _)
  exact h1.trans (Passage.restrictCarrier_tensorLeft _ _ _ _ ((Y.cellCodeFamily).rule (.inr true) z)
    ((Y.cellCodeFamily).rule (.inr false) z) rT)

/-- The passage of the word of the two lifts through a host letter `P_R P_L` is the passage `cellJPass` of
`X_t ⊗ X_f` through the host. -/
theorem codePairHost_map :
    ((((Y.cellCodeAlphabet).rLetters (HCY).rule) (Sum.inr (Sum.inl true))).cable
      (((Y.cellCodeAlphabet).rLetters (HCY).rule) (Sum.inr (Sum.inl false)))).map = (JPassY).map :=
  (Detectors.cable_map_congr (Y.codePairLetter_map _) (Y.codePairLetter_map _)).trans
    (Structure.Passage.cable_tensorLeft_map _ _ _ _)

/-- **The passage of `X_t ⊗ X_f` through the word `(P_R P_L)(P_R P_L)` of two host letters is the cable of two copies
of the passage `cellJPass` of `X_t ⊗ X_f` through the host** (Section 15). -/
theorem jWordPass_eq :
    (((Y.cellCodeAlphabet).rLetters (HCY).rule).word jWordC).map = ((JPassY).cable (JPassY)).map :=
  Detectors.cable_map_congr (Y.codePairHost_map) (Y.codePairHost_map)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
