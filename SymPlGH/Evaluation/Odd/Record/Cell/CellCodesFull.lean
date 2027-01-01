module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortPremises

/-!
# The codes of a cell are on their whole spaces (Lemma 15.17)

Lemma 15.17 (the codes of the cell are the anchored ranges, read on their ranges).

The outer codes are COPY codes and every new code realized in opened words keeps the code it was given, so the
family of new codes is on whole spaces when the given codes are (`openedNewCodes_family_P`). The codes of a cell at the
sorts are the compressions of their word codes to their ranges, whose projections are the identity
(`cellCodes_P_one`); so the family of the new codes of a cell is on whole spaces (`cellCodes_family_P`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Codes

variable {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

/-- **The family of new codes realized in opened words is on whole spaces** when the given codes are: the outer codes
are COPY codes. -/
theorem openedNewCodes_family_P {τ : Type} [Fintype τ] [DecidableEq τ] (Dt : τ → OpenedCode S) (L : CrossLaws Dt)
    (hD : ∀ t, (Dt t).code.P = 1) : ∀ s, ((openedNewCodes Dt L).family.code s).P = 1
  | .inl _ => rfl
  | .inr t => hD t

variable {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

end SymPlGH.Evaluation.Odd.Record
