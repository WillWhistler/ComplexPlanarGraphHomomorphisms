module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellWvPinReadNew
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinActSquare

/-!
# The passage of a new code through the letter `Wᵛ` at the cell (Lemma 15.17)

See Lemma 15.17.

The passage of a new code through the opened word of the letter `Wᵛ`, read on the coordinate `Fin q` of the letter,
is its half-passage through the charged letter `l(L, −1)` (`cellWvCodePass_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

/-- The coordinate `Fin q` of `Wᵛ` as the coordinate of its opened word of one letter. -/
theorem cellWvKept_apply (y : Fin q) : cellWvKept Y y = (y, ()) := by
  rw [Equiv.trans_apply]
  exact (Equiv.symm_apply_eq _).mpr (cellKeptEquiv_wv (Y := Y) y).symm

/-- **The passage of a new code through the letter `Wᵛ` is its half-passage through `l(L, −1)`.** -/
theorem cellWvCodePass_eq (Os : OpenedCode S) :
    cellWvCodePass Y Os = Os.letterPass (Charged.dletter period false Degree.negOne) := by
  ext ⟨x, k⟩ ⟨k', x'⟩
  change listCable Os.letterPass (keptWord Y (cellWv Y)) (cellWvKept Y x, k) (k', cellWvKept Y x') = _
  rw [cellWvKept_apply, cellWvKept_apply]
  exact listCable_single_apply Os.letterPass (Charged.dletter period false Degree.negOne) x x' k k'

end RNatCell

end SymPlGH.Evaluation.Odd.Record
