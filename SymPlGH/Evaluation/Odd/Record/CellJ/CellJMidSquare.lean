module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJPassSquare
public import SymPlGH.Evaluation.Odd.Record.CompJMiddleSquare
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The middle square of the action in the middle of the pair at the cell (Lemma 15.17)

Lemma 15.17 (bring X from the exterior past V^v by its half-passage act on W^v e and eW in the
middle the C-actions being natural for the code passages), Lemma 15.17 (old naturality).

The passage of a code through a word `l₀ l l₁` of the cell is the successive passage through the three parts
(`listCable_mid`, `listCable_mid_eq`), through a one-letter word the passage through the letter
(`listCable_single`). The action
`jMidG` of the coordinates of the word of two host letters, read from the action `jMid` in the middle of the pair at
the reference pin, is the action read in the middle (`jMidG_eq_midRead`).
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

/-- **The passage through a word of one letter is the passage through the letter.** -/
theorem listCable_single (b : Fin (Charged.dLetters period)) (y y' : Fin q) (k k' : K) :
    listCable f [b] ((y, ()), k) (k', (y', ())) = f b (y, k) (k', y') := by
  change successiveCarrierPassage (f b) (coordinateCodeExchange (D := K) (X := Unit)) ((y, ()), k) (k', (y', ())) = _
  rw [successiveCarrierPassage_apply, Finset.sum_eq_single k]
  · simp [coordinateCodeExchange, Matrix.one_apply]
  · intro h _ hh
    have hh' : k ≠ h := fun e => hh e.symm
    simp [coordinateCodeExchange, hh']
  · intro hk
    exact absurd (Finset.mem_univ k) hk

end Words

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.EActY Notation.ExtCY_2 Notation.AlphY

end RNatCell

end SymPlGH.Evaluation.Odd.Record
