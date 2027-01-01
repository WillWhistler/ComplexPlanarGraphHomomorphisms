module

public import SymPlGH.Evaluation.Odd.Codes.FrameOldPass
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPairReadAll
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCode
public import SymPlGH.Evaluation.Odd.Record.Cell.CellOnePairRead

/-!
# The passage of a base through the last two old letters as the inverse passage of the pins (Lemma 15.17)

Lemma 15.17 (the pins of the last pair of slots), Lemma 13.19.

At the cell the last two slots are the slots `false`, `true`, so the passage of a base through the last two old
letters of the opening, by the inverse passages of the old codes through a carrier, is the inverse of the passage of
the pins through the carrier, on the coordinates of the pins (`oldPairPass_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes
  SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Codes.CopyFrame SymPlGH.Evaluation.Odd.Codes.FrameChain
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}
  {τ : Type} [Fintype τ] [DecidableEq τ] (G : FrobCodeFamily τ) (M : FrobMixedCrossing S.outer.toFrob G)
  {Ω : Type} [Fintype Ω] [DecidableEq Ω] (Pc : S.outer.Carrier Ω)

/-- **The passage of a base through the old letters `false`, `true`** is the inverse of the passage of the pins
through the carrier, on the coordinates of the pins. -/
theorem oldPairPass_eq {t : Fin 2 → Bool} (ht : t = ![false, true]) :
    FrobCodeFamily.wordPassOf (oldPassOf S.outer G M Pc) (oldWord τ t) =
      reindexCarrierPassage ((tupWord S.outer G M t).trans (pairTupEquivAt ht).symm) (pairPassage Pc)ᴴ := by
  rw [wordPassOf_oldWord, ← framePassage_pairTupEquivAt ht]
  ext ⟨p, a⟩ ⟨a', p'⟩
  simp [reindexCarrierPassage, Matrix.conjTranspose_apply]
