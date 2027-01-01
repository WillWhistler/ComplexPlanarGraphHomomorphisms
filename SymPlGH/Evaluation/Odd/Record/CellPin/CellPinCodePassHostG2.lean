module

public import SymPlGH.Evaluation.Odd.Record.PinCodePassHostWord
public import SymPlGH.Evaluation.Odd.Record.Cell.CellKeptCarrier
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortCabRead
public import SymPlGH.Evaluation.Odd.Record.Cell.CellOnePairRead
public import SymPlGH.Evaluation.Odd.Record.R.RNatCellTwoSlotK
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# (G2-Bm) at the codes of the cell, with the pin passage of the cell (Lemmas 15.17 and 13.19)

The base change in the proof of Lemma 15.17, and Lemma 13.19.

At a code of the cell the passage of its opened word through the letters of charge `±1` of a list is the cell pin
passage through the base word of the list, moving the pins forward, after the pinned reading of the cabled passage of
the code word through the list (`RNatCell.listCable_sortOpened_cellPin`; at a word `U` of the cell with
`RNatCell.listCable_sortOpened_cellPairPassMat`, the pin passage `cellPairPassMat Y U`). For a family of codes of the
cell, the moves of the images of the points of a code through the host word of four wire pairs, against the conjugate
isometry of the code, are the adjoint blocks of this matrix at a word `U` whose letters are the host
(`RNatCell.hostPairMoves_star_emb_cellPairPassMat`).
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
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.Alpha SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

/-- The blocks of the passage through a word equal to another, on the cast coordinates. -/
theorem passageBlock_listCable_cast {q period : ℕ} [NeZero period] {K : Type} [Fintype K] [DecidableEq K]
    (f : Fin (Charged.dLetters period) → Matrix (Fin q × K) (K × Fin q) ℂ) {w w' : List (Fin (Charged.dLetters period))}
    (h : w = w') (a b : K) :
    passageBlock (listCable f w) a b = (passageBlock (listCable f w') a b).submatrix
      (Equiv.cast (congrArg (WordIdx (fun _ : Fin (Charged.dLetters period) => q)) h))
      (Equiv.cast (congrArg (WordIdx (fun _ : Fin (Charged.dLetters period) => q)) h)) := by
  subst h
  rfl

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.AlphY Notation.RY Notation.YB Notation.CBaseY Notation.PBY

end RNatCell

end SymPlGH.Evaluation.Odd.Record
