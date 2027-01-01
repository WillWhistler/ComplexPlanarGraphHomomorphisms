module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortPassRead
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeOwnPass
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleLetterCode
public import SymPlGH.Evaluation.Odd.Record.Cell.CellNaturalHost
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The reading of the cable of a code of the cell through a list of letters is its own passage (Lemma 15.17)

Lemma 15.17 (in its proof, the base change: the realisation of a lift at the old slots; the passage
through a word is the cable of the passages through its letters; the half-passage of a code at a letter
of charge `±1`), Lemma 13.19.

For a code `c` of the cell (`CellSortCode`) and a period above `2`:

* `RNatCell.letterTq_reindex_sortOpened`: the half-passage `letterTq` of the code through a letter, read on its opened
  word, is the half-passage of the opened code at the letter;
* `RNatCell.sortCab_read_letterTq`: **the reading at the pair of the cable of the passages of the code through the
  tree of a list is the cable of its half-passages `letterTq` through the letters of the list, after the points of
  the pair are moved back across the list** (`RealizedCode.cab_read_passive`);
* `RNatCell.wireTreeEquiv`, `RNatCell.ownWireCable_eq_treeCable`: the successive passages `ownWireCable` through the
  letters of a list are the passage through the tree of the list.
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

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.AlphY Notation.RY Notation.CRY_2 Notation.RngY Notation.BWY Notation.YB Notation.EWY
  Notation.WTY Notation.ExtCY_2 Notation.WAY

/-! ### The charges of the letters of the cell -/


variable (c : CellSortCode Y)

/-- **The half-passage of a code of the cell through a letter, read on its opened word, is the half-passage of the
opened code at the letter**. -/
theorem letterTq_reindex_sortOpened (hper : 2 < period) (b : Bool) :
    reindexMatrixPassage (keptIdxEquiv Y c.U) (letterTq Y c.Pw b) =
      (Y.sortOpened c hper).letterPassA (wireDLetter period b) := by
  have ha := isKeptD_shoreDLetter_wire (period := period) b
  have hl : (Charged.letterEquiv period (Charged.chargeOf period (wireDLetter period b))).1 = false := by
    rw [letterEquiv_wire]
  have hlo := letterOf_of_charge (period := period) hper ha (b := b) rfl
  have e1 : (Y.sortOpened c hper).passA (wireDLetter period b) ha = letterPassA Y c.Pw b (wireDLetter period b) := by
    refine ((c.leftCode hper).passAt_left _ ha hl).trans ?_
    change letterPassA Y c.Pw (letterOf (Charged.keptGradeOf period
      (Charged.chargeOf period (wireDLetter period b)) ha)) (wireDLetter period b) = _
    rw [hlo]
  have hcar : chargedDCarrier period S.V S.W (wireDLetter period b) = if b then S.W (period - 1) else S.W 1 := by
    rw [(chargedDCarrier_left _ ha hl).trans (W_keptGrade Y _), hlo]
  rw [(Y.sortOpened c hper).letterPassA_kept _ ha, e1]
  ext ⟨y, p, w⟩ ⟨⟨p', w'⟩, y'⟩
  exact (letterPassA_apply Y c.Pw b (wireDLetter period b) hcar y p w p' w' y').symm

section OwnTree

/-- **The coordinates of the word of a list of letters are those of the tree of the list.** -/
def wireTreeEquiv : ∀ l : List Bool, Fine.wordTy (YB) (wireWord l) ≃ (WireTree.ofList l).Idx q
  | [] => Equiv.refl Unit
  | false :: l => (Equiv.refl (Fin q)).prodCongr (wireTreeEquiv l)
  | true :: l => (Equiv.refl (Fin q)).prodCongr (wireTreeEquiv l)

variable (N : FrobNewCodes S) {I : N.τ → Type} [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)]

/-- **The successive passages through the letters of a list are the passage through the tree of the list**, on the
coordinates of the word of the list. -/
theorem ownWireCable_eq_treeCable (T : ∀ (_ : Bool) (t : N.τ), Matrix (Fin q × I t) (I t × Fin q) ℂ) (l : List Bool)
    (t : N.τ) : ownWireCable Y N T l t = (treeCable (fun b => T b t) (WireTree.ofList l)).submatrix
      (Prod.map (wireTreeEquiv Y l) id) (Prod.map id (wireTreeEquiv Y l)) := by
  induction l with
  | nil =>
    ext ⟨⟨⟩, i⟩ ⟨j, ⟨⟩⟩
    rfl
  | cons b l ih =>
    cases b
    · refine (congrArg (successiveCarrierPassage (T false t)) ih).trans ?_
      ext ⟨⟨y, w⟩, i⟩ ⟨j, y', w'⟩
      rfl
    · refine (congrArg (successiveCarrierPassage (T true t)) ih).trans ?_
      ext ⟨⟨y, w⟩, i⟩ ⟨j, y', w'⟩
      rfl

end OwnTree

end RNatCell

end SymPlGH.Evaluation.Odd.Record
