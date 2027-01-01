module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortCabRead
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortHostCable
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The reading of the host cable of a code of the cell through a list of letters (Lemma 15.17)

Lemma 15.17 (a code of the cell read on the word of its realization list; the passage of a word
through a word is the cable of the passages through its letters), Section 15.

* `RNatCell.sortHostCab_read`: **the reading at the pair of the host cable of a code of the cell through the tree of
  a list, carried along the realization of the word of the code, is the cable of its half-passages `letterTq` through
  the letters of the list on the range of the code, after the points of the pair are moved back across the list**
  (`RealizedCode.cutCab_read_passive`, `RNatCell.sortCutCab_conjW`).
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

open scoped Notation.EDagY Notation.AWY

/-- **The reading of the host cable of a code of the cell through the tree of a list, carried along the realization
of the word of the code, is the cable of its half-passages through the letters on the range of the code**, after the
points of the pair are moved back across the list (Lemma 15.17). -/
theorem sortHostCab_read (hper : 2 < period) (l : List Bool) :
    (pairReadAll Y (((AWY).adjoint (Y.sortIota c) ▷ ((RY).evalTree (WireTree.ofList l)).obj) ≫
        treeHostCab Y c.Pw (WireTree.ofList l) ≫
          (((RY).evalTree (WireTree.ofList l)).obj ◁ Y.sortIota c))).submatrix
        (Prod.map id (((RY).tensorEquiv ((RY).evalTree (listPassive S l).tree)
          ((RY).wire (Y.sortRealized c hper).l)).trans
          (((listPassive S l).coord (RY)).prodCongr
            (wireWordCoords (RY) (Y.sortRealized c hper).l (Y.sortRealized c hper).word))).symm)
        (Prod.map id (((RY).tensorEquiv ((RY).wire (Y.sortRealized c hper).l)
          ((RY).evalTree (listPassive S l).tree)).trans
          ((wireWordCoords (RY) (Y.sortRealized c hper).l (Y.sortRealized c hper).word).prodCongr
            ((listPassive S l).coord (RY)))).symm) =
      ((Fine.passInMat (pairPassage (oldWordCarrier S (wireKept period l)))
          (WordIdx (fun _ : Fin (Charged.dLetters period) => q) (keptWord Y c.U)))ᴴ *
        ((treeCable (fun b => reindexMatrixPassage (keptIdxEquiv Y c.U) (letterTq Y c.Pw b))
          (WireTree.ofList l)).submatrix (Prod.map (treeWordEquiv (q := q) (period := period) l rfl).symm id)
            (Prod.map id (treeWordEquiv (q := q) (period := period) l rfl).symm) *
          ((c.K.embR * c.K.embRᴴ) ⊗ₖ
            (1 : Matrix (WordIdx (fun _ : Fin (Charged.dLetters period) => q) (wireKept period l))
              (WordIdx (fun _ : Fin (Charged.dLetters period) => q) (wireKept period l)) ℂ)))).submatrix id
        (fun p : oneSlotPt S × (WordIdx (fun _ : Fin (Charged.dLetters period) => q) (keptWord Y c.U) ×
          WordIdx (fun _ : Fin (Charged.dLetters period) => q) (wireKept period l)) => ((p.1, p.2.1), p.2.2)) := by
  have hp : (fun b => reindexMatrixPassage (keptIdxEquiv Y c.U) (letterTq Y c.Pw b)) =
      fun b => (Y.sortOpened c hper).letterPassA (wireDLetter period b) :=
    funext fun b => Y.letterTq_reindex_sortOpened c hper b
  have hT : treeCable (fun b => (Y.sortOpened c hper).letterPassA (wireDLetter period b)) (listPassive S l).tree =
      ((treeCable (fun b => reindexMatrixPassage (keptIdxEquiv Y c.U) (letterTq Y c.Pw b))
          (WireTree.ofList l)).submatrix (Prod.map (treeWordEquiv (q := q) (period := period) l rfl).symm id)
            (Prod.map id (treeWordEquiv (q := q) (period := period) l rfl).symm)).submatrix
        (Prod.map (listPassive S l).ξ id) (Prod.map id (listPassive S l).ξ) := by
    rw [hp, Matrix.submatrix_submatrix]
    have hx : ∀ i, (treeWordEquiv (q := q) (period := period) l rfl).symm ((listPassive S l).ξ i) = i :=
      fun i => Equiv.symm_apply_apply _ i
    ext ⟨i, a⟩ ⟨a', i'⟩
    simp only [Matrix.submatrix_apply, Function.comp_apply, Prod.map, id, hx]
    rfl
  have h1 := (Y.sortRealized c hper).cutCab_read_passive (listPassive S l) _ hT
  have h2 := Y.sortCutCab_conjW c (WireTree.ofList l)
  rw [← h2]
  exact h1

end RNatCell

end SymPlGH.Evaluation.Odd.Record
