module

public import SymPlGH.Evaluation.Odd.Record.Centre.CentreTurnedHeadLaws
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreHostAction
public import SymPlGH.Evaluation.Odd.Record.R.RNatCellCodes
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreTurnedStarRead
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreCopy
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The dagger law of the centre slices and the coordinates of the centre code (Lemmas 15.17 and 13.19)

Lemma 15.17 (the centre point acts on the pair word by the host product), Lemma 13.19
(the adjoint of a code beside its cup; an action through the coordinates of the opened word).

The slices `σ_h = (Σ_w emb(w, h) A_w) ⊗ 1` of the host action of the centre satisfy `σ_hᴴ = Σ_c cup(h, c) σ_c` when
the coordinates act through the range of the code and carry the adjoint to a star `S` of the coordinates restricting
to the cup of the code (`centreHostAction_slice_star`; `openedVec_dagger`). At the cell, for any codes whose code of the
centre is the code of the centre given at its left letters, the star of the turned action read through the cast of the
word is such a star on both shores (`centreTurn_cast_star`, `leftOpenedCode_star_cup`), so the slices of the action of
the centre on the head letters have the dagger law (`centreHeadAct_slice_star`). The coordinates of the code are those
of the range of the centre code, read through the casts of the word and of the points (`centreHeadAct_emb_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

section Generic

variable {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

end Generic

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.HostY

/-- **The coordinates of a code equal to the code of the centre at its left letters are those of the range of the
centre code**, read through the casts of the word and of the points. -/
theorem leftOpenedCode_emb_eq (hper : 2 < period) (Hz : RNatCell.CentreLetterData Y) {O : LeftOpenedCode S}
    (hO : O = RNatCell.cellLeftOpenedCode Y (zWordCode Y) (centreLetterPasses Y) hper Hz)
    (hw : O.word = keptWord Y (HostY).obj) (hH : O.code.H = (zWordCode Y).codeR.H) (w : openedIdx S O.word)
    (h : O.code.H) : O.emb w h = (zWordCode Y).embR (wordCastAt Y hw w) (cast hH h) := by
  subst hO
  rfl

variable {Lc : RNatSort → LeftOpenedCode S} (L : CrossLaws (cellCodes Y Lc))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
