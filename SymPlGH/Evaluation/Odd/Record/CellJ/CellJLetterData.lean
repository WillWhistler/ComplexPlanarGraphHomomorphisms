module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellGradeFlips
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJBridge
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The data of the comparison code of the cell at its opened word (Lemma 15.17)

Lemma 15.17 (`J` on the word `(P_R P_L)(P_R P_L)` of
two host letters), Lemma 15.17 (the mixed point flip).

* `CellWordCode.letterData_copied`: **a code of the cell on a word on which every position of a copied point acts
  equally on both sides has its data at its opened word**: the readings of actual maps are natural for the outer codes
  (`rhat_oldNatural`), so are the product and the unit of the code (`CellWordCode.oldMul`, `CellWordCode.oldUnit`),
  and the copied points of both outer codes cross the code literally (`CellWordCode.flipL_copied`,
  `CellWordCode.flipR_copied`);
* `jWord_posComm`: every position of a copied point acts equally on both sides of the word of two host letters;
* `jLetterDataOld`: **the data of the comparison code at its opened word**, with the passages of its word through `W`
  and `Wᵛ` (`jLetterPasses`); `jSortCodeOld`: the comparison code as a code of the cell.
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
  SymPlGH.Evaluation.Odd.Detectors

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.AlphY

/-- **A code of the cell on a word on which the positions of the copied points act equally on both sides has its data
at its opened word** (for Lemma 15.17): the projection of the code on its range reads as the
projection of the word, natural for the outer codes; the product and the unit are natural; the copied points cross
the code literally. -/
theorem CellWordCode.letterData_copied {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
    {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)
    {Pi : Detectors.Alpha.aread (AlphY).obj U ⟶ Detectors.Alpha.aread (AlphY).obj U}
    (Pw : LetterPasses (AlphY) U e.hom Pi mu.hom u.hom) (hU : Y.PosComm U) : CellLetterData Y K Pw :=
  cellLetterDataOf Y K Pw (by rw [Y.cellWordCode_projR_eq K]; exact rhat_oldNatural Y K.he)
    (CellWordCode.oldMul K) (CellWordCode.oldUnit K) (CellWordCode.flipL_copied K hU)
    (CellWordCode.flipR_copied K hU)

/-- **Every position of a copied point acts equally on both sides of the word `(P_R P_L)(P_R P_L)` of two host
letters** (for Lemma 15.17). -/
theorem jWord_posComm : Y.PosComm Y.jWord :=
  PosComm.tensor Y (PosComm.tensor Y (Y.posComm_probe true) (Y.posComm_probe false))
    (PosComm.tensor Y (Y.posComm_probe true) (Y.posComm_probe false))

variable (c₀ : Fine.FineCut Y.d.conjMirror) (n : ℕ) (h : Y.JCodeLaws c₀ n)
  (hs : ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = Y.jScale n)

/-- **The data of the comparison code at its opened word** (Lemma 15.17), with the passages of
its word through `W` and `Wᵛ`. -/
theorem jLetterDataOld : CellLetterData Y (Y.jWordCode c₀ n h hs) (Y.jLetterPasses c₀ n h) :=
  CellWordCode.letterData_copied Y (Y.jWordCode c₀ n h hs) (Y.jLetterPasses c₀ n h) Y.jWord_posComm

/-- **The comparison code as a code of the cell** (Lemma 15.17), with its data at its opened
word. -/
def jSortCodeOld : CellSortCode Y := Y.jSortCodeOf c₀ n h hs (Y.jLetterDataOld c₀ n h hs)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
