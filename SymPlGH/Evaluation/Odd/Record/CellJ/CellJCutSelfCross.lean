module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLiftSelfCross
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCutSelfPass
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The crossing of the lift word for the code on the cut range is the cable of the crossings of the lifts
(Lemma 15.16 preamble, Lemma 15.17)

Lemma 15.16 (preamble: the passage of a cable is the cable of the passages), Lemma 15.17 (`J` is a
range in `X_t ⊗ X_f`).

The realization word of the code on the cut range is that of the word of two host letters, so the crossing of the lift
word compressed from it (`jCutLiftSelf`) is the passage of the lift word through the two host letters compressed by
the inclusion `j` (`jCutLiftSelf_eq`), which is the cable of the four crossings of the total-zero lifts
(`jCutLiftSelf_pairCross`).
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
  Notation.InclIso Notation.InclAct Notation.RY Notation.HCY Notation.UReal Notation.CrossY_2 Notation.CoY

variable (Dm : (CoY) ⟶ (CoY)) (n : ℕ) (h : Y.JCutCodeLaws Dm n)
  (hs : ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = Y.jScale n)
  (hE : Y.JCutWireNat Dm)

set_option maxRecDepth 4000 in
/-- **The crossing of the lift word through the realization word of the comparison code, compressed by the
realization**, is the passage of the lift word through the two host letters (Lemma 15.16 preamble). -/
theorem jCutSortSelf_eq :
    (_ ◁ (Y.sortIota (Y.jCutSortCodeOld Dm n h hs hE)).hom) ≫
        Y.gradeLiftTreeCab (WireTree.ofList (Y.sortList (Y.jCutSortCodeOld Dm n h hs hE))) ≫
        ((EDagY).adjoint (Y.sortIota (Y.jCutSortCodeOld Dm n h hs hE)).hom ▷ _) =
      (((Y.cellCodeAlphabet).rLetters (HCY).rule).word jWordC).map := by
  have H : (ExtCY).wordObj ((Y.cellCodeAlphabet).rword jWordC) =
      Detectors.Alpha.aread (LObjY) ((RY).wire (Y.sortList (Y.jCutSortCodeOld Dm n h hs hE))).obj :=
    Y.sortWire_aread (Y.jCutSortCodeOld Dm n h hs hE)
  have H2 : Detectors.Alpha.aread (LObjY) ((RY).wire (Y.sortList (Y.jCutSortCodeOld Dm n h hs hE))).obj =
      (ExtCY).wordObj (Y.sortList (Y.jCutSortCodeOld Dm n h hs hE)) := Y.treeList_eq _
  have hι : (Y.sortIota (Y.jCutSortCodeOld Dm n h hs hE)).hom = (Y.cellCodeAlphabet).rincl jWordC ≫ eqToHom H :=
    rfl
  have hcc : ((ExtCY).cablePassage (fun b => ((Y.cellCodeFamily).q (.inr true) b).tensorLeft
        ((Y.cellCodeFamily).q (.inr false) b)) ((Y.cellCodeAlphabet).rword jWordC)).map =
      transportCross (H.trans H2)
        ((ExtCY).cablePassage (fun b => Y.gradeLiftPass b) (Y.sortList (Y.jCutSortCodeOld Dm n h hs hE))).map :=
    (transport_cablePassage (ExtCY) _ (Y.jWordC_rword) (H.trans H2)).trans
      (congrArg (transportCross (H.trans H2))
        (cablePassage_map_congr (ExtCY) (fun b => (Y.gradeLiftPass_map b).symm) _))
  have hrel := (Y.cellCodeAlphabet).relates_rincl (HCY).rule jWordC
  unfold Passage.Relates at hrel
  have hL := Y.gradeLiftTreeCab_list (Y.sortList (Y.jCutSortCodeOld Dm n h hs hE))
  exact cross_of_rincl ((Y.cellCodeAlphabet).rincl jWordC) ((Y.cellCodeAlphabet).rincl_iso _) H H2 _ _ hcc _ hrel
    hι hL

/-- **The crossing of the lift word through itself, compressed from the realization word of the comparison code, is
the passage of the lift word through the two host letters compressed by the inclusion `j` of `X_t ⊗ X_f`**
(Lemma 15.16 preamble, Lemma 15.17). -/
theorem jCutLiftSelf_eq :
    Y.jCutLiftSelf Dm n h hs hE =
      (_ ◁ (InclY)) ≫ (((Y.cellCodeAlphabet).rLetters (HCY).rule).word jWordC).map ≫
        ((EDagY).adjoint (InclY) ▷ _) :=
  (whisker_conj_comp (InclY) (Y.sortIota (Y.jCutSortCodeOld Dm n h hs hE)).hom _).trans
    (congrArg (fun T => (_ ◁ (InclY)) ≫ T ≫ ((EDagY).adjoint (InclY) ▷ _)) (Y.jCutSortSelf_eq Dm n h hs hE))

/-- **The crossing of the lift word through itself, compressed from the realization word of the comparison code, is
the cable of the four crossings of the total-zero lifts of the two probes** (Lemma 15.16 preamble, Lemma 15.17): the
inclusion `j` is natural for the passages of the lift word, so the compression along `j` of its passage through the
two host letters is its passage through itself. -/
theorem jCutLiftSelf_pairCross :
    Y.jCutLiftSelf Dm n h hs hE =
      Codes.pairSelfCross ((CrossY) (.inr true) (.inr true)) ((CrossY) (.inr false) (.inr true))
        ((CrossY) (.inr true) (.inr false)) ((CrossY) (.inr false) (.inr false)) :=
  (Y.jCutLiftSelf_eq Dm n h hs hE).trans
    ((conj_of_natural (InclY) (InclIso) Y.jLiftIncl_pairNatural).trans Y.pairWord_map)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
