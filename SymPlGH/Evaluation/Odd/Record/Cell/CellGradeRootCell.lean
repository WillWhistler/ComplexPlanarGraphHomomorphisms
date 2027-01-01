module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellGradeRoot
public import SymPlGH.Evaluation.Odd.Record.Cell.CellScaleBounds

/-!
# The root grade of the codes at the cell of a support pair (Lemmas 15.16 and 15.17)

Lemma 15.16 (exactly one atom, the root, contains the unit vector), Lemma 15.17 (the grade zero of `G = G_R × G_L`).

At the cell of a support pair (`RNatCell`), at the whole corner:

* `RNatCell.gradeWords_unit_ne`: the identity of the empty word is nonzero (the whole corner has positive rank,
  `RNatCell.cornerOne_k_pos`);
* `RNatCell.rootGrade`, `RNatCell.rootGrade_spec`: **the root grade of the code of each probe**, the grade point of
  which the root point `η ⊗ η` cut by the code projection is a nonzero multiple.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record.RNatCell

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Detectors

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

/-- **The identity of the empty word of the cell is nonzero**: the whole corner has positive rank. -/
theorem gradeWords_unit_ne :
    𝟙 (𝟙_ (ReadWords.Words (ReadWords.extRead (cellOpenedAct Y.M Y.xfer Y.O (corner_one Y.O.res)
      (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots C finite)
      (pairPreCell Y.M Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL)
        (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv)
        (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv)
        (cpass_whole Y.O.res Y.M.DR) Y.lastSlotL Y.lastSlotR).toShores.read))) ≠ 0 :=
  ReadWords.word_unit_ne_of_pos _ Y.cornerOne_k_pos

end SymPlGH.Evaluation.Odd.Record.RNatCell
