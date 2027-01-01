module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeSourcesBridges
public import SymPlGH.Evaluation.Odd.Record.Cell.CellGradeSelfPassMul

/-!
# The data of the codes of a cell from its comparison codes (Lemma 15.17)

Lemma 15.17.

The grade code passes its own word multiplicatively (`gradeSortCode_selfPassMul'`). So the data of the codes of a cell
still to be given (`CellCodeDataAt`) come from comparison codes with their
self-passage laws and bridges, the slot-conjugate classes of the passages of the codes carried by the lifts, the
symmetry of the crossings of the codes and the readers of the comparison codes (`CellCompDataAt`,
`cellCodeDataAt_of_comp`, `cellCodeSourcesEvery_of_comp`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

/-- **The comparison codes of a cell with their data** (Lemma 15.17), at a period above `2`:
two codes of the cell passing their own words multiplicatively, with bridges to
anchored ranges of words of two lifts, such that the lifts carry the slot-conjugate classes of the passages of the
codes at the sorts, the crossings of the codes are symmetric, the comparison codes have readers acting
through the legs of the pair, and they are the comparison code of the cell. -/
def CellCompDataAt (hper : 2 < period) : Prop :=
  ∃ comp : Fin 2 → CellSortCode Y,
    (∀ j, (comp j).SelfPassMul) ∧ Nonempty (∀ j, Y.CellSortBridge (comp j)) ∧ Y.CutComp comp ∧
    (∀ t b, Y.ConjLiftNatural
      ((Y.sortsRealized hper (Y.cellSorts Y.gradeLetterDataOld Y.centreLetterDataOld comp) t).pass b)) ∧
    CrossSymmetric (Y.oldCodes hper comp) ∧
    Nonempty (Σ' (kc : Fin 2 → ℕ) (Dd : ∀ j, CellDiagData Y (comp j).K (comp j).Pw (kc j))
      (_ : Y.DiagNatQ hper (Y.cellSorts Y.gradeLetterDataOld Y.centreLetterDataOld comp) kc Dd),
      ∀ L : CrossLaws (Y.oldCodesD hper comp kc Dd), RNatCell.CellReadersActP Y (Y.oldCodesD hper comp kc Dd) L) ∧
    ∀ (kc : Fin 2 → ℕ) (Dd : ∀ j, CellDiagData Y (comp j).K (comp j).Pw (kc j)),
      Y.JCutCodesAtD (Y.oldSortsLeftD hper comp kc Dd)

/-- **The data of the codes of a cell from its comparison codes** (Lemma 15.17): the grade code
passes its own word multiplicatively. -/
theorem cellCodeDataAt_of_comp {hper : 2 < period} (h : Y.CellCompDataAt hper) : Y.CellCodeDataAt hper := by
  obtain ⟨comp, hcomp, hB, hcut, hpass, symm, hJ, hJc⟩ := h
  exact ⟨comp, Y.gradeSortCode_selfPassMul' Y.gradeLetterDataOld, hcomp, hB, hcut, hpass, symm, hJ, hJc⟩

end RNatCell

/-- **The data of the codes of every cell from its comparison codes** (Lemma 15.17). -/
theorem cellCodeSourcesEvery_of_comp
    (h : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType), D.ConjugationRoots →
        ∀ (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite),
          cell.CellCompDataAt (two_lt_two_pow hs)) :
    CellCodeSourcesEvery :=
  cellCodeSourcesEvery_of_bridges fun C hs finite roots pair _ _ S cell =>
    cell.cellCodeDataAt_of_comp (h C hs finite roots pair S cell)

end SymPlGH.Evaluation.Odd.Record
