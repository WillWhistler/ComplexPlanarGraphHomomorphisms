module

public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreBridge
public import SymPlGH.Evaluation.Odd.Record.Cell.CellGradeFlips
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreLetterData
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeSourcesEvery

/-!
# The data of the codes of every cell from the bridges (Section 15)

See Section 15.

The data of the grade code and of the code of the centre at their opened words come from the old naturality of the
readings (`gradeLetterDataOld`, `centreLetterDataOld`), and the opened codes at the sorts are the codes of the cell.
With comparison codes, their bridges, the self-passage laws of the grade code and of
the comparison codes, the slot-conjugate classes of the passages of the codes through the letters carried by the
lifts, the symmetry of the crossings and the readers of the comparison codes at every cell, every cell has the data
of its codes (`cellCodeSourcesEvery_of_bridges`).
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

/-- The codes of the cell at the sorts, given at their left letters, for given comparison codes: the grade code and the
code of the centre at the data from the old naturality. -/
abbrev oldSortsLeft (hper : 2 < period) (comp : Fin 2 → CellSortCode Y) : RNatSort → LeftOpenedCode S :=
  Y.sortsLeft hper (Y.cellSorts Y.gradeLetterDataOld Y.centreLetterDataOld comp)

/-- The opened codes of the cell at the sorts for given comparison codes. -/
abbrev oldCodes (hper : 2 < period) (comp : Fin 2 → CellSortCode Y) : RNatSort → OpenedCode S :=
  cellCodes Y (Y.oldSortsLeft hper comp)

/-- The codes of the cell at the sorts, given at their left letters, for given comparison codes on pin-summed
sub-codes: the grade code and the code of the centre at the data from the old naturality. -/
abbrev oldSortsLeftD (hper : 2 < period) (comp : Fin 2 → CellSortCode Y) (kc : Fin 2 → ℕ)
    (Dd : ∀ j, CellDiagData Y (comp j).K (comp j).Pw (kc j)) : RNatSort → LeftOpenedCode S :=
  Y.sortsLeftD hper (Y.cellSorts Y.gradeLetterDataOld Y.centreLetterDataOld comp) kc Dd

/-- The opened codes of the cell at the sorts for given comparison codes on pin-summed sub-codes. -/
abbrev oldCodesD (hper : 2 < period) (comp : Fin 2 → CellSortCode Y) (kc : Fin 2 → ℕ)
    (Dd : ∀ j, CellDiagData Y (comp j).K (comp j).Pw (kc j)) : RNatSort → OpenedCode S :=
  cellCodes Y (Y.oldSortsLeftD hper comp kc Dd)

/-- **The crossings of opened codes at the sorts are symmetric on the projections** (for Lemma 15.17): at every two
sorts, the crossing of the codes times the tensor product of their projections is the adjoint of the reversed crossing
times the same product. -/
def CrossSymmetric (Dt : RNatSort → OpenedCode S) : Prop :=
  ∀ s t, newCross (Dt t) (Dt s) * ((Dt t).code.P ⊗ₖ (Dt s).code.P) =
    (newCross (Dt s) (Dt t))ᴴ * ((Dt t).code.P ⊗ₖ (Dt s).code.P)

/-- **The data of the codes of a cell still to be given, with the grade code and the code of the centre at the data
from the old naturality** (Lemma 15.17), at a period above `2`: two
comparison codes with their bridges, the self-passage laws of the grade code and of
the comparison codes, the slot-conjugate classes of the passages of the codes through the letters carried by the
lifts, the symmetry of the crossings, sub-code data of the comparison codes with readers at the codes with the
comparison codes on their sub-codes, and the comparison codes pin-summed sub-codes of the comparison code of the
cell. -/
def CellCodeDataAt (hper : 2 < period) : Prop :=
  ∃ comp : Fin 2 → CellSortCode Y,
    (Y.gradeSortCode Y.gradeLetterDataOld).SelfPassMul ∧ (∀ j, (comp j).SelfPassMul) ∧
    Nonempty (∀ j, Y.CellSortBridge (comp j)) ∧ Y.CutComp comp ∧
    (∀ t b, Y.ConjLiftNatural
      ((Y.sortsRealized hper (Y.cellSorts Y.gradeLetterDataOld Y.centreLetterDataOld comp) t).pass b)) ∧
    CrossSymmetric (Y.oldCodes hper comp) ∧
    Nonempty (Σ' (kc : Fin 2 → ℕ) (Dd : ∀ j, CellDiagData Y (comp j).K (comp j).Pw (kc j))
      (_ : Y.DiagNatQ hper (Y.cellSorts Y.gradeLetterDataOld Y.centreLetterDataOld comp) kc Dd),
      ∀ L : CrossLaws (Y.oldCodesD hper comp kc Dd), RNatCell.CellReadersActP Y (Y.oldCodesD hper comp kc Dd) L) ∧
    ∀ (kc : Fin 2 → ℕ) (Dd : ∀ j, CellDiagData Y (comp j).K (comp j).Pw (kc j)),
      Y.JCutCodesAtD (Y.oldSortsLeftD hper comp kc Dd)

/-- **The data of the codes of a cell from the data still to be given.** -/
theorem cellCodeSources_of_dataAt {hper : 2 < period} (h : Y.CellCodeDataAt hper) :
    Nonempty (Y.CellCodeSources hper) := by
  obtain ⟨comp, hgrade, hcomp, ⟨Bc⟩, hJ, hpass, symm, ⟨⟨kc, Dd, hQ, J⟩⟩, hJc⟩ := h
  exact ⟨Y.codeSourcesOfBridges Y.gradeLetterDataOld Y.centreLetterDataOld comp hper hgrade hcomp Bc hJ hpass
    (Y.oldCodes hper comp) rfl symm kc Dd hQ J (hJc kc Dd)⟩

end RNatCell

/-- **The data of the codes of every cell** (Lemma 15.17), from
the data still to be given at every cell. -/
theorem cellCodeSourcesEvery_of_bridges
    (h : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType), D.ConjugationRoots →
        ∀ (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite),
          cell.CellCodeDataAt (two_lt_two_pow hs)) :
    CellCodeSourcesEvery :=
  fun C hs finite roots pair _ _ S cell => cell.cellCodeSources_of_dataAt (h C hs finite roots pair S cell)

end SymPlGH.Evaluation.Odd.Record
