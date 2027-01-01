module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeDataCell

/-!
# The data of the codes of every cell from its parts (Lemma 15.17)

Lemma 15.17.

At every cell: two comparison codes, passing their own words multiplicatively and
bridged to anchored ranges of words of two lifts; the slot-conjugate classes of the passages of the codes at the sorts
carried by the lifts; the symmetry of the crossings of the codes; and readers of the comparison codes. From these the
codes of every cell have their data (`cellCodeSourcesEvery_of_parts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

/-- **The data of the codes of every cell from its parts** (Lemma 15.17): at every support pair of
every two-power cyclic
presentation of period `2 ^ s`, `1 < s`, with finite raw type and conjugation roots, every charged support datum and
every cell there, comparison codes `comp` passing their own words multiplicatively and bridged, the slot-conjugate
classes of the passages of the codes at the sorts carried by the lifts, symmetric crossings of the codes, readers of
the comparison codes, and the comparison codes the comparison code of the cell. -/
theorem cellCodeSourcesEvery_of_parts
    (comp : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (_ : 1 < s) (finite : C.HasFiniteRawType), D.ConjugationRoots →
        ∀ (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite),
          Fin 2 → RNatCell.CellSortCode cell)
    (hcomp : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (j : Fin 2),
          (comp C hs finite roots pair S cell j).SelfPassMul)
    (Bc : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (j : Fin 2),
          cell.CellSortBridge (comp C hs finite roots pair S cell j))
    (hJ : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite),
          cell.CutComp (comp C hs finite roots pair S cell))
    (hpass : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite) t b,
          cell.ConjLiftNatural ((cell.sortsRealized (two_lt_two_pow hs) (cell.cellSorts cell.gradeLetterDataOld
            cell.centreLetterDataOld (comp C hs finite roots pair S cell)) t).pass b))
    (symm : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite),
          RNatCell.CrossSymmetric (cell.oldCodes (two_lt_two_pow hs) (comp C hs finite roots pair S cell)))
    (J : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite),
          Σ' (kc : Fin 2 → ℕ)
            (Dd : ∀ j, RNatCell.CellDiagData cell (comp C hs finite roots pair S cell j).K
              (comp C hs finite roots pair S cell j).Pw (kc j))
            (_ : cell.DiagNatQ (two_lt_two_pow hs) (cell.cellSorts cell.gradeLetterDataOld cell.centreLetterDataOld
              (comp C hs finite roots pair S cell)) kc Dd),
            ∀ L : CrossLaws (cell.oldCodesD (two_lt_two_pow hs) (comp C hs finite roots pair S cell) kc Dd),
              RNatCell.CellReadersActP cell
                (cell.oldCodesD (two_lt_two_pow hs) (comp C hs finite roots pair S cell) kc Dd) L)
    (hJc : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite),
          ∀ (kc : Fin 2 → ℕ) (Dd : ∀ j, RNatCell.CellDiagData cell (comp C hs finite roots pair S cell j).K
            (comp C hs finite roots pair S cell j).Pw (kc j)),
            cell.JCutCodesAtD (cell.oldSortsLeftD (two_lt_two_pow hs) (comp C hs finite roots pair S cell) kc Dd)) :
    CellCodeSourcesEvery :=
  cellCodeSourcesEvery_of_comp fun C hs finite roots pair _ _ S cell =>
    ⟨comp C hs finite roots pair S cell, hcomp C hs finite roots pair S cell, ⟨Bc C hs finite roots pair S cell⟩,
      hJ C hs finite roots pair S cell, hpass C hs finite roots pair S cell, symm C hs finite roots pair S cell,
      ⟨J C hs finite roots pair S cell⟩, hJc C hs finite roots pair S cell⟩

end SymPlGH.Evaluation.Odd.Record
