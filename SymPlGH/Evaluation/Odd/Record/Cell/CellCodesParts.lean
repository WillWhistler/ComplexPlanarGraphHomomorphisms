module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeSourcesClosed
public import SymPlGH.Evaluation.Odd.Record.RankedReadersAct
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJMiddleRead
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.NestedCup
public import SymPlGH.Evaluation.Odd.Chains.WireHostAction
public import SymPlGH.Evaluation.Odd.Chains.PositionSeed
public import SymPlGH.Evaluation.Odd.Chains.BimImageRange
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCapLoop
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCornerRead
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Notation
public import SymPlGH.Evaluation.Odd.Chains.WireHostOuterUnits
public import SymPlGH.Evaluation.Odd.Chains.WireHostCForm
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJAssembly
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleOpened
/-!
# The parts of the codes of every cell

Lemmas 15.16 and 15.17,
Lemma 15.17.

The parts of the codes of every cell (`CellCodesParts`) are a family of comparison codes at every cell with its parts:
the comparison codes pass their own words multiplicatively, they are bridged, the lifts carry the slot-conjugate
classes of their passages, the realizations of the codes at the sorts have the two-pair symmetry, ranked readers of the
rank of the block dimension of the cell act through the legs of the pair, and the comparison codes at the sorts are the
comparison code of the cell. They give the data of the codes of every cell (`CellCodesParts.cell_code_sources_every`),
and so the codes of the verification component at every cell (`CellCodesParts.rnatCodesAtCells`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Codes

set_option genSizeOfSpec false in
set_option genInjectivity false in
/-- **The parts of the codes of every cell** (Lemmas 15.16 and 15.17,
Lemma 15.17): a family of comparison codes at every cell with its parts. -/
structure CellCodesParts where
  /-- The comparison codes at every cell. -/
  comp : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
    (C : FramedCyclicPresentation D (2 ^ s)) (_ : 1 < s) (finite : C.HasFiniteRawType), D.ConjugationRoots →
      ∀ (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
        [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite),
        Fin 2 → RNatCell.CellSortCode cell
  /-- The comparison codes pass their own words multiplicatively. -/
  hself : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
    (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
      (roots : D.ConjugationRoots)
      (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
        [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
        (j : Fin 2), (comp C hs finite roots pair S cell j).SelfPassMul
  /-- The bridges of the comparison codes to anchored ranges of words of two lifts. -/
  bridge : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
    (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
      (roots : D.ConjugationRoots)
      (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
        [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
        (j : Fin 2), cell.CellSortBridge (comp C hs finite roots pair S cell j)
  /-- The comparison codes are on the cut range. -/
  hJ : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
    (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
      (roots : D.ConjugationRoots)
      (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
        [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite),
        cell.CutComp (comp C hs finite roots pair S cell)
  /-- The lifts carry the slot-conjugate classes of the passages of the comparison codes. -/
  conj_lift : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
    (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
      (roots : D.ConjugationRoots)
      (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
        [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
        (j : Fin 2) (b : Bool),
        cell.ConjLiftNatural ((cell.sortRealized (comp C hs finite roots pair S cell j) (two_lt_two_pow hs)).pass b)
  /-- The two-pair symmetry of the realizations of the codes at the sorts. -/
  hsym : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
    (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
      (roots : D.ConjugationRoots)
      (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
        [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite) s' t,
        let X := cell.sortsRealized (two_lt_two_pow hs)
          (cell.cellSorts cell.gradeLetterDataOld cell.centreLetterDataOld (comp C hs finite roots pair S cell))
        cell.TwoPairSymm₂ (X s').proj (X t).proj ((X s').cutCab (WireTree.ofList (X t).l))
          ((X t).cutCab (WireTree.ofList (X s').l))
  /-- Sub-code data of the comparison codes with the ranges of the sub-codes kept, and ranked readers of the codes with
  the comparison codes on their sub-codes at the places of every frame, of the rank of the block dimension of the cell,
  whose coordinates act through the legs of the pair, exist. -/
  J : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
    (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
      (roots : D.ConjugationRoots)
      (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
        [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite),
        Nonempty (Σ' (kc : Fin 2 → ℕ)
          (Dd : ∀ j, RNatCell.CellDiagData cell (comp C hs finite roots pair S cell j).K
            (comp C hs finite roots pair S cell j).Pw (kc j))
          (_ : cell.DiagNatQ (two_lt_two_pow hs) (cell.cellSorts cell.gradeLetterDataOld cell.centreLetterDataOld
            (comp C hs finite roots pair S cell)) kc Dd),
          ∀ L : CrossLaws (cell.oldCodesD (two_lt_two_pow hs) (comp C hs finite roots pair S cell) kc Dd),
            RNatCell.CellReadersActP cell
            (cell.oldCodesD (two_lt_two_pow hs) (comp C hs finite roots pair S cell) kc Dd) L)
  /-- The comparison codes on any sub-codes are pin-summed sub-codes of the comparison code of the cell. -/
  hJc : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
    (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
      (roots : D.ConjugationRoots)
      (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
        [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite),
        ∀ (kc : Fin 2 → ℕ) (Dd : ∀ j, RNatCell.CellDiagData cell (comp C hs finite roots pair S cell j).K
          (comp C hs finite roots pair S cell j).Pw (kc j)),
          cell.JCutCodesAtD (cell.oldSortsLeftD (two_lt_two_pow hs) (comp C hs finite roots pair S cell) kc Dd)

/-- **The data of the codes of every cell from their parts** (`cellCodeSourcesEvery_of_compParts`). -/
theorem CellCodesParts.cell_code_sources_every (H : CellCodesParts) : CellCodeSourcesEvery :=
  cellCodeSourcesEvery_of_compParts H.comp H.hself H.bridge H.hJ H.conj_lift H.hsym
    (fun C hs finite roots pair _ _ S cell => (H.J C hs finite roots pair S cell).some) H.hJc

/-- **The codes of the verification component at every cell from the parts of the codes** (Section 15). -/
theorem CellCodesParts.rnatCodesAtCells (H : CellCodesParts) : RNatCodesAtCells :=
  rnatCodesAtCells_of_every H.cell_code_sources_every

end SymPlGH.Evaluation.Odd.Record
