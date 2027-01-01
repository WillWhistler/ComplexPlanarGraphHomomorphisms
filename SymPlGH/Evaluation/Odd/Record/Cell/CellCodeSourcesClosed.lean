module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeSourcesAssembly
public import SymPlGH.Evaluation.Odd.Record.Cell.CellGradeB2
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCompUnitCut
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeSymmOld

/-!
# The data of the codes of every cell from the comparison codes (Section 15)

Lemma 15.16 (the anchor rule at the units of the codes), Lemma 15.17.

The lifts carry the slot-conjugate classes of the passages of the grade code and of the code of the centre
(`conjLift_gradeSortPass`, `conjLift_centreSortPass`), so those of the codes at the sorts follow from those of the
comparison codes (`cellSorts_conjLift`). The crossings of the codes at the sorts are symmetric by the bridges of the
codes and the two-pair symmetry of their realizations (`oldCodes_symm_of_bridges`). So the codes of every cell have
their data from the comparison codes with their self-passage laws, bridges and
passages carried by the lifts, the two-pair symmetry and ranked readers (`cellCodeSourcesEvery_of_compParts`).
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

/-- The slot-conjugate classes of the realization of a map that the lifts carry, in the form of the grade and centre
codes, are those of `ConjLiftNatural`. -/
theorem conjLiftNatural_of_form {T T' : (onePairRead Y).𝒜} {h : T ⟶ T'} (H : ConjLiftForm (Y := Y) h) :
    Y.ConjLiftNatural h :=
  H

/-- The passages of the codes at the sorts are those of the realizations of the codes. -/
theorem sortsRealized_conjLift (hper : 2 < period) (sc : RNatSort → CellSortCode Y) (t : RNatSort) (b : Bool)
    (H : Y.ConjLiftNatural ((Y.sortRealized (sc t) hper).pass b)) :
    Y.ConjLiftNatural ((Y.sortsRealized hper sc t).pass b) :=
  H

/-- **The lifts carry the slot-conjugate classes of the passages of the codes at the sorts** (for
Lemma 15.17): at the grade code and the code of the centre by their units, at the comparison codes by assumption. -/
theorem cellSorts_conjLift (Hg : CellLetterData Y Y.gradeWordCode Y.gradeLetterPasses)
    (Hz : CellLetterData Y (zWordCode Y) (centreLetterPasses Y)) (comp : Fin 2 → CellSortCode Y) (hper : 2 < period)
    (hc : ∀ j b, Y.ConjLiftNatural ((Y.sortRealized (comp j) hper).pass b)) :
    ∀ t b, Y.ConjLiftNatural ((Y.sortsRealized hper (Y.cellSorts Hg Hz comp) t).pass b)
  | .grade, b => by
    have h₁ := Y.conjLift_gradeSortPass Hg hper b
    have h₂ := Y.conjLiftNatural_of_form h₁
    exact Y.sortsRealized_conjLift hper (Y.cellSorts Hg Hz comp) .grade b h₂
  | .centre, b => by
    have h₁ := Y.conjLift_centreSortPass Hz hper b
    have h₂ := Y.conjLiftNatural_of_form h₁
    exact Y.sortsRealized_conjLift hper (Y.cellSorts Hg Hz comp) .centre b h₂
  | .comp j, b => by
    have h₁ := hc j b
    exact Y.sortsRealized_conjLift hper (Y.cellSorts Hg Hz comp) (.comp j) b h₁

end RNatCell

/-- **The data of the codes of every cell from the comparison codes** (Lemmas 15.16 and 15.17, Lemma 15.17): at every
cell, comparison codes `comp` passing their own words multiplicatively, bridged, with passages whose slot-conjugate
classes the lifts carry, the two-pair symmetry of the realizations of the codes at the sorts, ranked readers of the
comparison codes acting through the legs of the pair, and the comparison codes the comparison code of the cell. -/
theorem cellCodeSourcesEvery_of_compParts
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
          (j : Fin 2), (comp C hs finite roots pair S cell j).SelfPassMul)
    (Bc : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (j : Fin 2), cell.CellSortBridge (comp C hs finite roots pair S cell j))
    (hJ : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite),
          cell.CutComp (comp C hs finite roots pair S cell))
    (hc : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (j : Fin 2) (b : Bool),
          cell.ConjLiftNatural ((cell.sortRealized (comp C hs finite roots pair S cell j) (two_lt_two_pow hs)).pass b))
    (hsym : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite) s' t,
          let X := cell.sortsRealized (two_lt_two_pow hs)
            (cell.cellSorts cell.gradeLetterDataOld cell.centreLetterDataOld (comp C hs finite roots pair S cell))
          cell.TwoPairSymm₂ (X s').proj (X t).proj ((X s').cutCab (WireTree.ofList (X t).l))
            ((X t).cutCab (WireTree.ofList (X s').l)))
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
  cellCodeSourcesEvery_of_parts comp hcomp Bc hJ
    (fun C hs finite roots pair _ _ S cell => cell.cellSorts_conjLift cell.gradeLetterDataOld
      cell.centreLetterDataOld (comp C hs finite roots pair S cell) (two_lt_two_pow hs)
      (hc C hs finite roots pair S cell))
    (fun C hs finite roots pair _ _ S cell => cell.oldCodes_symm_of_bridges (two_lt_two_pow hs)
      (comp C hs finite roots pair S cell)
      (cell.cellSortBridges cell.gradeLetterDataOld cell.centreLetterDataOld (comp C hs finite roots pair S cell)
        (cell.centreSortBridge cell.centreLetterDataOld) (Bc C hs finite roots pair S cell))
      (hsym C hs finite roots pair S cell))
    J hJc

end SymPlGH.Evaluation.Odd.Record
