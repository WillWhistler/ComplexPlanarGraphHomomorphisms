module

public import SymPlGH.Assembly.CellsJLegsGramHeadCount
public import SymPlGH.Evaluation.Odd.Codes.PlaceGramOneColumn
public import SymPlGH.Assembly.Notation

/-!
# The Gram of the slices of the scaled legs at every cell from one isolated passed column
Lemma 15.17

Section 15 (a live place gives one independent column of the
cut span, and comparison with the scalar of the Gram forces `c = b`).

At every cell and pair the passed action `ρ` has a scalar Gram `c P` off its kernel (`openedPointAction_gram_eq_smul`),
and the head `F = B(o, o) ⊗ 1` at the copied pin is the combination `Σ_h e_h ρ_h` with `e = e_o` the column of the
relative unit (`cellsJ_head_eq_relUnit`). One isolated passed column of value `k d_B` (`OneColumnWitness`) then gives
the Gram `d_B P` (`cellsJLegs_gram_of_oneColumn`, through `gram_one_marginal_witness`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedVariables false

namespace SymPlGH.Assembly.OuterJoin

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Evaluation.Parity
open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
  SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Detectors
  SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix SymPlGH.Evaluation.Odd.Record
open SymPlGH.Even.Record (pointReaders)
open scoped Kronecker
open SymPlGH.Evaluation.Odd (OddSupportPair)

set_option quotPrecheck false
open scoped Notation.SCc Notation.DtD Notation.HWc Notation.cSc SymPlGH.Notation.Lp Notation.cwD Notation.ActC
  SymPlGH.Notation.KJ Notation.QJ Notation.eo Notation.FH

/-- **The Gram of the slices of the scaled legs at every cell from one isolated passed column**
(Lemma 15.17): from the actuality of the adjoint coaction of the slices (`hadj`), their place actions (`hρ`),
and at each pair one isolated passed column for the head `F = B(o, o) ⊗ 1` of value `k d_B` (`hcol`), the Gram of the
slices is `d_B` times the projection off its kernel. -/
theorem cellsJLegs_gram_of_oneColumn
    (hadj : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD) (j : Fin 2),
        (fun (cy : (DtD (RNatSort.comp j)).code.H × WordIdx (fun _ : Fin (Charged.dLetters (2 ^ s)) => q)
            (chargedPair (2 ^ s) j)) y => (placeSlice (openedPointAction DtD L ActC j) cy.1)ᴴ cy.2 y) ∈
          (Lp).currentCodeMapBank
          (shores (cwD (chargedPair (2 ^ s) j)))
          (Fin.append (shores (openedKeptWord D (2 ^ s) (DtD (RNatSort.comp j)).word))
            (shores (cwD (chargedPair (2 ^ s) j))))
          (currents (cwD (chargedPair (2 ^ s) j)))
          (Fin.append (currents (openedKeptWord D (2 ^ s) (DtD (RNatSort.comp j)).word))
            (currents (cwD (chargedPair (2 ^ s) j))))
          (pairPinChart D (2 ^ s) j)
          (orderedProductChart (openedKeptChart S (DtD (RNatSort.comp j)).word * (DtD (RNatSort.comp j)).emb)
            (pairPinChart D (2 ^ s) j)))
    (hρ : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD) (j : Fin 2),
        ((openedNewCodes DtD L).family.code (Sum.inr (RNatSort.comp j))).PlaceAction (openedPointAction DtD L ActC j))
    (hcol : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD) (j : Fin 2),
        Nonempty (OneColumnWitness (placeSlice (openedPointAction DtD L ActC j)) (FH j) (cell.hostDB : ℂ))) :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD) (j : Fin 2),
        famGram (placeSlice (openedPointAction DtD L ActC j)) =
          (cell.hostDB : ℂ) • kerProj (famGramCols (placeSlice (openedPointAction DtD L ActC j))) := by
  intro q P Rp D s C hs finite roots pair _ _ S cell L j
  have hcG := openedPointAction_gram_eq_smul C finite cell.conj cell.keep ActC j
    (hadj C hs finite roots pair S cell L j)
  have hF := cellsJ_head_eq_relUnit hρ C hs finite roots pair S cell L j (RNatCell.cellPairPt S)
  have hW := hcol C hs finite roots pair S cell L j
  cases hcG with
  | intro c hG =>
    cases hW with
    | intro W =>
      kernel_exact W.gram hG _ hF

end SymPlGH.Assembly.OuterJoin
