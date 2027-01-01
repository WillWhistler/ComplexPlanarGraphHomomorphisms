module

public import SymPlGH.Assembly.SolutionOpenWired
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedPointGramScalar
public import SymPlGH.Evaluation.Odd.Codes.PlaceGramIdemPoint
public import SymPlGH.Evaluation.Odd.Codes.PlaceGramPointWitness
public import SymPlGH.Evaluation.Odd.Codes.PlaceLiveSupport
public import SymPlGH.Evaluation.Odd.Codes.FrobCommLiteral
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedReadersOfAction
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortsLeftDiag
public import SymPlGH.Evaluation.Odd.Record.R.RNatCellCodes
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostDBPos
public import SymPlGH.Evaluation.Odd.Codes.PlaceGramOneHead

public import SymPlGH.Assembly.Notation

/-!
# The Gram of the slices of the scaled legs at every cell from one live witness or one head (Lemma 15.17)

See Lemma 15.17.

At every cell and pair one vector `e` of the comparison code whose counit product vanishes on the kernel, of trace
`d_B` times its nonzero counit, fixes the scalar Gram of the slices to `d_B`
(`RNatCell.cellJ_gram_eq_hostDB_of_kernel`): `cellsJLegs_gram_of_kernel`, both pairs.

Alternatively, at every cell and pair the slices of the scaled legs have a scalar Gram off their kernel
(`openedPointAction_gram_eq_smul`, from the actuality of their adjoint coaction). One head `F = Σ_h e_h Q_h`, for
instance the head `B(o, o) ⊗ 1` of the relative unit at the copied point pair, whose trace is `d_B` times the trace of
the left multiplication by `e` on the live part and not zero, fixes the scalar to `d_B` (`place_gram_of_one_head`):
`cellsJLegs_gram_of_head`. No minimal idempotent, faithfulness or trace law at other points is used.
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
  SymPlGH.Notation.KJ Notation.QJ

/-- **The Gram of the slices of the scaled legs at every cell is `d_B` times the projection off its kernel, from one
head** (Lemma 15.17): from the actuality of the adjoint coaction of the slices (`hadj`), their place actions
(`hρ`), and at each pair one combination `F = Σ_h e_h Q_h` of the slices with `tr F = d_B tr(P L_e) ≠ 0`, `P` the
projection off the kernel and `L_e` the left multiplication by `e` (`hhead`). -/
theorem cellsJLegs_gram_of_head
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
    (hhead : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD) (j : Fin 2),
        ∃ e : (KJ j).H → ℂ,
          (∑ h, e h • QJ j h).trace = (cell.hostDB : ℂ) *
            ((kerProj (famGramCols (placeSlice (openedPointAction DtD L ActC j))) : Matrix (KJ j).H (KJ j).H ℂ) *
              frobeniusLeftAction (KJ j).m (Matrix.of fun h (_ : Unit) => e h)).trace ∧
          (∑ h, e h • QJ j h).trace ≠ 0) :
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
  cases hcG with
  | intro c hG =>
    have he := hhead C hs finite roots pair S cell L j
    cases he with
    | intro e hcn =>
      cases hcn with
      | intro hc hn =>
        kernel_exact place_gram_of_one_head (hρ C hs finite roots pair S cell L j) e _ _ hG rfl hc hn

end SymPlGH.Assembly.OuterJoin
