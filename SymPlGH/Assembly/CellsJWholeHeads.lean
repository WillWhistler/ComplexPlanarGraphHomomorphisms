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
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreHeadIdent
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeRelUnitHeads
public import SymPlGH.Evaluation.Odd.Codes.RelUnitPinCounit
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Assembly.Notation

/-!
# The heads and the relative-unit columns of the comparison codes of the whole bundle at every cell, both pairs
(Lemma 15.17)

See Lemma 15.17.

At every cell the comparison codes are the sub-codes of the whole bundle by definition (`cellsJWholeDiag` is
`CellDiagData.ofWhole` at both sorts), so the facts of the whole bundle hold at both pairs:

* `cellsJ_head_eq_relUnit`: **the head pin block beside `1` is the action of the relative unit**, `F_t = ρ(e_t)`, at
  both pairs (`wholeHead_eq_relUnit_zero`, `wholeHead_eq_relUnit_one`, `cellHeadPin_zero`, `cellHeadPin_one`);
* `cellsJ_relUnit_emb`: **the opened column of the relative unit at a point pair is the opened unit at that pin**,
  `(E e_t)_w = [w at t] (E η)_w` (`whole_relLeft`, the right unit law, `emb_relUnit_apply`).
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
open SymPlGH.Even.Record (pointReaders PassReaderNatural)
open ResolvedChargedData ResolvedChargedData.ExtendedReaders
open scoped Kronecker
open SymPlGH.Evaluation.Odd (OddSupportPair)

set_option quotPrecheck false
open scoped Notation.SCc Notation.DtD Notation.HWc Notation.cSc SymPlGH.Notation.KJ Notation.ActC Notation.QJ_2

/-- **The head pin block beside `1` is the action of the relative unit, at both pairs**: for the
place actions of the scaled legs, `F_t = Σ_x (e_t)_x Q_x`. -/
theorem cellsJ_head_eq_relUnit
    (hρ : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD) (j : Fin 2),
          ((openedNewCodes DtD L).family.code (Sum.inr (RNatSort.comp j))).PlaceAction
            (openedPointAction DtD L ActC j)) :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD) (a : Fin 2) (t : oneSlotPt S),
      RNatCell.cellHeadPin cell a t ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ) =
        ∑ x, RNatCell.sortsRelD cell (two_lt_two_pow hs) SCc
          (cellsJWholeDiag C hs finite roots pair S cell).1 (cellsJWholeDiag C hs finite roots pair S cell).2.1
            (RNatSort.comp a) x t • QJ a x := by
  intro q P Rp D s C hs finite roots pair inR inL S cell L a t
  match a with
  | 0 =>
    have e := RNatCell.cellHeadPin_zero cell t
    have h := crossApp% (@RNatCell.wholeHead_eq_relUnit_zero) q P Rp D (2 ^ s) (inferInstance : NeZero (2 ^ s)) pair
      S C finite inR inL cell (two_lt_two_pow hs) SCc L HWc
      ((cellsJWholeDiag C hs finite roots pair S cell).2.2.2.1 * cSc) (hρ C hs finite roots pair S cell L 0) t
    kernel_exact (congrArg (· ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ)) e).trans h
  | 1 =>
    have e := RNatCell.cellHeadPin_one cell t
    have h := crossApp% (@RNatCell.wholeHead_eq_relUnit_one) q P Rp D (2 ^ s) (inferInstance : NeZero (2 ^ s)) pair
      S C finite inR inL cell (two_lt_two_pow hs) SCc L HWc
      ((cellsJWholeDiag C hs finite roots pair S cell).2.2.2.1 * cSc) (hρ C hs finite roots pair S cell L 1) t
    kernel_exact (congrArg (· ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ)) e).trans h

/-- **The opened column of the relative unit at a point pair is the opened unit at that pin, at both pairs**
(Lemma 15.17): `(E e_t)_w = [w at t] (E η)_w`. -/
theorem cellsJ_relUnit_emb :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (j : Fin 2) (t : S.outer.X false × S.outer.X true) (w : openedIdx S (DtD (RNatSort.comp j)).word),
      ∑ g, (DtD (RNatSort.comp j)).emb w g * RNatCell.sortsRelD cell (two_lt_two_pow hs) SCc
          (cellsJWholeDiag C hs finite roots pair S cell).1 (cellsJWholeDiag C hs finite roots pair S cell).2.1
            (RNatSort.comp j) g t =
        (if w.1 = t then 1 else 0) * ∑ g, (DtD (RNatSort.comp j)).emb w g * (DtD (RNatSort.comp j)).code.η g () := by
  intro q P Rp D s C hs finite roots pair _ _ S cell j t w
  have hU := ((DtD (RNatSort.comp j)).code.frob.rightUnit).trans
    (RNatCell.sortsLeftD_code_P cell (two_lt_two_pow hs) SCc _ _ (.comp j))
  kernel_exact crossApp% (@emb_relUnit_apply) (openedIdx S (DtD (RNatSort.comp j)).word)
    (DtD (RNatSort.comp j)).code.H (inferInstance : Fintype (openedIdx S (DtD (RNatSort.comp j)).word))
    (inferInstance : DecidableEq (openedIdx S (DtD (RNatSort.comp j)).word))
    (inferInstance : Fintype (DtD (RNatSort.comp j)).code.H)
    (inferInstance : DecidableEq (DtD (RNatSort.comp j)).code.H) (DtD (RNatSort.comp j)).code.m
    (Matrix.of fun h (_ : Unit) => RNatCell.sortsRelD cell (two_lt_two_pow hs) SCc
      (cellsJWholeDiag C hs finite roots pair S cell).1 (cellsJWholeDiag C hs finite roots pair S cell).2.1
        (RNatSort.comp j) h t)
    (DtD (RNatSort.comp j)).code.η (DtD (RNatSort.comp j)).emb
    (fun x : openedIdx S (DtD (RNatSort.comp j)).word => if x.1 = t then (1 : ℂ) else 0)
    (RNatCell.whole_relLeft cell (two_lt_two_pow hs) SCc j t) hU w

end SymPlGH.Assembly.OuterJoin
