module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortMulRead
public import SymPlGH.Evaluation.Odd.Record.Cell.CellGradeSortCode
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreSelfPass
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeSquares
public import SymPlGH.Evaluation.Odd.Record.R.RNatCellInputsAt
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortsLeft
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The data of the new codes at the reading of a cell from codes of the cell (Section 15)

Lemma 15.17 (the codes of the cell realized on the words of their realization lists, with their products as maps of the
words; the squares of the crossings over two independent slot pairs), Section 15 (the passage of a code through its own
word fixes its product on the range), Lemma 15.17 (the grade code, the code of the centre and the comparison codes).

For a period above `2` and a code of the cell for every sort (`CellSortCode`), each with the self-passage law:

* `sortsLeft` (`CellSortsLeft`): the codes at their left letters;
* `sortsRealized`: the codes realized on the words of their realization lists (`sortRealized`);
* `sortsPremises`: the realized data of the codes at the reading of the cell (`CellRealizedPremises`), with the
  reading over two independent slot pairs of the cell (`kPairRead`) and its squares from their frame readings
  (`kPairRead_sqE_of_readings`, `kPairRead_sqP_of_readings`, `kPairRead_sqPass_of_readings`), the products of the
  realized codes (`sortRealizedMul`), and the symmetry of the crossings;
* `cellSorts` (`CellSortsLeft`): the codes of the cell at the sorts, the grade code (`gradeSortCode`), the code of the
  centre (`centreSortCode`) and two comparison codes; its self-passage laws (`cellSorts_selfPassMul`), the law of the
  centre from `centreSortCode_selfPassMul`;
* `cellSortsPremises`, `cellSortsInputs`: the realized data and inputs of these full codes;
* `CellCodeSources`: the data of the codes of the cell still to be given, with the comparison codes on their
  pin-summed sub-codes (`sortsLeftD`), whose ranges the passages of the full codes keep (`DiagNatQ`); the sub-codes
  keep the realizations of their full codes, so the data give the data of the new codes at the cell
  (`CellCodeSources.cellPremises`) and the codes of the verification component at every cell
  (`rnatCodesAtCells_of_sources`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.Alpha SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.AlphY Notation.LObjY Notation.EActY


section Sorts

variable (hper : 2 < period) (sc : RNatSort → CellSortCode Y)

/-- **The codes of the cell at the sorts realized on the words of their realization lists** (for Lemma 15.17),
at a period above `2`: the realization of each code (`sortRealized`). -/
noncomputable def sortsRealized : ∀ t, RealizedCode (onePairRead Y) (cellCodes Y (Y.sortsLeft hper sc) t) :=
  fun t => Y.sortRealized (sc t) hper

/-- The products of the realized codes, from the self-passage laws: the products of the realizations. -/
noncomputable def sortsRealizedMul (hself : ∀ t, (sc t).SelfPassMul) (t : RNatSort) :
    RealizedMul (Y.sortsRealized hper sc t) :=
  Y.sortRealizedMul (sc t) hper (hself t)

/-- **The realized data of the codes of the cell at the sorts at the reading of the cell** (Lemma 15.17), at a period
above `2`: the codes realized on the words of their realization lists, their products as maps of the words from the
self-passage laws, the reading over two independent slot pairs of the cell with the squares of the crossings from their
frame readings, and the symmetry of the crossings. -/
noncomputable def sortsPremises (hself : ∀ t, (sc t).SelfPassMul)
    (hrE : ∀ s t, FrameReadings Y (secondPair Y) ((onePairRead Y).wire (Y.sortsRealized hper sc s).l)
      (Y.sortsRealized hper sc t).range ((Y.sortsRealized hper sc s).cutCab
        (WireTree.ofList (Y.sortsRealized hper sc t).l))
      ((Y.sortsRealized hper sc s).cutCab (WireTree.ofList (Y.sortsRealized hper sc t).l)))
    (hr_p : ∀ s t, FrameReadings Y (secondPair Y) ((onePairRead Y).wire (Y.sortsRealized hper sc s).l)
      (Y.sortsRealized hper sc t).proj ((Y.sortsRealized hper sc s).cutCab
        (WireTree.ofList (Y.sortsRealized hper sc t).l))
      ((Y.sortsRealized hper sc s).cutCab (WireTree.ofList (Y.sortsRealized hper sc t).l)))
    (hrPass : ∀ s t b, FrameReadings Y (secondPair Y) ((onePairRead Y).wire (Y.sortsRealized hper sc s).l)
      ((Y.sortsRealized hper sc t).pass b)
      ((Y.sortsRealized hper sc s).cutCab
        (.tensor (WireTree.ofList (Y.sortsRealized hper sc t).l) (.letter b)))
      ((Y.sortsRealized hper sc s).cutCab
        (.tensor (.letter b) (WireTree.ofList (Y.sortsRealized hper sc t).l))))
    (Dt : RNatSort → OpenedCode S) (hDt : Dt = cellCodes Y (Y.sortsLeft hper sc))
    (symm : ∀ s t, newCross (Dt t) (Dt s) * ((Dt t).code.P ⊗ₖ (Dt s).code.P) =
      (newCross (Dt s) (Dt t))ᴴ * ((Dt t).code.P ⊗ₖ (Dt s).code.P)) :
    CellRealizedPremises Y (Y.sortsLeft hper sc) where
  Kp := kPairRead Y
  X := Y.sortsRealized hper sc
  Mt := Y.sortsRealizedMul hper sc hself
  sqE := kPairRead_sqE_of_readings Y (Y.sortsLeft hper sc) (Y.sortsRealized hper sc) hrE
  sqP := kPairRead_sqP_of_readings Y (Y.sortsLeft hper sc) (Y.sortsRealized hper sc) hr_p
  sqPass := kPairRead_sqPass_of_readings Y (Y.sortsLeft hper sc) (Y.sortsRealized hper sc) hrPass
  symm := hDt ▸ symm

end Sorts

section Cell

variable (Hg : CellLetterData Y Y.gradeWordCode Y.gradeLetterPasses)
  (Hz : CellLetterData Y (zWordCode Y) (centreLetterPasses Y)) (comp : Fin 2 → CellSortCode Y)

/-- **The self-passage laws of the codes of the cell at the sorts** (for Lemma 15.17): the law of the centre
holds since the centre is braided commutative; those of the grade code and of the comparison codes are given. -/
theorem cellSorts_selfPassMul (hgrade : (Y.gradeSortCode Hg).SelfPassMul) (hcomp : ∀ j, (comp j).SelfPassMul) :
    ∀ t, (Y.cellSorts Hg Hz comp t).SelfPassMul
  | .grade => hgrade
  | .centre => Y.centreSortCode_selfPassMul Hz
  | .comp j => hcomp j

variable (hper : 2 < period)

open scoped Notation.XY_DtY

/-- **The realized data of the full codes of the cell at the reading of the cell** (Lemma 15.17), at a period above `2`:
the grade code, the code of the centre and the comparison codes realized on the words of their realization lists, with
the self-passage laws of the grade code and of the comparison codes, the frame readings of the squares of the crossings
and the symmetry of the crossings. -/
noncomputable def cellSortsPremises (hgrade : (Y.gradeSortCode Hg).SelfPassMul) (hcomp : ∀ j, (comp j).SelfPassMul)
    (hrE : ∀ s t, FrameReadings Y (secondPair Y) ((onePairRead Y).wire (XY s).l) (XY t).range
      ((XY s).cutCab (WireTree.ofList (XY t).l)) ((XY s).cutCab (WireTree.ofList (XY t).l)))
    (hr_p : ∀ s t, FrameReadings Y (secondPair Y) ((onePairRead Y).wire (XY s).l) (XY t).proj
      ((XY s).cutCab (WireTree.ofList (XY t).l)) ((XY s).cutCab (WireTree.ofList (XY t).l)))
    (hrPass : ∀ s t b, FrameReadings Y (secondPair Y) ((onePairRead Y).wire (XY s).l) ((XY t).pass b)
      ((XY s).cutCab (.tensor (WireTree.ofList (XY t).l) (.letter b)))
      ((XY s).cutCab (.tensor (.letter b) (WireTree.ofList (XY t).l))))
    (Dt : RNatSort → OpenedCode S) (hDt : Dt = DtY)
    (symm : ∀ s t, newCross (Dt t) (Dt s) * ((Dt t).code.P ⊗ₖ (Dt s).code.P) =
      (newCross (Dt s) (Dt t))ᴴ * ((Dt t).code.P ⊗ₖ (Dt s).code.P)) :
    CellRealizedPremises Y (Y.sortsLeft hper (Y.cellSorts Hg Hz comp)) :=
  Y.sortsPremises hper (Y.cellSorts Hg Hz comp) (Y.cellSorts_selfPassMul Hg Hz comp hgrade hcomp) hrE hr_p hrPass
    Dt hDt symm

end Cell

/-- **The data of codes of the cell at the sorts still to be given, at the sub-codes of the comparison codes**
(Lemma 15.17), at a period above `2`: the self-passage laws of the
full codes, the frame readings of the squares of their crossings, the symmetry of their crossings, and the readers of
the comparison codes on their sub-codes at the places of every frame, acting through the legs of the pair. -/
def SortsSourcesD (hper : 2 < period) (sc : RNatSort → CellSortCode Y) (kc : Fin 2 → ℕ)
    (Dd : ∀ j, CellDiagData Y (sc (.comp j)).K (sc (.comp j)).Pw (kc j)) : Type 1 :=
  Σ' (_ : ∀ t, (sc t).SelfPassMul)
    (_ : ∀ s t, FrameReadings Y (secondPair Y) ((onePairRead Y).wire (Y.sortsRealized hper sc s).l)
      (Y.sortsRealized hper sc t).range ((Y.sortsRealized hper sc s).cutCab
        (WireTree.ofList (Y.sortsRealized hper sc t).l))
      ((Y.sortsRealized hper sc s).cutCab (WireTree.ofList (Y.sortsRealized hper sc t).l)))
    (_ : ∀ s t, FrameReadings Y (secondPair Y) ((onePairRead Y).wire (Y.sortsRealized hper sc s).l)
      (Y.sortsRealized hper sc t).proj ((Y.sortsRealized hper sc s).cutCab
        (WireTree.ofList (Y.sortsRealized hper sc t).l))
      ((Y.sortsRealized hper sc s).cutCab (WireTree.ofList (Y.sortsRealized hper sc t).l)))
    (_ : ∀ s t b, FrameReadings Y (secondPair Y) ((onePairRead Y).wire (Y.sortsRealized hper sc s).l)
      ((Y.sortsRealized hper sc t).pass b)
      ((Y.sortsRealized hper sc s).cutCab
        (.tensor (WireTree.ofList (Y.sortsRealized hper sc t).l) (.letter b)))
      ((Y.sortsRealized hper sc s).cutCab
        (.tensor (.letter b) (WireTree.ofList (Y.sortsRealized hper sc t).l))))
    (Dt : RNatSort → OpenedCode S) (_ : Dt = cellCodes Y (Y.sortsLeft hper sc))
    (_ : ∀ s t, newCross (Dt t) (Dt s) * ((Dt t).code.P ⊗ₖ (Dt s).code.P) =
      (newCross (Dt s) (Dt t))ᴴ * ((Dt t).code.P ⊗ₖ (Dt s).code.P)),
    ∀ L : CrossLaws (cellCodes Y (Y.sortsLeftD hper sc kc Dd)),
      RNatCell.CellReadersActP Y (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L

/-- **The readers of the comparison codes on their sub-codes of the data of codes at the sorts** at the places of every
frame, acting through the legs of the pair. -/
def SortsSourcesD.readers {hper : 2 < period} {sc : RNatSort → CellSortCode Y} {kc : Fin 2 → ℕ}
    {Dd : ∀ j, CellDiagData Y (sc (.comp j)).K (sc (.comp j)).Pw (kc j)} (X : Y.SortsSourcesD hper sc kc Dd) :
    ∀ L : CrossLaws (cellCodes Y (Y.sortsLeftD hper sc kc Dd)),
      RNatCell.CellReadersActP Y (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L :=
  X.2.2.2.2.2.2.2

/-- **The data of the codes of the cell still to be given** (Lemma 15.17), at a period above `2`: the data at the opened
words of the grade code and of the code of the centre, two bridged comparison codes with sub-codes whose ranges the
passages of the full codes keep and which are sub-codes of the comparison code of the cell (`RNatCell.JCutCodesAtD`),
and the data of the codes of the cell at the sorts (`SortsSourcesD`), with readers of the comparison codes on their
sub-codes acting through the legs of the pair. -/
def CellCodeSources (hper : 2 < period) : Type 1 :=
  Σ' (Hg : CellLetterData Y Y.gradeWordCode Y.gradeLetterPasses)
    (Hz : CellLetterData Y (zWordCode Y) (centreLetterPasses Y)) (comp : Fin 2 → CellSortCode Y)
    (_ : ∀ j, Y.SortBridged (comp j) hper) (_ : Y.CutComp comp) (kc : Fin 2 → ℕ)
    (Dd : ∀ j, CellDiagData Y (comp j).K (comp j).Pw (kc j))
    (_ : Y.DiagNatQ hper (Y.cellSorts Hg Hz comp) kc Dd)
    (_ : Y.JCutCodesAtD (Y.sortsLeftD hper (Y.cellSorts Hg Hz comp) kc Dd)),
    Y.SortsSourcesD hper (Y.cellSorts Hg Hz comp) kc Dd

set_option maxHeartbeats 500000 in
/-- **The data of the new codes at the reading of a cell from the data still to be given** (Lemma 15.17): the codes of
the cell at the sorts realized on the words of their realization lists, with the readers of the comparison codes on
their sub-codes and the sub-codes of the comparison code of the cell. -/
theorem CellCodeSources.cellPremises {hper : 2 < period} (X : Nonempty (Y.CellCodeSources hper)) :
    Nonempty (CellCodePremises Y) := by
  obtain ⟨⟨Hg, Hz, comp, hbr, hJ, kc, Dd, natQ, hJc, Z⟩⟩ := X
  obtain ⟨hself, hrE, hr_p, hrPass, Dt, hDt, symm, J⟩ := Z
  have F := Y.sortsPremises hper (Y.cellSorts Hg Hz comp) hself hrE hr_p hrPass Dt hDt symm
  exact ⟨⟨hper, Hg, Hz, comp, hbr, hJ, kc, Dd, natQ, F, J, hJc⟩⟩

end RNatCell

/-- A period `2 ^ s` with `1 < s` is above `2`. -/
alias two_lt_two_pow := SymPlGH.Evaluation.Odd.Record.two_lt_two_pow_of_one_lt

/-- **The codes of the verification component at every cell** (Lemma 15.17): at every support pair of every two-power
cyclic presentation of period `2 ^ s`, `1 < s`, with finite raw type and conjugation roots, every charged support datum
and every cell there, from the data of the codes of the cell still to be given (`CellCodeSources`), new codes with a
placement that are the codes of the verification component at the cell. -/
theorem rnatCodesAtCells_of_sources
    (src : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType), D.ConjugationRoots →
        ∀ (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite),
          Nonempty (cell.CellCodeSources (two_lt_two_pow hs))) :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)), 1 < s → ∀ finite : C.HasFiniteRawType, D.ConjugationRoots →
        ∀ (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite),
          ∃ (N : FrobNewCodes S) (Np : N.Placement), RNatCodes cell Np :=
  rnatCodesAtCells_of_cellPremises
    (fun C hs finite roots pair _ _ S cell =>
      RNatCell.CellCodeSources.cellPremises cell (src C hs finite roots pair S cell))


end SymPlGH.Evaluation.Odd.Record
