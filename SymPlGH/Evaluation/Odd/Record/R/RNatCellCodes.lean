module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedPlacement
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedSource
public import SymPlGH.Evaluation.Odd.Record.R.RNatCellTwoSlotK
public import SymPlGH.Evaluation.Odd.Record.R.RNatCell
public import SymPlGH.Evaluation.Odd.Record.R.RNatCellLetterCodes
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentrePasses
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortsLeft
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortsLeftDiag
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCode
public import SymPlGH.Evaluation.Odd.Record.ReaderCarried
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortPassRead
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The new codes of a cell and their cross laws

See Section 15.

The new codes at a cell, one for each sort of `RNatSort`, are given at their left letters (`LeftOpenedCode`) and read
along the source (`cellCodes`). Realized on words of letters `W`, `Wᵛ` at the pair of slots of the cell, with crossings
at independent slot pairs commuting with their ranges, projections and passages through the letters, symmetric
crossings and crossings fixing the coproducts, they have a reading over two slot pairs (`cellTwoSlotReads`) and hence
the cross laws (`cellCrossLaws`). They are placed by ranges at their opened words (`cellPlacement`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
  SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Codes SymPlGH.Decision.Spaces Word
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

open scoped Notation.Lp

/-- The colours are positive: the right support is a nonempty set of colours. -/
theorem rnatColours_pos (pair : OddSupportPair (FramedCyclicPresentation.localPalette D period))
    [Nonempty pair.rightSupport] : 0 < q := by
  obtain ⟨x⟩ := (inferInstance : Nonempty pair.rightSupport)
  exact Fin.pos x.1

/-- **The readers of the comparison codes at the comparison sorts** (Lemma 15.17): readers of the carriers of the
two fused pairs by the comparison codes, algebraic and actual, for codes realized in opened words with the cross
laws. -/
structure CompReaders (Dt : RNatSort → OpenedCode S) (L : CrossLaws Dt) where
  /-- The readers. -/
  reader : ∀ j, (openedNewCodes Dt L).family.Reader
    (frobPairCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j) (Sum.inr (RNatSort.comp j))
  algebraic : ∀ j x u v, IsAlgebraic ℚ ((reader j).proj x u v)
  actual : ∀ j, (fun (cy : (Dt (RNatSort.comp j)).code.H × WordIdx (fun _ : Fin (Charged.dLetters period) => q)
      (chargedPair period j)) y => (reader j).proj cy.1 cy.2 y) ∈ (Lp).currentCodeMapBank
    (shores (chargeWord (Lp) period (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period)
      (chargedPair period j)))
    (Fin.append (shores (openedKeptWord D period (Dt (RNatSort.comp j)).word)) (shores (chargeWord (Lp) period
      (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period) (chargedPair period j))))
    (currents (chargeWord (Lp) period (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period)
      (chargedPair period j)))
    (Fin.append (currents (openedKeptWord D period (Dt (RNatSort.comp j)).word)) (currents (chargeWord (Lp) period
      (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period) (chargedPair period j))))
    (pairPinChart D period j)
    (orderedProductChart (openedKeptChart S (Dt (RNatSort.comp j)).word * (Dt (RNatSort.comp j)).emb)
      (pairPinChart D period j))

/-- **Readers of the comparison codes of one rank, with positions** (Lemma 15.17): readers of the
comparison codes whose projections `ρ_x` of the points, and the fibres `E'_x = ∑_x' B_(x x') ρ_x'` carried through the
passage of the reader through the pair carrier, all have trace `d`; with the positions of the points, a point of the
code of the centre at each end (`posL`, `posR`), and the copies of the points of the code of the centre on one letter
(`copyL`, `copyR`), the copy at the position of a point cutting its projection on the first and on the second letter of
the pair to itself and the other copies to zero (`hdiagL`, `hdiagR`). -/
structure RankedReaders (Dt : RNatSort → OpenedCode S) (L : CrossLaws Dt) (d : ℕ) extends CompReaders Dt L where
  /-- The projections of the points have trace `d`. -/
  rankL : ∀ j x, ((reader j).proj x).trace = d
  /-- The carried fibres have trace `d`. -/
  rankR : ∀ j x, (ComplexRecordData.carriedFibre ((frobPairCarrier period (openedNewCodes Dt L).V'
    (openedNewCodes Dt L).W' j).pass (Sum.inr (RNatSort.comp j))) (reader j).proj x).trace = d
  /-- The position of a point at the first letter of the pair. -/
  posL : ∀ j, (Dt (RNatSort.comp j)).code.H → (Dt RNatSort.centre).code.H
  /-- The position of a point at the second letter of the pair. -/
  posR : ∀ j, (Dt (RNatSort.comp j)).code.H → (Dt RNatSort.centre).code.H
  /-- The copies of the points of the code of the centre on the first letter. -/
  copyL : (Dt RNatSort.centre).code.H → Matrix (Fin q) (Fin q) ℂ
  /-- The copies of the points of the code of the centre on the second letter. -/
  copyR : (Dt RNatSort.centre).code.H → Matrix (Fin q) (Fin q) ℂ
  hdiagL : ∀ j x k, (copyL k ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ)) * (reader j).proj x =
    if k = posL j x then (reader j).proj x else 0
  hdiagR : ∀ j x k, ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (copyR k ⊗ₖ (1 : Matrix Unit Unit ℂ))) * (reader j).proj x =
    if k = posR j x then (reader j).proj x else 0

section CentreCode

/-- **The data of the code of the centre of the cell at its opened word** (Lemma 15.17). -/
def RNatCell.CentreLetterData (cell : RNatCell S C finite) : Prop :=
  RNatCell.CellLetterData cell (RNatCell.zWordCode cell) (RNatCell.centreLetterPasses cell)

/-- **The code of the centre of the cell given at its left letters**, at a period above `2` (Lemma 15.17). -/
def RNatCell.centreLeftCode (cell : RNatCell S C finite) (hper : 2 < period) (Hd : RNatCell.CentreLetterData cell) :
    LeftOpenedCode S :=
  RNatCell.cellLeftOpenedCode cell (RNatCell.zWordCode cell) (RNatCell.centreLetterPasses cell) hper Hd

set_option hygiene false in
local notation "AlphC" => cellLastAlphabet cell.M cell.xfer cell.O (corner_one cell.O.res) (one_mem_refAlg' cell.O.res)
  (cpass_whole cell.O.res cell.M.DL) (cpass_whole cell.O.res cell.M.AR) (cpass_whole cell.O.res cell.M.L1)
  (cpass_whole cell.O.res cell.M.Lv) (cpass_whole cell.O.res cell.M.AL) (cpass_whole cell.O.res cell.M.R1)
  (cpass_whole cell.O.res cell.M.Rv) (cpass_whole cell.O.res cell.M.DR) cell.positive cell.conj cell.keep cell.roots
  cell.d cell.lastSlotL cell.lastSlotL_spec cell.lastSlotR cell.lastSlotR_spec cell.hw

set_option hygiene false in
local notation "RC" => RNatCell.onePairRead cell

open SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.OrderedCoordinateMatrix in
/-- **A code of the cell is bridged** (Lemma 15.17): the cut crossing of its realization forms a square with every
map of passive words whose realization the word passages of the lifts of the cell carry. -/
abbrev RNatCell.SortBridged (cell : RNatCell S C finite) (c : RNatCell.CellSortCode cell) (hper : 2 < period) :
    Prop :=
  ∀ (T T' : PassiveWord S) (ψ : (RC).evalTree T.tree ⟶ (RC).evalTree T'.tree),
    (∀ y : Bool ⊕ Bool, WordNatural (cell.codeLifts y).wordPassage ((AlphC).realize ψ.hom.hom)) →
      ((RC).wire (cell.sortRealized c hper).l ◁ ψ) ≫ (cell.sortRealized c hper).cutCab T'.tree =
        (cell.sortRealized c hper).cutCab T.tree ≫ (ψ ▷ (RC).wire (cell.sortRealized c hper).l)

/-- **Codes at the sorts that are the codes of the cell** (Lemma 15.17): at a period
above `2`, the grade code, the code of the centre and two bridged comparison codes of the cell, given at their left
letters, the comparison codes on their pin-summed sub-codes (`sortsLeftD`). -/
abbrev RNatCell.OwnCodes (cell : RNatCell S C finite) (Lc : RNatSort → LeftOpenedCode S) : Prop :=
  ∃ (hper : 2 < period) (Hg : RNatCell.CellLetterData cell cell.gradeWordCode cell.gradeLetterPasses)
    (Hz : RNatCell.CentreLetterData cell) (comp : Fin 2 → RNatCell.CellSortCode cell) (kc : Fin 2 → ℕ)
    (Dd : ∀ j, RNatCell.CellDiagData cell (comp j).K (comp j).Pw (kc j)),
    (∀ j, cell.SortBridged (comp j) hper) ∧ Lc = cell.sortsLeftD hper (cell.cellSorts Hg Hz comp) kc Dd

/-- **The code at the centre of the codes of the cell is the code of the centre of the cell.** -/
theorem RNatCell.OwnCodes.centre {cell : RNatCell S C finite} {Lc : RNatSort → LeftOpenedCode S}
    (h : cell.OwnCodes Lc) :
    ∃ (hper : 2 < period) (Hd : RNatCell.CentreLetterData cell),
      Lc RNatSort.centre = RNatCell.centreLeftCode cell hper Hd := by
  obtain ⟨hper, Hg, Hz, comp, kc, Dd, -, rfl⟩ := h
  exact ⟨hper, Hz, rfl⟩

end CentreCode

section Placement

variable (cell : RNatCell S C finite) (Dt : RNatSort → OpenedCode S) (L : CrossLaws Dt)

/-- **The placement of the new codes of a cell** (for Lemma 15.17): by ranges at their opened
words. -/
def cellPlacement : (openedNewCodes Dt L).Placement :=
  openedPlacement Dt L cell.xfer C (rnatColours_pos pair) cell.conj cell.keep

end Placement

section Cell

variable (cell : RNatCell S C finite) (Lc : RNatSort → LeftOpenedCode S)

/-- **The new codes of a cell read along the source** (for Lemma 15.17): each code given at its left
letters, with its right
data read along the unitaries of the kept grades. -/
abbrev cellCodes : RNatSort → OpenedCode S := fun t => (Lc t).toOpenedCode cell.M cell.conj cell.keep cell.xfer

variable {R : OnePairRead S} (Kp : KPairRead R) (X : ∀ t, RealizedCode R (cellCodes cell Lc t))

/-- **The reading over two slot pairs of the new codes of a cell** (for Lemma 15.17): the opened passages read
over two independent slot pairs intertwine the ranges, the projections and the half-passages at the left letters, from
the squares of the crossings cut by the range of the first code at independent slot pairs; the right letters are read
along the source. -/
def cellTwoSlotReads
    (sqE : ∀ s t, Kp.beside (R.wire (X s).l) (X t).range ≫ Kp.place ((X s).cutCab (WireTree.ofList (X t).l)) =
      Kp.place ((X s).cutCab (WireTree.ofList (X t).l)) ≫ Kp.beside' (R.wire (X s).l) (X t).range)
    (sqP : ∀ s t, Kp.beside (R.wire (X s).l) (X t).proj ≫ Kp.place ((X s).cutCab (WireTree.ofList (X t).l)) =
      Kp.place ((X s).cutCab (WireTree.ofList (X t).l)) ≫ Kp.beside' (R.wire (X s).l) (X t).proj)
    (sqPass : ∀ s t b, Kp.beside (R.wire (X s).l) ((X t).pass b) ≫
        Kp.place ((X s).cutCab (.tensor (.letter b) (WireTree.ofList (X t).l))) =
      Kp.place ((X s).cutCab (.tensor (WireTree.ofList (X t).l) (.letter b))) ≫
        Kp.beside' (R.wire (X s).l) ((X t).pass b))
    (symm : ∀ s t, newCross (cellCodes cell Lc t) (cellCodes cell Lc s) *
        ((cellCodes cell Lc t).code.P ⊗ₖ (cellCodes cell Lc s).code.P) =
      (newCross (cellCodes cell Lc s) (cellCodes cell Lc t))ᴴ *
        ((cellCodes cell Lc t).code.P ⊗ₖ (cellCodes cell Lc s).code.P))
    (comm : ∀ s, newCross (cellCodes cell Lc s) (cellCodes cell Lc s) * ((cellCodes cell Lc s).code.m)ᴴ =
      ((cellCodes cell Lc s).code.m)ᴴ) :
    TwoSlotReads (cellCodes cell Lc) where
  model := Kp.model
  natE s t := range_intertwines_cut Kp (X s) (X t) (sqE s t)
  natProgram s t := proj_intertwines_cut Kp (X s) (X t) (sqP s t)
  natPassL s t a ha hl := passL_intertwines_cut Kp (X s) (X t) (sqPass s t) a ha hl
  src := srcMat D
  src_unitary := srcMat_unitary cell.M
  passV_eq t m := (Lc t).toOpenedCode_passV cell.M cell.conj cell.keep cell.xfer m
  passA_right t a ha h := (Lc t).toOpenedCode_passA_transport cell.M cell.conj cell.keep cell.xfer a ha h
  symm := symm
  comm := comm

/-- **The cross laws of the new codes of a cell** (for Lemma 15.17), from their reading over two slot
pairs: the crossings keep the ranges and the projections and are natural for the half-passages, are symmetric and fix
the coproducts, the products being realized as maps of the words and fixed by the self-crossings on the ranges, the
reading at the pair being linear over the pins and the self-crossings keeping the ranges. -/
theorem cellCrossLaws
    (sqE : ∀ s t, Kp.beside (R.wire (X s).l) (X t).range ≫ Kp.place ((X s).cutCab (WireTree.ofList (X t).l)) =
      Kp.place ((X s).cutCab (WireTree.ofList (X t).l)) ≫ Kp.beside' (R.wire (X s).l) (X t).range)
    (sqP : ∀ s t, Kp.beside (R.wire (X s).l) (X t).proj ≫ Kp.place ((X s).cutCab (WireTree.ofList (X t).l)) =
      Kp.place ((X s).cutCab (WireTree.ofList (X t).l)) ≫ Kp.beside' (R.wire (X s).l) (X t).proj)
    (sqPass : ∀ s t b, Kp.beside (R.wire (X s).l) ((X t).pass b) ≫
        Kp.place ((X s).cutCab (.tensor (.letter b) (WireTree.ofList (X t).l))) =
      Kp.place ((X s).cutCab (.tensor (WireTree.ofList (X t).l) (.letter b))) ≫
        Kp.beside' (R.wire (X s).l) ((X t).pass b))
    (symm : ∀ s t, newCross (cellCodes cell Lc t) (cellCodes cell Lc s) *
        ((cellCodes cell Lc t).code.P ⊗ₖ (cellCodes cell Lc s).code.P) =
      (newCross (cellCodes cell Lc s) (cellCodes cell Lc t))ᴴ *
        ((cellCodes cell Lc t).code.P ⊗ₖ (cellCodes cell Lc s).code.P))
    (Mt : ∀ t, RealizedMul (X t))
    (hlin : ∀ {U V : R.𝒜} (g : U ⟶ V), R.act g → ∀ (a a' : oneSlotPt S) (u : R.idx U) (v : R.idx V), a' ≠ a →
      R.read g (a', v) (a, u) = 0)
    (hcomm : ∀ {O : OpenedCode S} {Y : RealizedCode R O},
      (∀ {U V : R.𝒜} (g : U ⟶ V), R.act g → ∀ (a a' : oneSlotPt S) (u : R.idx U) (v : R.idx V), a' ≠ a →
        R.read g (a', v) (a, u) = 0) →
      (∀ b b', passageBlock (O.cable O.word) b b' * (O.emb * O.embᴴ) =
        (O.emb * O.embᴴ) * passageBlock (O.cable O.word) b b') →
      RealizedMul Y → newCross O O * (O.code.m)ᴴ = (O.code.m)ᴴ) :
    CrossLaws (cellCodes cell Lc) :=
  crossLaws_of_twoSlot (cellCodes cell Lc)
    (cellTwoSlotReads cell Lc Kp X sqE sqP sqPass symm fun s =>
      hcomm hlin (OpenedCode.cable_carrier_cut _ _ (range_intertwines_cut Kp (X s) (X s) (sqE s s)).eq) (Mt s))

end Cell

end SymPlGH.Evaluation.Odd.Record
