module

public import SymPlGH.Assembly.Final
public import SymPlGH.Paper.Section15PiecesClose
public import SymPlGH.Paper.Section15PiecesBundleCount
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCrossDiag
public import SymPlGH.Evaluation.Odd.Record.CellsJBaseInputs
public import SymPlGH.Paper.Section15PieceEndGrams
public import SymPlGH.Evaluation.Odd.Record.Cell.CellFrameFactsRefined
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedRefinedFrame
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostDBPos

@[expose] public section
/-!
# Lemma 15.69: the counts, at every cell

At every cell of every support pair of a two-power cyclic presentation of finite type (with conjugation roots), with
the codes of the cell at the four sorts (the grades, the centre of the grade-zero algebra and the two structures of
piece labels, on the whole bundles):

* `cellsJ_crossLaws`: the cross laws of these codes hold (from those of the codes at the sorts and the ranges of the
  sub-codes kept by the passages);
* `lemma_15_69`: **Lemma 15.69** (Step 6: the counts), all four counts at the cell: for every orthonormal basis of
  the labels of the bundle of the centre, the slices `ς_a` by which they act on the wire `V` (and on the dual leg),
  the centre acting through its own product, satisfy `Σ_a |tr ς_a|² = d ct`, `ct = |Γ₀| |S| |T| / (d |Γ|)`; the
  Gram matrix of the slices of the piece labels is `d` times a projection; both partial traces of every piece are
  `d` times central projections; and a further cut by a summand agrees with the piece on every summand it meets.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15

open PlanarCounting.Statement SymPlGH.Statement
open CategoryTheory MonoidalCategory SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Assembly.OuterJoin
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Frames.CodeFamily
open SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains

set_option quotPrecheck false
set_option hygiene false in
local notation "SCc" => (RNatCell.cellSorts cell cell.gradeLetterDataOld cell.centreLetterDataOld
  (jCutCompEvery jCutDataEvery C hs finite roots pair S cell))

set_option hygiene false in
local notation "DtD" => (cellCodes cell (RNatCell.sortsLeftD cell (two_lt_two_pow hs) SCc
  (cellsJWholeDiag C hs finite roots pair S cell).1 (cellsJWholeDiag C hs finite roots pair S cell).2.1))

set_option linter.unusedVariables false in
/-- **The cross laws of the codes of every cell** on the whole bundles: from the cross laws of the codes at the
sorts (`cellsJBaseCrossLaws`) and the ranges of the sub-codes kept by the passages (`cellsJWholeDiag`). -/
theorem cellsJ_crossLaws :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite),
          CrossLaws DtD :=
  fun C hs finite roots pair _ _ S cell =>
    cell.cellCrossLaws_diag (two_lt_two_pow hs) SCc (cellsJWholeDiag C hs finite roots pair S cell).1
      (cellsJWholeDiag C hs finite roots pair S cell).2.1
      (cellsJBaseCrossLaws jCutDataEvery C hs finite roots pair S cell)
      (cellsJWholeDiag C hs finite roots pair S cell).2.2.1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **Lemma 15.69** (Step 6: the counts), at every cell, with the cross laws of the codes of the cell
(`cellsJ_crossLaws`):

* the first count: for every orthonormal basis `(e_a)` of the labels of the bundle of the centre (a unitary change
  `U` of the coordinates of its code), the slices `ς_a = Σ_z U(z, a) A_z` by which `e_a` acts on the wire on either
  fused letter, the centre acting through its own product, satisfy `Σ_a |tr ς_a|² = d ct` with
  `ct = |Γ₀| |S| |T| / (d |Γ|)`, also with the transposed slices on the leg `V`
  (`RNatCell.pieces_b_bundle`);
* the Gram matrix of the slices of the piece labels is `d` times the projection off its kernel
  (`SymPlGH.Assembly.Final.cellsJLegs_gram`);
* both partial traces of every piece are `d` times central projections (`SymPlGH.Assembly.Final.cellsJFrameCounts`);
* a further cut by a summand agrees with the piece on every summand that it meets (`pieces_b_furtherCut`). -/
theorem lemma_15_69 :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite),
      type_of% (RNatCell.pieces_b_bundle_core cell (two_lt_two_pow hs) cell.gradeLetterDataOld cell.centreLetterDataOld
          (jCutCompEvery jCutDataEvery C hs finite roots pair S cell) (cellsJWholeDiag C hs finite roots pair S cell).1
          (cellsJWholeDiag C hs finite roots pair S cell).2.1 (cellsJ_crossLaws C hs finite roots pair S cell)) ∧
      type_of% (SymPlGH.Assembly.Final.cellsJLegs_gram C hs finite roots pair S cell
          (cellsJ_crossLaws C hs finite roots pair S cell)) ∧
      type_of% (SymPlGH.Assembly.Final.cellsJFrameCounts C hs finite roots pair S cell
          (cellsJ_crossLaws C hs finite roots pair S cell)) ∧
      type_of% (@pieces_b_furtherCut _ _ _ _ _ C hs finite roots pair _ _ S cell
          (cellsJ_crossLaws C hs finite roots pair S cell)) :=
  fun C hs finite roots pair _ _ S cell =>
    ⟨RNatCell.pieces_b_bundle_core cell (two_lt_two_pow hs) cell.gradeLetterDataOld cell.centreLetterDataOld
        (jCutCompEvery jCutDataEvery C hs finite roots pair S cell) (cellsJWholeDiag C hs finite roots pair S cell).1
        (cellsJWholeDiag C hs finite roots pair S cell).2.1 (cellsJ_crossLaws C hs finite roots pair S cell),
      SymPlGH.Assembly.Final.cellsJLegs_gram C hs finite roots pair S cell (cellsJ_crossLaws C hs finite roots pair S cell),
      SymPlGH.Assembly.Final.cellsJFrameCounts C hs finite roots pair S cell
        (cellsJ_crossLaws C hs finite roots pair S cell),
      @pieces_b_furtherCut _ _ _ _ _ C hs finite roots pair _ _ S cell
        (cellsJ_crossLaws C hs finite roots pair S cell)⟩


/-! ### The record frame of the cell at the readers of its own codes -/

section FrameAtReaders

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Evaluation.Odd.Record
open SymPlGH.Even.Record (pointReaders)
open RecordDatum

variable {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

set_option maxHeartbeats 610000 in
/-- **The record frame exists at the cell's position, at given readers of the cell's own codes** (Theorem 15.1,
Lemma 15.17): for codes of the verification component that are the new codes `N = openedNewCodes (cellCodes Lc) L`
of codes `Lc` of the cell, placed by `cellPlacement`, with readers `J` of the comparison codes, there is a record
frame (`RNatFrameFacts`) at which the readers of the fused letters are the refined readers of head cuts of the
extended readers of the action of this `J` (`RNatCell.ReadersAtOpened`), with the counts of their pieces. -/
theorem exists_rnatFrameFacts_readers (cell : RNatCell S C finite) {N : FrobNewCodes S} {Np : N.Placement}
    (hN : RNatCodes cell Np) (Lc : RNatSort → LeftOpenedCode S) (L : CrossLaws (cellCodes cell Lc))
    (J : RNatCell.CellReadersActP cell (cellCodes cell Lc) L) (hNe : N = openedNewCodes (cellCodes cell Lc) L)
    (hLc : cell.OwnCodesJ Lc) (hNp : HEq Np (cellPlacement cell (cellCodes cell Lc) L))
    (Z : ∀ (Cd : N.family.Coords) {k' : ℕ}, Cd.FrameResolution k' → Finset ℂ)
    (hZ : ∀ (Cd : N.family.Coords) {k' : ℕ} (R' : Cd.FrameResolution k'), (∀ t i, IsAlgebraic ℚ (R'.ι t i)) →
      ∀ z ∈ Z Cd R', IsAlgebraic ℚ z) :
    ∃ (Cd : N.family.Coords) (k' : ℕ) (R' : Cd.FrameResolution k')
      (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
        (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
      (E : X.ExtendedReaders) (q' : ℕ)
      (CL : RecordCodeLegs (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum
        (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).laws q')
      (PF : PhysicalFrame (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum q'),
      RNatFrameFacts cell Np R' (cell.cellFrameSlot N Cd false cell.lastSlotL)
        (cell.cellFrameSlot N Cd true cell.lastSlotR) X E CL PF ∧ cell.ReadersAtOpened hNe J R' X E ∧
      ∀ z ∈ Z Cd R', z ∈ X.L.complexEmbedding.range := by
  subst hNe
  obtain ⟨Cd₀⟩ := (openedNewCodes (cellCodes cell Lc) L).family.nonempty_coords
  let Cd : (openedNewCodes (cellCodes cell Lc) L).family.Coords :=
    { Cd₀ with rank := fun s => match s with | .inr (.comp _) => 1 | _ => 0 }
  have hrank : ∀ (t : RNatSort) (j : Fin 2), HEq t (RNatSort.comp j) → Cd.rank (Sum.inr t) ≠ 0 := by
    intro t j ht
    obtain rfl := eq_of_heq ht
    exact Nat.one_ne_zero
  obtain ⟨k', R', hι⟩ := Cd.exists_frameResolution_algebraic (openedNewCodes (cellCodes cell Lc) L).family_algebraic
  have hEv := Np.copiedPointPattern_frameAvailable cell.xfer cell.roots C cell.conj cell.keep finite R'
    (cell.cellFrameSlot (openedNewCodes (cellCodes cell Lc) L) Cd false cell.lastSlotL)
      (cell.cellFrameSlot (openedNewCodes (cellCodes cell Lc) L) Cd true cell.lastSlotR) (hN.central Cd R' _ _)
  have hactAdj : Np.JActualAdj (J R').1.toOpenedCompReaders := by
    obtain rfl := eq_of_heq hNp
    exact RNatCell.cellPlacement_jActualAdj cell _ L _
  obtain ⟨Zc, hZc, hJc⟩ := (J R').2.2
  obtain ⟨hper', Hg, Hz', comp, kc, Dd, hbr, -, hLe⟩ := id hLc
  classical
  obtain ⟨X, E₀, hR', hO', hX, hroot1, -, -, -, -, hmin, hidems, hroots, hle, -, hZm₀, hav, hmem, hE₀⟩ :=
    Np.exists_fusedFrame_le_extra cell.xfer cell.roots C cell.conj cell.keep finite cell.O cell.algebraic Cd R'
      (J R').1.toOpenedCompReaders (J R').2.1 hactAdj hι hEv
      ((openedNewCodes (cellCodes cell Lc) L).copiedPointPattern_ne_zero R' _ _)
      ((openedNewCodes (cellCodes cell Lc) L).copiedPointPattern_algebraic R' _ _ hι)
      (((((openedNewCodes (cellCodes cell Lc) L).family.entries ∪ RNatCell.centreEntries cell Cd) ∪ Z Cd R') ∪
        ResolvedChargedData.headCutEntriesAt (Dt := cellCodes cell Lc) (L := L) R' (copiedPt S)) ∪ Zc Cd R' ∪
        RNatCell.diagEntries Cd (cell.cellSorts Hg Hz' comp) kc Dd)
      (fun z hz => (Finset.mem_union.mp hz).elim (fun hz => (Finset.mem_union.mp hz).elim
        (fun hz => (Finset.mem_union.mp hz).elim (fun hz => (Finset.mem_union.mp hz).elim
          (fun hz => (Finset.mem_union.mp hz).elim
            ((openedNewCodes (cellCodes cell Lc) L).family.entries_algebraic
              (openedNewCodes (cellCodes cell Lc) L).family_algebraic z)
            (RNatCell.centreEntries_algebraic cell (openedNewCodes (cellCodes cell Lc) L).family_algebraic Cd z))
          (hZ Cd R' hι z))
        (ResolvedChargedData.headCutEntriesAt_algebraic R' (copiedPt S) hι z)) (hZc Cd R' hι z))
        (RNatCell.diagEntries_algebraic Cd (cell.cellSorts Hg Hz' comp) kc Dd hper'
          (openedNewCodes (cellCodes cell Lc) L).family_algebraic z))
  have hZm : ∀ z ∈ ((((openedNewCodes (cellCodes cell Lc) L).family.entries ∪ RNatCell.centreEntries cell Cd) ∪
      Z Cd R') ∪ ResolvedChargedData.headCutEntriesAt (Dt := cellCodes cell Lc) (L := L) R' (copiedPt S)) ∪ Zc Cd R',
      z ∈ X.L.complexEmbedding.range := fun z hz => hZm₀ z (Finset.mem_union_left _ hz)
  have hDg : ∀ z ∈ RNatCell.diagEntries Cd (cell.cellSorts Hg Hz' comp) kc Dd, z ∈ X.L.complexEmbedding.range :=
    fun z hz => hZm₀ z (Finset.mem_union_right _ hz)
  subst hE₀
  have hfield : ∀ z ∈ ResolvedChargedData.headCutEntriesAt (Dt := cellCodes cell Lc) (L := L) R' (copiedPt S),
      z ∈ X.L.complexEmbedding.range := fun z hz => hZm z (Finset.mem_union_left _ (Finset.mem_union_right _ hz))
  obtain ⟨H, HL, LR, hcnt, hHA, hHZ, hHZc⟩ := hJc Cd R' X hmem ((J R').2.1 X) hfield
    (fun z hz => hZm z (Finset.mem_union_right _ hz)) hidems
  have hδ := Np.refinedReadersActual cell.xfer cell.roots C cell.conj cell.keep R' X (J R').1.toOpenedCompReaders hmem
    ((J R').2.1 X) hactAdj hHA (eq_of_heq hNp)
  have hcoup := X.couponsFlat_of_supportRecord (H.refinedExtended HL LR) hX C
  obtain ⟨q', CL, hq, PF, hcl, htop, hfin⟩ :=
    (Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).fused_frameParts
    (Np.familyRanges_full cell.xfer cell.roots C cell.conj cell.keep) (local_emptyWire cell.xfer S.charts cell.roots C
      cell.conj cell.keep) Cd R' X (H.refinedExtended HL LR) C cell.positive
    (ResolvedChargedData.refinedReadImg R' X LR (jReadImg R') hHA.readImg)
    (X.fusedInputsSys (H.refinedExtended HL LR).srt (H.refinedExtended HL LR).rs (H.refinedExtended HL LR).readerL
      (H.refinedExtended HL LR).readerLaws).laws
    (fun h => local_adjoint C cell.conj cell.keep h) finite hav hδ hcoup
  have hRS : (X.fusedInputsSys (H.refinedExtended HL LR).srt (H.refinedExtended HL LR).rs
      (H.refinedExtended HL LR).readerL (H.refinedExtended HL LR).readerLaws).datum.RootScalarAt
      (X.fusedInputsSys (H.refinedExtended HL LR).srt (H.refinedExtended HL LR).rs
        (H.refinedExtended HL LR).readerL (H.refinedExtended HL LR).readerLaws).laws :=
    (Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).fused_rootScalarAt
    (Np.familyRanges_full cell.xfer cell.roots C cell.conj cell.keep) (local_emptyWire cell.xfer S.charts cell.roots C
      cell.conj cell.keep) Cd R' X (H.refinedExtended HL LR) C cell.positive
    (ResolvedChargedData.refinedReadImg R' X LR (jReadImg R') hHA.readImg)
    (X.fusedInputsSys (H.refinedExtended HL LR).srt (H.refinedExtended HL LR).rs (H.refinedExtended HL LR).readerL
      (H.refinedExtended HL LR).readerLaws).laws
    (fun h => local_adjoint C cell.conj cell.keep h) finite hav hδ hcoup
  exact ⟨Cd, k', R', X, H.refinedExtended HL LR, q', CL, PF, ⟨hι, hR', hO',
    (openedNewCodes (cellCodes cell Lc) L).family.overL_of_entries fun z hz =>
      hZm z (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ hz)))), hX, hroot1,
    ⟨ResolvedChargedData.refinedReadImg R' X LR (jReadImg R') hHA.readImg, hδ⟩,
    ⟨Lc, L, J, rfl, hLc, hNp, (cell.readersAtOpened_rfl J R' X _).mpr ⟨hmem, H, HL, LR, hHA, hcnt, hHZ, hHZc, rfl⟩,
      hper', Hg, Hz', comp, kc, Dd, hbr, hLe, hDg⟩,
    hav, hle, hq, hcl, htop, hfin, hRS, X.fusedInputsSys_standardBends _ _ _ _, hmin, hidems, hroots,
    fun z hz => hZm z (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ hz)))), hrank⟩,
    (cell.readersAtOpened_rfl J R' X _).mpr ⟨hmem, H, HL, LR, hHA, hcnt, hHZ, hHZc, rfl⟩,
    fun z hz => hZm z (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hz)))⟩

end FrameAtReaders

/-! ### The readers of the codes of every cell -/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
open SymPlGH.Assembly.OuterJoin SymPlGH.Evaluation.Odd.Record SymPlGH.Assembly.Final in
/-- **The readers of the comparison codes of every cell at the cross laws of its codes** (Lemma 15.17(a)): the readers
of the data of the cells at the facts of the assembly (`cellsJBinderOf`: the sub-code data `cellsJWholeDiag` of the
two comparison codes on the cut range and readers with the counts of their head pieces, `cellsJFrameCounts`), at the
codes `DtD` of the cell and their cross laws `cellsJ_crossLaws`. -/
def cellsJReaders {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
    (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType) (roots : D.ConjugationRoots)
    (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
    [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite) :
    RNatCell.CellReadersActP cell DtD (cellsJ_crossLaws C hs finite roots pair S cell) :=
  (cellsJBinderOf jCutDataEvery cellsJWholeDiag (cellsJBaseCrossLaws jCutDataEvery)
    (cells_j_legs_words_base jCutDataEvery)
    (cells_j_legs_words_diag jCutDataEvery cellsJWholeDiag)
    (cellsJLegsLam jCutDataEvery cellsJWholeDiag (cells_j_legs_words_diag jCutDataEvery cellsJWholeDiag))
    cellsJLegs_placeAction
    (fun C hs finite roots pair _ _ S cell L =>
      cell.jScaledPieceCountsAt_of_frames L (cells_j_legs_words_diag jCutDataEvery cellsJWholeDiag C hs finite roots
        pair S cell) _ (cellsJFrameCounts C hs finite roots pair S cell L))
    (fun C hs finite roots pair _ _ S cell L =>
      cellsJReadersSelector C hs finite roots pair S cell L)
    C hs finite roots pair S cell).2.2.2 (cellsJ_crossLaws C hs finite roots pair S cell)

open SymPlGH.Evaluation.Odd.Record in
/-- **The codes of every cell are codes of the cell with the comparison codes on the cut range** (Lemma 15.17). -/
theorem cellsJ_ownCodesJ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
    (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType) (roots : D.ConjugationRoots)
    (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
    [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite) :
    cell.OwnCodesJ (RNatCell.sortsLeftD cell (two_lt_two_pow hs) SCc
      (cellsJWholeDiag C hs finite roots pair S cell).1 (cellsJWholeDiag C hs finite roots pair S cell).2.1) :=
  ⟨two_lt_two_pow hs, cell.gradeLetterDataOld, cell.centreLetterDataOld,
    jCutCompEvery jCutDataEvery C hs finite roots pair S cell, (cellsJWholeDiag C hs finite roots pair S cell).1,
    (cellsJWholeDiag C hs finite roots pair S cell).2.1,
    fun j => (jCutCompEveryBridge jCutDataEvery C hs finite roots pair S cell j).sortBridged (two_lt_two_pow hs),
    (jCutDataEvery C hs finite roots pair S cell).cutComp, rfl⟩

open SymPlGH.Evaluation.Odd.Record in
/-- **The codes of every cell are the codes of the verification component at the cell** (Lemma 15.17(a)), at the
codes `DtD`, their cross laws `cellsJ_crossLaws` and the readers `cellsJReaders`. -/
theorem cellsJ_rnatCodes {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
    (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType) (roots : D.ConjugationRoots)
    (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
    [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite) :
    RNatCodes cell (cellPlacement cell DtD (cellsJ_crossLaws C hs finite roots pair S cell)) :=
  rnatCodes_of_opened cell _ (cellsJ_crossLaws C hs finite roots pair S cell) (cellsJReaders C hs finite roots pair S cell)
    (cellsJ_ownCodesJ C hs finite roots pair S cell)
    (cellsJCutCodesAtD_cut jCutDataEvery C hs finite roots pair S cell (cellsJWholeDiag C hs finite roots pair S cell).1
      (cellsJWholeDiag C hs finite roots pair S cell).2.1)
/-! ### The end projections of the pieces at the record frame of the cell -/

section Ends

open Matrix SymPlGH.Evaluation.Summation SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen
  SymPlGH.Record PhysicalFrame RecordDatum RecordDatum.WholeLifts RNatCell
open SymPlGH.Even.Record (pointReaders)

set_option hygiene false in
local notation "Ib" => X.fusedInputsSys (E).srt (E).rs (E).readerL (E).readerLaws

set_option hygiene false in
local notation "Wb" => RecordDatum.WireLetters.toBend (X.fused_dual_dualSys (E).srt (E).rs (E).readerL)
  (X.fusedWireSys (E).srt (E).rs (E).readerL false)

set_option hygiene false in
local notation "hWb" => RecordDatum.WireLetters.Laws.toBend (X.fused_dual_dualSys (E).srt (E).rs (E).readerL)
  (X.fusedWire_lawsSys (E).srt (E).rs (E).readerL false)

set_option hygiene false in
local notation "Rb" => (Ib).datum.adjoinWire (Wb)

set_option hygiene false in
local notation "lawsb" => RecordDatum.adjoinWire_laws (Ib).laws (hWb)

set_option hygiene false in
local notation "rdW" => RecordDatum.wireSmReader (Wb) (Ib).laws

set_option hygiene false in
local notation "AvB" => FrobNewCodes.Placement.bendAvail R' Np cell.xfer cell.roots C cell.conj cell.keep X E

variable {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

set_option maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
/-- **The partial traces of a piece are `d` times its two end projections**, at a record frame at which the readers
of the fused letters are the refined readers of the head cuts of the action of given readers `J` of the cell's own
codes (`RNatCell.ReadersAtOpened`): every piece `Θ_p` has its two end projections `sp'`, `sp` among the realisable
central projections (`PieceSupports`), and its two partial traces are `d sp'` and `d sp`. -/
theorem pieceEnds_of_readersAtOpened (cell : RNatCell S C finite) {N : FrobNewCodes S} {Np : N.Placement}
    {Lc : RNatSort → LeftOpenedCode S} {L : CrossLaws (cellCodes cell Lc)}
    {J : RNatCell.CellReadersActP cell (cellCodes cell Lc) L} (hNe : N = openedNewCodes (cellCodes cell Lc) L)
    (hNp : HEq Np (cellPlacement cell (cellCodes cell Lc) L)) {Cd : N.family.Coords} {k' : ℕ}
    {R' : Cd.FrameResolution k'}
    {X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
      (pointReaders R'.toSlotFrame (N.points R') (N.readers R'))}
    {E : X.ExtendedReaders} {q' : ℕ}
    {CL : RecordCodeLegs (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum
      (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).laws q'}
    {PF : PhysicalFrame (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum q'}
    (F : RNatFrameFacts cell Np R' (cell.cellFrameSlot N Cd false cell.lastSlotL)
      (cell.cellFrameSlot N Cd true cell.lastSlotR) X E CL PF)
    (hRA : cell.ReadersAtOpened hNe J R' X E) :
    ∀ p : Fin (Ib).datum.slotMatePieces, ∃ sp' sp, PieceSupports (lawsb) (AvB) (rdW p) sp' sp ∧
      (Rb).gramValue (atUnit ((Rb).regAlgebra (lawsb)) (pieceCup (lawsb) (rdW) p)) =
        (cell.hostDB : (Ib).L.K) • sp' ∧
      (Rb).gramValue (atUnit ((Rb).regAlgebra (lawsb)) (oadj (lawsb) (pieceCap (lawsb) (rdW) p))) =
        (cell.hostDB : (Ib).L.K) • sp := by
  subst hNe
  obtain rfl := eq_of_heq hNp
  obtain ⟨rd, hδ⟩ := F.readers
  obtain ⟨hmem, H, HL, LR, -, hcnt, -, -, hE⟩ := (cell.readersAtOpened_rfl J R' X E).mp hRA
  subst hE
  exact fun p => exists_slotPieceEnds rd hδ F.available F.support (hostDB_pos cell)
    (H.refinedSlotCounts_of_pieces HL hcnt) p

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
set_option linter.unusedVariables false in
/-- **Lemma 15.69, the partial traces of a piece are `d` times its two end projections, which are realisable central
projections**, at the codes `DtD` of every cell, their cross laws `cellsJ_crossLaws` and the readers `cellsJReaders`
of Lemma 15.17(a), the same codes, laws and readers as in `lemma_15_69`: at every cell there is a record frame of the
new codes `openedNewCodes DtD L` with the placement `cellPlacement cell DtD L` (`RNatFrameFacts`: rooted at a minimal
nonzero available projection, with the support record and the readers actual) at which the readers of the fused
letters are the refined readers of the head cuts of the action of `cellsJReaders`, the pieces
(`RNatCell.ReadersAtOpened`); and every piece `Θ_p` has its two end projections `sp'` (left) and `sp` (right) among the realisable (available) central
projections (`PieceSupports`: they fix `Θ_p` at the two ends and no nonzero central idempotent below them annihilates
it), and the two partial traces of `Θ_p`, the closures by the cups of its two legs, are `d sp'` and `d sp`, `d` the
block dimension of the cell. -/
theorem lemma_15_69_pieceEnds :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite),
      ∃ (N : FrobNewCodes S) (Np : N.Placement)
        (hNe : N = openedNewCodes DtD (cellsJ_crossLaws C hs finite roots pair S cell))
        (_ : HEq Np (cellPlacement cell DtD (cellsJ_crossLaws C hs finite roots pair S cell)))
        (Cd : N.family.Coords) (k' : ℕ) (R' : Cd.FrameResolution k')
        (X : ResolvedChargedData D (2 ^ s) R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
          (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
        (E : X.ExtendedReaders) (q' : ℕ)
        (CL : RecordCodeLegs (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum
          (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).laws q')
        (PF : PhysicalFrame (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum q'),
        RNatFrameFacts cell Np R' (cell.cellFrameSlot N Cd false cell.lastSlotL)
          (cell.cellFrameSlot N Cd true cell.lastSlotR) X E CL PF ∧
        cell.ReadersAtOpened hNe (cellsJReaders C hs finite roots pair S cell) R' X E ∧
        ∀ p : Fin (Ib).datum.slotMatePieces, ∃ sp' sp, PieceSupports (lawsb) (AvB) (rdW p) sp' sp ∧
          (Rb).gramValue (atUnit ((Rb).regAlgebra (lawsb)) (pieceCup (lawsb) (rdW) p)) =
            (cell.hostDB : (Ib).L.K) • sp' ∧
          (Rb).gramValue (atUnit ((Rb).regAlgebra (lawsb)) (oadj (lawsb) (pieceCap (lawsb) (rdW) p))) =
            (cell.hostDB : (Ib).L.K) • sp := by
  intro q P Rp D s C hs finite roots pair _ _ S cell
  obtain ⟨Cd, k', R', X, E, q', CL, PF, F, hRA, -⟩ :=
    exists_rnatFrameFacts_readers cell (cellsJ_rnatCodes C hs finite roots pair S cell) _
      (cellsJ_crossLaws C hs finite roots pair S cell) (cellsJReaders C hs finite roots pair S cell) rfl
      (cellsJ_ownCodesJ C hs finite roots pair S cell) HEq.rfl (fun _ _ _ => ∅)
      (fun _ _ _ _ _ h => absurd h (Finset.notMem_empty _))
  exact ⟨_, _, rfl, HEq.rfl, Cd, k', R', X, E, q', CL, PF, F, hRA,
    pieceEnds_of_readersAtOpened cell rfl HEq.rfl F hRA⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **Lemma 15.69** (Step 6: the counts), the whole printed lemma at every cell: the four counts of `lemma_15_69`,
and at the record frame of the cell the partial traces of every piece are `d` times its two end projections, which
are realisable central projections (`lemma_15_69_pieceEnds`). -/
theorem lemma_15_69_whole :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite),
      type_of% (lemma_15_69 C hs finite roots pair S cell) ∧
        type_of% (lemma_15_69_pieceEnds C hs finite roots pair S cell) :=
  fun C hs finite roots pair _ _ S cell =>
    ⟨lemma_15_69 C hs finite roots pair S cell, lemma_15_69_pieceEnds C hs finite roots pair S cell⟩

end Ends

end SymPlGH.Paper.Section15
