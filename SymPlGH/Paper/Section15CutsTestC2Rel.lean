module

public import SymPlGH.Paper.Section15CutsTestC2Laws
public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyBundle
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortsLiftPassDiag
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortsBundleRight
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortsBundleLeft
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBlockNaturalsDiag
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLiftRule
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Util.WithoutInfoTrees

/-!
# Section 15.12, clause (T0) at the cell: (C2) at the single-strand cable of the test of a side

Lemmas 15.16 and 15.17, clause (T0) of Theorem 15.20.

At the codes of the cell with the comparison codes on their sub-codes (`sortsLeftD`), the relations of the pairs at the
codes do not depend on the strand, and the inputs of (C2) that do are those of the record word of a word over the
alphabet of the cell, for every word:

* `sortsLeftD_strandRelPassY`: **the relative units pass the record word of a word as the pairs of points pass its base
  word**;
* `sortsLeftD_strandCodes_natural`: **the codes are natural for their passages through the record word of a word** and
  the successive half-passages of their words through the letters of its realization (`sortsOwnPassD`);
* `cellNatural_testCut_diag`: **the realization of the cut of the test of a side is natural for the passages of the
  extra words**, by the projection rule at the bridged realized codes;
* `testCutStrandC2SL_of_listCut`: **(C2) at the single-strand cable of the test of a side** from the cut of every list
  of codes at every list of position pairs: the laws of the test as a cut strand at the position pair of the cell
  (`testCutStrand_copyAdjLaws`) and the inputs above in `strandC2SL_of_bundle_rel`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

namespace RNatCell

open SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (hper : 2 < period) (sc : RNatSort → CellSortCode Y) (kc : Fin 2 → ℕ)
  (Dd : ∀ j, CellDiagData Y (sc (.comp j)).K (sc (.comp j)).Pw (kc j))
  (L : CrossLaws (cellCodes Y (Y.sortsLeftD hper sc kc Dd)))
  {Cd : (openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).family.Coords} {k' : ℕ}
  (R' : Cd.FrameResolution k')
  (X : ResolvedChargedData D period R'.toSlotFrame
    (R'.carrierLetters (openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).charged)
    (openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).letterSort
    (pointReaders R'.toSlotFrame ((openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).points R')
      ((openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).readers R')))
  (E : X.ExtendedReaders)

open scoped Notation.YB Notation.PcY Notation.LObjY Notation.AlphY Notation.CBaseY Notation.NYD Notation.EActY
  Notation.CTY

/-- **The relative units of the codes with the sub-codes pass the record word of a word over the alphabet of the cell
as the pairs of points pass its base word** (`RelPassY` at the record word of the word). -/
theorem sortsLeftD_strandRelPassY (A : Detectors.Alpha.AWords (LObjY)) (t : (NYD).τ) :
    MatrixPassNatural (slotPairPass (Fine.wordCar (PcY) ((CBaseY) A)))
      ((strandRecordCar Y (NYD) R' X E A).pass (Sum.inr t)) (Y.sortsRelD hper sc kc Dd t) :=
  Y.sortsLeftD_relPassY hper sc kc Dd L R' X E ((AlphY).rword A) t

/-- **The codes of the cell with the comparison codes on their sub-codes are natural for their passages through the
record word of a word over the alphabet of the cell** (Lemmas 15.17 and 13.19), with the successive half-passages of
their words through the letters of its realization. -/
theorem sortsLeftD_strandCodes_natural (A : Detectors.Alpha.AWords (LObjY)) (t : (NYD).τ) :
    MatrixPassNatural ((strandRecordCar Y (NYD) R' X E A).pass (Sum.inr t))
      (Y.sortsOwnPassD hper sc kc Dd L A t) (cellCodes Y (Y.sortsLeftD hper sc kc Dd) t).emb :=
  ownWire_natural_of_passW Y (NYD) R' X E (I := fun t => openedIdx S (cellCodes Y (Y.sortsLeftD hper sc kc Dd) t).word)
    (fun t => (cellCodes Y (Y.sortsLeftD hper sc kc Dd) t).emb) (Y.sortsLetterTqD hper sc kc Dd)
    (fun b t => Y.sortsLeftD_passW_emb hper sc kc Dd L b t) ((AlphY).rword A) t

variable (hbr : ∀ t, RealizedBridge Y (Y.sortRealized (sc t) hper))

include hbr in
/-- **The realization of the cut of the test of a side is natural for the passages of the extra words**, at the codes
with the comparison codes on their sub-codes (Lemma 15.17), by the projection rule at the bridged realized codes. -/
theorem cellNatural_testCut_diag (b : Bool) : CellNatural Y (NYD) R' X E (Y.testCutStrand b).cut :=
  Y.cellNatural_diag_of_squares hper sc kc Dd L R' X E (Y.twoLetterPartHom_actual b) fun t =>
    kPair_cutCab_square_idem Y (Y.sortRealized (sc t) hper) (listPassive S ((AlphY).rword (Y.twoLetterWord b)))
      (Y.realizeWire_act (Y.twoLetterPartHom_actual b)) (realizeWire_idem Y (Y.twoLetterPartHom_idem b))
      (realize_wholeBank_of_act Y (Y.realizeWire_act (Y.twoLetterPartHom_actual b))) _
      (listCable_hom_wire _ _) (treeCable_word _ _ (fun _ => rfl) _ rfl) (hbr t _ _)

without_info_trees
include hbr in
set_option maxHeartbeats 1600000 in
/-- **(C2) at the single-strand cable of the test of a side** (clause (T0) of Theorem 15.20; Lemmas 15.16 and 15.17),
at the codes of the cell with the comparison codes on their sub-codes, for coordinates ranking the comparison codes
positively, from the cut of every list of codes at every list of position pairs: the laws of the test as a cut strand
at the position pair of the cell, the relations of the pairs at the codes (`RelLeft` at the codes of rank `0`), the
relative units and the codes passing the record word of the square of the probe, and the naturality of the realized
cut. -/
theorem testCutStrandC2SL_of_listCuts (hrank : ∀ j, Cd.rank (Sum.inr (.comp j)) ≠ 0) (b : Bool)
    (HL : StrandListCuts Y (NYD) (fun t => (sc t).U) (I := fun t => openedIdx S (cellCodes Y (Y.sortsLeftD hper sc kc Dd) t).word)
      (Y.sortsCoordsD hper sc kc Dd) (fun t => (cellCodes Y (Y.sortsLeftD hper sc kc Dd) t).emb) (Y.testCutStrand b).obj (Y.testCutStrand b).cut
      (Y.testCutStrand b).copyObj (Y.testCutStrand b).copyCoords (Y.copyTestAdj b) (fun t => Y.sortsOwnPassD hper sc kc Dd L (Y.testCutStrand b).obj t)) :
    CutStrandC2SL Y (NYD) R' X E (fun t => (sc t).U) (I := fun t => openedIdx S (cellCodes Y (Y.sortsLeftD hper sc kc Dd) t).word)
      (Y.sortsCoordsD hper sc kc Dd) (fun t => (cellCodes Y (Y.sortsLeftD hper sc kc Dd) t).emb) (Y.testCutStrand b) := by
  have hY : ∀ t, MatrixPassNatural (slotPairPass (Fine.wordCar (PcY) ((CBaseY) (Y.testCutStrand b).obj)))
      ((strandRecordCar Y (NYD) R' X E (Y.testCutStrand b).obj).pass (Sum.inr t)) (Y.sortsRelD hper sc kc Dd t) := by
    kernel_exact fun t => Y.sortsLeftD_strandRelPassY hper sc kc Dd L R' X E (Y.twoLetterWord b) t
  have hT : ∀ t, MatrixPassNatural ((strandRecordCar Y (NYD) R' X E (Y.testCutStrand b).obj).pass (Sum.inr t))
      (Y.sortsOwnPassD hper sc kc Dd L (Y.testCutStrand b).obj t) (cellCodes Y (Y.sortsLeftD hper sc kc Dd) t).emb := by
    kernel_exact fun t => Y.sortsLeftD_strandCodes_natural hper sc kc Dd L R' X E (Y.twoLetterWord b) t
  have hE : ∀ t, ((cellCodes Y (Y.sortsLeftD hper sc kc Dd) t).emb)ᴴ * (cellCodes Y (Y.sortsLeftD hper sc kc Dd) t).emb
      = 1 := fun t => (cellCodes Y (Y.sortsLeftD hper sc kc Dd) t).embIso
  kernel_exact kapp% @cutStrandC2SL_of_bundle_rel q P R₀ D period inferInstance pair S C finite inferInstance
    inferInstance Y (NYD) Cd k' R' ((NYD).points R') ((NYD).readers R') X E (fun t => (sc t).U)
    (fun t => openedIdx S (cellCodes Y (Y.sortsLeftD hper sc kc Dd) t).word) inferInstance inferInstance
    (Y.sortsCoordsD hper sc kc Dd) (fun t => (cellCodes Y (Y.sortsLeftD hper sc kc Dd) t).emb) (Y.testCutStrand b)
    (Y.copyTestCut b) (Y.copyTestAdj b) (Y.testCutStrand_copyAdjLaws b) (Y.sortsRelD hper sc kc Dd) hE
    (Y.sortsLeftD_relLeftOn_rank hper sc kc Dd L Cd hrank) (Y.sortsLeftD_relMix hper sc kc Dd L)
    (Y.sortsLeftD_relCross hper sc kc Dd L) (Y.sortsLeftD_relMixOpened hper sc kc Dd L) hY
    (fun t => Y.sortsOwnPassD hper sc kc Dd L (Y.testCutStrand b).obj t) hT HL (Y.cellNatural_testCut_diag hper sc kc Dd L R' X E hbr b)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
