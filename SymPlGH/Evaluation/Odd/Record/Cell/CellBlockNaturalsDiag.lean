module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentNaturalDiag
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentNaturalOwn
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentNatural
public import SymPlGH.Evaluation.Odd.Record.Cell.CellChartConjLift
public import SymPlGH.Evaluation.Odd.Record.Cell.CellChartBaseNat
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentFields
public import SymPlGH.Evaluation.Odd.Record.R.RNatCellCodes
public import SymPlGH.Evaluation.Odd.Record.Cell.CellStrandBlockNatural
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The naturality of the blocks and strands of the host at the codes with the comparison codes on their sub-codes
(Lemmas 15.16 and 15.17)

Lemmas 15.16 and 15.17.

At the codes of the cell with the comparison codes on their sub-codes (`sortsLeftD`), with the bridges of the
realizations of the full codes, by B2 and the projection rule (`cellNatural_diag_conjLift`,
`cellNatural_diag_of_squares`):

* `RNatCell.cellNatural_blockPass_diag`: the passages `g_B b x` of the vacua of the host through the letters of the
  wire are natural for the passages of the extra words;
* `RNatCell.natW_otwist_cellChartRec_diag`: the base cable of the uncut host is natural for every slot twist of the
  realized chart of a block;
* `RNatCell.cellNatural_id_diag`, `RNatCell.cellNatural_strandId_diag`, `RNatCell.cellNatural_strandPass_block_diag`,
  `RNatCell.cellNatural_strandPass_diag`: the identity of a word, the identity of the strand word of a lift and the
  passages of a strand through the word of a vacuum and through a word in the wire are natural;
* `RNatCell.olin_realNat_strandId_diag`, `RNatCell.olin_liftCable_strand_diag`: the realized strand identity and the
  record cables of a lift are right linear (the inputs `hPA`, `hLA` of the projection rule).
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
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker
open SymPlGH.Evaluation.Odd.Detectors.Alpha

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
  (E : X.ExtendedReaders) (hbr : ∀ t, RealizedBridge Y (Y.sortRealized (sc t) hper))

open scoped Notation.LObjY Notation.AlphY Notation.ExtCY_2 Notation.EActY Notation.UReal Notation.LiftsY_2
  Notation.FixY_2 Notation.HutY_2 Notation.HostY Notation.StrandY_4 Notation.ND_cellJ Notation.KW Notation.PW
  SymPlGH.Evaluation.Odd.Record.Notation.RL

include hbr

/-- **The naturality at the passages of the vacua of the host through the letters of the wire**, at the codes with the
comparison codes on their sub-codes (Lemma 15.16): B2 at the passage `g_B b x` and the bridges of the full
codes. -/
theorem cellNatural_blockPass_diag (b x : Bool) : CellNatural Y (ND) R' X E (blockPassMap Y b x) :=
  Y.cellNatural_diag_conjLift hper sc kc Dd L R' X E hbr (blockPassMap_actual Y b x) (conjLift_blockPass Y b x)

/-- **The base cable of the uncut host is natural for the slot twists of the realized charts of the blocks**, at the
codes with the comparison codes on their sub-codes (Lemmas 13.27, 15.16 and 15.17). -/
theorem natW_otwist_cellChartRec_diag
    (hK : MatOverL X.L (FrameChain.frameChainOf S.outer (ND).G (ND).mixed Cd Y.O R').K)
    (hO : MatOverL X.L Y.O.res.ι) (b : Bool) (k : (X.adjoinWireDatum E false).Perms) :
    RecordDatum.CabNat (laws := RL)
      (h := (⟨cellHostWord Y (ND) R' X E (HostY).obj⟩ : RecordDatum.WordCat (RL)))
      (RecordDatum.wordRd (RL) (cellHostE Y (ND) R' X E hK hO (KW)))
      (fun c => RecordDatum.wordRd (RL) (cellWirePass₀ Y (ND) R' X E hK hO (KW) (PW) (cellSrcUL Y X) c))
      (RecordDatum.wordRd (RL) (RecordDatum.otwist (RL) k (cellChartRec Y (ND) R' X E hK hO b))) := by
  have hper₁ : 1 < period := lt_trans one_lt_two hper
  have a := natW_otwist_cellChartRec Y (ND) R' X E hK hO (cellSrcUL Y X)
    (fun b => Y.cellNatural_diagPass hper sc kc Dd L R' X E hbr b) hper₁
    (cellSrcU_hom Y (cellPlacement Y _ L) hper₁) (cellSrcU_dual_hom Y (cellPlacement Y _ L) hper₁)
    (cellSrcUL_emb Y X) (Y.cellNatural_diagE hper sc kc Dd L R' X E hbr) b
    (Y.cellNatural_cellChart_diag hper sc kc Dd L R' X E hbr b) k
  exact a

/-- **The checking rule at the identity of a word**, at the codes with the comparison codes on their
sub-codes, from the bridges
of the full codes. -/
theorem cellNatural_id_diag (A : Detectors.Alpha.AWords (LObjY)) : CellNatural Y (ND) R' X E (𝟙 A) :=
  Y.cellNatural_diag_of_squares hper sc kc Dd L R' X E ((EActY).id_mem _) fun t =>
    kPair_cutCab_square_idem Y (Y.sortRealized (sc t) hper) (listPassive S ((AlphY).rword A))
      (Y.realizeWire_act ((EActY).id_mem _)) (realizeWire_idem Y (Category.comp_id (𝟙 A)))
      (realize_wholeBank_of_act Y (Y.realizeWire_act ((EActY).id_mem _))) _ (listCable_hom_wire _ _)
      (treeCable_word _ _ (fun _ => rfl) _ rfl) (hbr t _ _)

/-- **The checking rule at the identity of the strand word of a lift**, at the codes with the comparison codes on their
sub-codes. -/
theorem cellNatural_strandId_diag (x : Bool) : CellNatural Y (ND) R' X E (𝟙 (StrandY x).obj) :=
  Y.cellNatural_id_diag hper sc kc Dd L R' X E hbr _

set_option maxHeartbeats 4400000 in
/-- **The naturality at the passage of a strand of the cell through the word of a vacuum**, at the codes with the
comparison codes on their sub-codes (Lemma 15.16), from B2 at the passage (`conjLift_strandPass_block`). -/
theorem cellNatural_strandPass_block_diag (x b : Bool) :
    CellNatural Y (ND) R' X E ((StrandY x).pass (blockWord Y b)) :=
  Y.cellNatural_diag_conjLift hper sc kc Dd L R' X E hbr (cellStrand_pass_actual Y x _)
    (conjLift_strandPass_block Y x b)

set_option maxHeartbeats 4400000 in
/-- **The naturality at the passage of a strand of the cell through a word in the wire**, at the codes with the
comparison codes on their sub-codes (Lemma 15.16), from B2 at the passage (`conjLift_strandPass`). -/
theorem cellNatural_strandPass_diag (x : Bool) (l : List Bool) :
    CellNatural Y (ND) R' X E ((StrandY x).pass (wireListWord Y l)) := by
  rw [wireListWord_eq Y l]
  exact Y.cellNatural_diag_conjLift hper sc kc Dd L R' X E hbr (cellStrand_pass_actual Y x _)
    (conjLift_strandPass Y x l)

/-- **The realized identity of the strand word of a lift is right linear**, at the codes with the comparison codes on
their sub-codes (the input `hPA` of the projection rule). -/
theorem olin_realNat_strandId_diag
    (hK : MatOverL X.L (FrameChain.frameChainOf S.outer (ND).G (ND).mixed Cd Y.O R').K)
    (hO : MatOverL X.L Y.O.res.ι) (x : Bool) :
    (X.adjoinWireDatum E false).OLin (RL) (realNat Y (ND) R' X E hK hO (𝟙 (StrandY x).obj) ((EActY).id_mem _)) :=
  olin_realNat_id Y (ND) R' X E hK hO _ (Y.cellNatural_id_diag hper sc kc Dd L R' X E hbr _)

/-- **The record cable of a lift through a word in the wire is right linear**, at the codes with the comparison codes
on their sub-codes (the input `hLA` of the projection rule). -/
theorem olin_liftCable_strand_diag
    (hK : MatOverL X.L (FrameChain.frameChainOf S.outer (ND).G (ND).mixed Cd Y.O R').K)
    (hO : MatOverL X.L Y.O.res.ι) (x : Bool) (l : List Bool) :
    (X.adjoinWireDatum E false).OLin (RL) (liftCable Y (ND) R' X E hK hO x l) :=
  olin_liftCable Y (ND) R' X E hK hO x l (Y.cellNatural_strandPass_diag hper sc kc Dd L R' X E hbr x l)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
