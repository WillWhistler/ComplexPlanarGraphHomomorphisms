module

public import SymPlGH.Evaluation.Odd.Record.Slot.SlotSelectorSplit
public import SymPlGH.Evaluation.Odd.Record.R.RNatBentMemberLandPins
public import SymPlGH.Evaluation.Odd.Record.LandOfForwardSlots
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotComparisonFix
public import SymPlGH.Evaluation.Odd.Record.Member.MemberCopyOver
public import SymPlGH.Evaluation.Odd.Record.PlaceCutPinnedSlot
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreWeightAtPin
public import SymPlGH.Evaluation.Odd.Record.ForwardSquaresOfPush
public import SymPlGH.Evaluation.Odd.Record.PositionTwistedRefPin
public import SymPlGH.Evaluation.Odd.Record.Cell.CellRightLandFromLeft
public import SymPlGH.Evaluation.Odd.Record.Bent.BentOneLetterPinnedColumnAt
public import SymPlGH.Evaluation.Odd.Record.Cell.CellRightBlockTotal
public import SymPlGH.Evaluation.Odd.Record.R.RNatBentMemberLandLeft
public import SymPlGH.Evaluation.Odd.Record.ForwardOfSecondComparison
public import SymPlGH.Evaluation.Odd.Record.Cell.CellOwnCodesMirror
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPosHostBimod
public import SymPlGH.Util.LandApp
public import SymPlGH.Util.AppUnchecked
public import SymPlGH.Util.KernelParts
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Util.LandTactics
public import SymPlGH.Evaluation.Odd.Record.Bent.NotationBent
public import SymPlGH.Evaluation.Odd.Record.R.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The right block lands at the members of a family at the vacua of the pieces (Lemma 15.17)

Lemma 15.17.

At a member `e` below an atom of the scalars passing the letters, some right block fixes the copy of the reader of a
live slot piece (`rnatBentLandOutputRight`): the combined right landing at the bend datum
(`RNatCell.CellBentData.land_of_forward_slots`) with the comparison reader of the slot of the piece, the right
middle data of the blocks, the pinned right block at the moved slot and the forward comparison of the centre with the
comparison code.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open scoped BentInputs

open CategoryTheory MonoidalCategory Matrix
open SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes PhysicalFrame
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Detectors
open SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.OrderedCoordinateMatrix
open SymPlGH.Evaluation.Odd.Structure (leftMulM rightMulM)
open scoped Kronecker

open scoped Notation.NC Notation.NpC Notation.EbC Notation.lawsC Notation.KWC Notation.FIC Notation.hFC Notation.HostC
  Notation.vSC

set_option hygiene false in
local notation "vSB" => (RNatCell.HeadsAtOpened.vSel cell H HL LR e ((FIC).datum.smPieceAt b (some j)) :
  (bic_of% ha).data.cw.vacua.V)

open scoped Notation.σC

namespace RNatCell
set_option maxHeartbeats 2600000

open scoped Notation.AlphY Notation.EActY

/-- **The realized position of a cell with its own codes is the cut of the empty identity by a central idempotent**
(Lemma 15.16): `exists_cellPos_eq_ocut` at the bridges of the sorts of the own codes. -/
theorem exists_cellPos_eq_ocut_own {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P}
    {D : FramedProductData P R₀} {period : ℕ} [NeZero period]
    {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
    {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
    [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
    {Lc : RNatSort → LeftOpenedCode S} (hLc : Y.OwnCodes Lc) (L : CrossLaws (cellCodes Y Lc))
    {Cd : (openedNewCodes (cellCodes Y Lc) L).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
    (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (openedNewCodes (cellCodes Y Lc) L).charged)
      (openedNewCodes (cellCodes Y Lc) L).letterSort
      (pointReaders R'.toSlotFrame ((openedNewCodes (cellCodes Y Lc) L).points R')
        ((openedNewCodes (cellCodes Y Lc) L).readers R')))
    (E : X.ExtendedReaders)
    (hK : MatOverL X.L (FrameChain.frameChainOf S.outer (openedNewCodes (cellCodes Y Lc) L).G
      (openedNewCodes (cellCodes Y Lc) L).mixed Cd Y.O R').K)
    (hO : MatOverL X.L Y.O.res.ι) :
    ∃ x : (X.adjoinWireDatum E false).Reg → X.L.K, (X.adjoinWireDatum E false).IsCentral x ∧
      (X.adjoinWireDatum E false).prod x x = x ∧
      realNat Y (openedNewCodes (cellCodes Y Lc) L) R' X E hK hO (cellPosAW Y) (cellPosAW_actual Y) =
        RecordDatum.ocut (X.adjoinWireDatum E false) x (RecordDatum.oid (X.adjoinWireDatum_laws E false)
          (cellWord Y (openedNewCodes (cellCodes Y Lc) L) R' X E (𝟙_ _))) := by
  obtain ⟨hper', Hg, Hz', comp, kc, Dd, hB, rfl⟩ := hLc
  have hbr := realizedBridge_cellSorts Y hper' Hg Hz' comp hB
  have hA := cellPosAW_actual Y
  have hN := Y.cellNatural_diag_of_squares hper' (Y.cellSorts Hg Hz' comp) kc Dd L R' X E
    (g := cellPosAW Y) hA fun t =>
      kPair_cutCab_square_idem Y (Y.sortRealized (Y.cellSorts Hg Hz' comp t) hper')
        (listPassive S ((AlphY).rword (𝟙_ _))) (Y.realizeWire_act hA) (realizeWire_idem Y (cellPosAW_idem Y))
        (realize_wholeBank_of_act Y (Y.realizeWire_act hA)) _ (listCable_hom_wire _ _)
        (treeCable_word _ _ (fun _ => rfl) _ rfl) (hbr t _ _)
  have hb := obimod_realNat Y (openedNewCodes _ L) R' X E hK hO hA hN
  have hc := (ocomp_realNat Y (openedNewCodes _ L) R' X E hK hO hA hA).trans
    (realNat_of_eq Y (openedNewCodes _ L) R' X E hK hO (cellPosAW_idem Y) ((EActY).comp_mem hA hA) hA)
  exact RecordDatum.exists_centralIdem_of_closed (X.adjoinWireDatum_laws E false) _ hb hc

end RNatCell

/-- Move the action of the comparison reader through the pair equivalence. -/
private theorem fix_of_reader_eq {I : Type} [Fintype I] {D D' T : Matrix I I ℂ}
    (e : D = D') (h : D * T = T) : D' * T = T := e ▸ h

/-- Put the cut factor beside the two piece factors in the fixed vector. -/
private theorem fix_of_kron_split {r n o : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] [Fintype o]
    {X : Matrix r r ℂ} {M : Matrix n n ℂ} {Θ : Matrix (r × n) o ℂ} {F : Matrix (r × n) (r × n) ℂ}
    (h : F * (((1 : Matrix r r ℂ) ⊗ₖ M) * ((X ⊗ₖ (1 : Matrix n n ℂ)) * Θ)) =
      ((1 : Matrix r r ℂ) ⊗ₖ M) * ((X ⊗ₖ (1 : Matrix n n ℂ)) * Θ)) :
    F * ((X ⊗ₖ M) * Θ) = (X ⊗ₖ M) * Θ := by
  rw [kron_unit_mul_left _ X M Θ rfl] at h
  exact h

set_option maxHeartbeats 8000000 in
/-- **A right block lands at the members of a family at the vacua of the pieces** (Lemma 15.17). -/
theorem rnatBentLandOutputRight : RNatBentLandOutputRight := by
  classical
  intro q P Rp D s C hs finite roots pair inR inL S cell Lc L J hLc hNc hper Hz hLz Cd k' R' X hmem H HL LR hHA hcnt hHZ
    hK hO hR hE hav hsupp hN hNe hNm hNu hZ hcore hNB hNC hnat Rr At hAc hAt e he b j ha hw
  -- the turned base laws and the pinned bent composite with its column, before the own codes are unfolded
  have hNs := app_unchecked% (@RNatCell.cellLandNaturals_own) q P Rp D (2 ^ s)
    (inferInstance : NeZero (2 ^ s)) pair S C finite inR inL cell Lc hLc L Cd k' R' X (EbC)
  have hcs10 := app_unchecked% (@RNatCell.cellTurnedModLaws_own) q P Rp D (2 ^ s)
    (inferInstance : NeZero (2 ^ s)) pair S C finite inR inL cell Lc hLc L Cd k' R' X (EbC) hK hO hNB hNC
  have hpivN := X.adjoinWireDatum_pivotalBends' (EbC) false
  have hob2 := RNatCell.bentOneLetter_pinned_and_column_at cell R' X (EbC) hK hO
    hNB hNC (RNatCell.cellNatural_blockId_ownCodes cell hLc L R' X (EbC) false)
    (RNatCell.cupWire_actual cell) hpivN RNatSort.centre hZ
  have hX := RecordDatum.WireCell.record_laws (RNatCell.CellBentData.laws (bic_of% ha).data)
  have hsn := RecordDatum.adjoinWire_snake
    (X.fusedBend_snakeSys (EbC).srt (EbC).rs (EbC).readerL)
    (RecordDatum.WireLetters.Laws.toBend (X.fused_dual_dualSys (EbC).srt (EbC).rs (EbC).readerL)
      (X.fusedWire_lawsSys (EbC).srt (EbC).rs (EbC).readerL false))
  have hl := kapp% (X.bendWirePair_laws R' (EbC)) hsn hpivN (by kernel_refl)
  -- the left witness at the cut reader
  have hiL := kapp% (@rnatBentMemberLandLeftAt) q P Rp D s C hs finite roots pair inR inL S cell Lc L (@J) hLc hNc
    hper Hz hLz Cd k' R' X hmem H HL LR hHA hcnt hHZ hK hO hR hE hav hsupp hN hNe hNm hNu hZ hcore hNB hNC hnat Rr At
    hAc e he b j ha hw
  -- the coordinates of the piece (as in the pinned place cut of the refined head cut)
  let eP := (RNatCell.cellPieceG (X := X) (E := EbC) ((FIC).datum.smPieceAt b (some j))).symm.trans
    (RecordDatum.slotWordEquiv
      (RecordDatum.WireLetters.toBend (X.fused_dual_dualSys (EbC).srt (EbC).rs (EbC).readerL)
        (X.fusedWireSys (EbC).srt (EbC).rs (EbC).readerL false))
      ((FIC).datum.slotMateEquiv_symm_pieceAt b j) (ResolvedChargedData.ExtendedReaders.cd (X := X) b))
  have hh : ∀ y₁ y₂, eP (y₁, y₂) = (y₁.1, y₂) := fun y₁ y₂ =>
    (ResolvedChargedData.ExtendedReaders.slotWordEquiv_wireSplitG (EbC)
      ((FIC).datum.smPieceAt b (some j)) ⟨b, (FIC).datum.slotOfOption b (some j)⟩
      ((FIC).datum.slotMateEquiv_symm_pieceAt b j) y₁ y₂).trans rfl
  -- the comparison reader of the slot fixes the cut reader
  have hD := ResolvedChargedData.ExtendedReaders.HeadCuts.slot_comparison_fix_member H HL LR
    ((FIC).datum.smPieceAt b (some j)) ⟨b, (FIC).datum.slotOfOption b (some j)⟩
    ((FIC).datum.slotMateEquiv_symm_pieceAt b j) j.isLt e
  have hspl := CentreSelector.split_reader R'.toSlotFrame.mul
    (R'.copyImage (Sum.inr (RNatSort.comp b)) (H.pieceEquiv b ⟨j.val, j.isLt⟩).1) ((J R').1.ρ b) eP
  have hDs := fix_of_reader_eq hspl hD
  have hps := CentreSelector.splitPlace_laws ((J R').1.hρ b) eP
  -- the copy is nonzero and over the field
  have hne := (bic_of% ha).data.copies_ne_zero (hAc e he) ((FIC).datum.smPieceAt b (some j)) (by kernel_exact ha)
  have hvf := (bic_of% ha).data.member_copy_over ((FIC).datum.smPieceAt b (some j)) e ((bic_of% ha).data.rdW
    ((FIC).datum.smPieceAt b (some j)))
  -- the realized position of the cell
  have hob12 := RNatCell.exists_cellPos_eq_ocut_own cell hLc L R' X (EbC) hK hO
  -- the forward comparison of the centre with the comparison code
  let d := Equiv.cast (RNatCell.centreH_eq cell (NC) (RNatCell.zWordCode cell) RNatSort.centre hZ).symm
  let M := fun z => cell.secondLegAtCentre (d.symm z)
  have hc := kapp% ((J R').1.second) hZ b
  have hob16 := kapp% ((bic_of% ha).data.forward_of_second_comparison hper cell.M b j eP hh
    (Sum.inr (RNatSort.comp b)) (Sum.inr RNatSort.centre) ((J R').1.ρ b) M) hc
  have hPcodes := RNatCell.OwnCodes.family_P hLc L
  have hpassR := fun k : (bic_of% ha).data.cw.vacua.ι vSB => (bic_of% ha).hcpass _ (Or.inl rfl) ((bic_of% ha).data.A.act
    ((bic_of% ha).data.O.shift vSB)⁻¹ k)
  have hce := fun k : (bic_of% ha).data.cw.vacua.ι vSB =>
    (Rr.hcd ((bic_of% ha).data.A.act ((bic_of% ha).data.O.shift vSB)⁻¹ k)).c_e
  -- the combined right landing at the vacuum of the piece at the cell
  kernel_exact (land_app% (app_unchecked% (@RNatCell.cellBent_rightLand_from_left) q P Rp D (2 ^ s)
    (inferInstance : NeZero (2 ^ s)) pair S C finite inR inL cell (NC) (NpC) Cd k' R' X (EbC) hK hO hN
    (lt_trans one_lt_two hper) hNe hNm hNu RNatSort.centre hZ (rest_field% Rr) Rr) (hX) (hNB) (hNC) (hNs.1) (hNs.2.1)
    (RNatCell.cupWire_actual cell) (hpivN) (X.bendWirePairW R' (EbC) hsn) (hl.1) ((bic_of% ha).data) (hPcodes) (hE)
    (hcs10.choose) (hcs10.choose_spec) (hob12.choose) (hob12.choose_spec.1) (hob12.choose_spec.2.2) vSB
    (by kernel_refl) (Sum.inr (RNatSort.comp b)) ((H.pieceEquiv b ⟨j.val, j.isLt⟩).1)
    (CentreSelector.splitPlace ((J R').1.ρ b) eP) hps (Equiv.refl _) e (hAt e he)
    ((bic_of% ha).data.cellPieceA ((FIC).datum.smPieceAt b (some j)))
    ((bic_of% ha).data.cellPieceB ((FIC).datum.smPieceAt b (some j)))
    (RNatCell.cellReaderCoords (X := X) (E := EbC) ((FIC).datum.smPieceAt b (some j))) hDs hne hvf
    (hiL.choose) (fix_of_kron_split hiL.choose_spec) (hob16.choose) (hob16.choose_spec.1) (hob16.choose_spec.2.1) M
    (hob16.choose_spec.2.2) hpassR hce (hob2.choose) (hob2.choose_spec.1) (hob2.choose_spec.2))

end SymPlGH.Evaluation.Odd.Record
