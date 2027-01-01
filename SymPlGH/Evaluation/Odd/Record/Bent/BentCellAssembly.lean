module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentPremises
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostLetterPassesWhole
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBlockRoot
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostDBPos
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentFields
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentScale
public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnedScale
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentStab
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentCentre
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireCopyBaseNat
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentCupCap
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireBaseNatWhole
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentCentreCopies
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The data of the host of the cell at a record frame from its parts (Lemmas 15.16 and 15.17)

Lemmas 15.16, 15.17 and 15.25.

The data of the host of the cell (`CellBentData`) at a record frame take the uncut host of the cell as the code
(`wholeHostCode`) with the passages of the twisted host through the letters (`hostLetterPassesWhole`), the block
dimension of the host (`hostDB`, positive) with its square root in the field of the record (`cellBlockRoot`); the
normalised source read in the field of the record (`cellSrcUL`); the positions of the pairs of slots of the two outer
sorts at the bent datum (`bentCellOrbit`) with the slots of the sort of the centre as labels (`bentCentreLabels`), the
copies of the centre (`centreCopy`) at the root and their supports (`centreSupp`) at the block dimension, scaled by
the ratio of the scalars of the units of the uncut host and of the code of the centre, moved by the stabiliser
(`bent_hstabm`, `bent_hstabc`, `bent_hstabs_host`); the centre of the host self-adjoint with column `d_B⁻¹ e`
(`cellBent_hca₀_whole`, `cellBent_hcc₀_whole`); the crossing and letter laws of the vacua, among them the braid
identity, from the naturality at the datum with the wire of the projection, the product and the passages of the
uncut host (`cellWire_hbE_whole`, `cellWire_hbM_whole`, `cellWire_hbW_whole`), the two-pair identity and the passages
of the copies through the wire letters (`cellWireCell_crossLaws_of_pass`); the passages of the two blocks of the host
through the wire letters and the actual coactions of the wire letters (`cellWireCoactionActual`). The host word is
nonempty since it is four pairs `[V^∨, V]` (`cellBentDataOf`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes PhysicalFrame SymPlGH.Evaluation.Odd.Detectors
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Symmetric (sepMorW)
open SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.OrderedCoordinateMatrix

section Bent

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

namespace RNatCell

variable (Y : RNatCell S C finite) {N : FrobNewCodes S} (Np : N.Placement) {Cd : N.family.Coords} {k' : ℕ}
  (R' : Cd.FrameResolution k')
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
  (E : X.ExtendedReaders) (rd : ∀ j t, R'.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
  (hδ : (Np.familyRanges Y.xfer Y.roots C Y.conj Y.keep).FusedReadersActual Cd R' X E rd)


open scoped Notation.Eb Notation.Rb_2 Notation.lawsb_2 Notation.Cfc Notation.srcD Notation.HostY Notation.KW Notation.PW
  Notation.hWW Notation.eH Notation.mH Notation.uH Notation.LObjY Notation.AlphY Notation.CTY Notation.Rn_2
  Notation.RLaws_2 Notation.TPk Notation.W0 Notation.UL₀ Notation.p₀ Notation.X₀ Notation.Ob Notation.Ab Notation.c₀b

set_option hygiene false in
local notation "rH" => (Rn).conj (X.ι (KW).b_field.choose * (X.ι Kc.b_field.choose)⁻¹)

set_option hygiene false in
local notation "s₀b" => bentCentreSupp0 Y R' X (Eb) hK hO hF (rH)

set_option hygiene false in
local notation "Cu" => cellWireCell Y N R' X (Eb) hK hO (KW) hNe hNm hNu (Ob) (Ab) (p₀) (X₀) (c₀b) (s₀b) Unit
  (Rb).unitIncZ (hostDB Y) (cellBlockRoot Y X) (Rb).unitSlotInc ⊤
  (obimod_cellWirePass₀ Y N R' X (Eb) hK hO (KW) (PW) (UL₀) hN hper (cellSrcU_hom Y Np hper)
    (cellSrcU_dual_hom Y Np hper) (cellSrcUL_emb Y X))
  (obimod_cellWireCross₀ Y N R' X (Eb) hK hO (KW) (PW) (UL₀) hN hper (cellSrcU_hom Y Np hper)
    (cellSrcU_dual_hom Y Np hper) (cellSrcUL_emb Y X) hNe) hcd hQs
  (RecordDatum.unitIncZ_central (lawsb)) (RecordDatum.unitIncZ_star (lawsb)) (RecordDatum.unitIncZ_idem (lawsb))
  (RecordDatum.unitIncZ_letter (lawsb)) (cellBlockRoot_spec Y X) (bent_hstabm Y N R' (KW) X (Eb) hK hO)
  (bent_hstabc Y N R' Kc zs hZ X (Eb) hK hO hF (cellBlockRoot Y X))
  (bent_hstabs_host Y Np R' X E hK hO Kc zs hZ hF)
  (RecordDatum.slotAction_unitIncZ (lawsb) ⊤) (RecordDatum.unitSlotInc_surj (R := Rb) ⊤)

include Np in
/-- **The stabiliser of the base position moves the supports of the copies at the host with their labels**
(`hstabs`, Lemma 15.17): the supports of the copies of the centre scaled to the unit of the uncut host. -/
theorem bent_hstabs_host (hK : MatOverL X.L (Cfc).K) (hO : MatOverL X.L Y.O.res.ι)
    {ec : (HostY).obj ⟶ (HostY).obj} {muc : (HostY).obj ⊗ (HostY).obj ⟶ (HostY).obj}
    {uc : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ (HostY).obj} (Kc : CellWordCode Y (HostY).obj ec muc uc)
    (zs : N.τ) (hZ : N.G.code zs = Kc.codeR) (hF : CentreCopyField Y N R' Kc zs hZ X) :
    ∀ k, (Ob).act k (Ob).base = (Ob).base → ∀ j, (Rb).slotAction k *ᵥ (s₀b) j = (s₀b) ((Ab).act k j) :=
  fun k hk j => (Matrix.mulVec_smul _ _ _).trans
    (congrArg ((rH) • ·) (bent_hstabs Y N R' Kc zs hZ X (Eb) hK hO hF (cellBlockRoot Y X) (hostDB Y) k hk j))

set_option maxHeartbeats 2500000

include Np in
/-- **The data of the host of the cell at a record frame from its parts** (Lemmas 15.16 and 15.17):
the uncut host of the cell as the code, with the passages of the
twisted host through the letters, the normalised source read in the field of the record, the block dimension of the
host and its square root in the field of the record, the orbit of the base pair at the bent datum with the copies of
the centre of a code of the centre and their supports scaled to the unit of the uncut host; given the naturality of
the passages and of the structure maps of the host, the copy cut data of the copies and their supports summing to a
nonzero multiple of the unit, the two-pair identity at the slot moves, the passage of the copies through the wire
letters, the host word four pairs `[V^∨, V]` and lawful passages of its two blocks through the wire letters realized
physically at the bend frame; the naturality at the datum with the wire of the projection, the
product and the passages of the uncut host follows from the bridge of its host cable (the crossing and letter laws). -/
def cellBentDataOf
    (hK : MatOverL X.L (Cfc).K) (hO : MatOverL X.L Y.O.res.ι)
    (hN : ∀ b, CellNatural Y N R' X (Eb) (cellPassMap Y (PW) b))
    (hper : 1 < period)
    (hNe : CellNatural Y N R' X (Eb) (CellWordCode.eOf (KW)))
    (hNm : CellNatural Y N R' X (Eb) (CellWordCode.muOf (KW)))
    (hNu : CellNatural Y N R' X (Eb) (CellWordCode.uOf (KW)))
    {ec : (HostY).obj ⟶ (HostY).obj} {muc : (HostY).obj ⊗ (HostY).obj ⟶ (HostY).obj}
    {uc : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ (HostY).obj} (Kc : CellWordCode Y (HostY).obj ec muc uc)
    (zs : N.τ) (hZ : N.G.code zs = Kc.codeR) (hF : CentreCopyField Y N R' Kc zs hZ X)
    (hcd : ∀ i, RecordDatum.CopyCutData (lawsb) (eH) (mH) (uH) (X₀) (hostDB Y) ((c₀b) i) ((s₀b) i))
    (hQs : ∀ i, RecordDatum.ocut (Rb) ((s₀b) i) (RecordDatum.copyCutO (lawsb) (mH) ((c₀b) i)) =
      RecordDatum.copyCutO (lawsb) (mH) ((c₀b) i))
    (hs : ∃ lam : X.L.K, lam ≠ 0 ∧ ∑ i, (s₀b) i = lam • (Rb).unit)
    (hcpass : ∀ c, CellWireLetters N R' X (Eb) c → ∀ i, RecordDatum.ocomp (lawsb) (p₀ c)
        (RecordDatum.otensor (lawsb) ((c₀b) i) (RecordDatum.oid (lawsb) [c])) =
      RecordDatum.otensor (lawsb) (RecordDatum.oid (lawsb) [c]) ((c₀b) i))
    (hsym : ∀ k : (Rn).Perms, ∃ g₀ : SlotPerm (S.outer.slotCount Y.O.sort),
      slotPerm Y.O.sort g₀ = FrameChain.oldSlotMove S.outer N.G N.mixed Cd Y.O ((TPk) k) ∧
      ((CTY) (wireProj Y (e := CellWordCode.eOf (KW)) ▷ (W0)) *
          kronConj (Y.O.res.α g₀) ((CTY) ((W0) ◁ wireProj Y (e := CellWordCode.eOf (KW))))) *
          kronConj (Y.O.res.α g₀) ((CTY) (wireCross Y (PW))) *
          (kronConj (Y.O.res.α g₀) ((CTY) (wireProj Y (e := CellWordCode.eOf (KW)) ▷ (W0))) *
            (CTY) ((W0) ◁ wireProj Y (e := CellWordCode.eOf (KW)))) *
            (CTY) (wireCross Y (PW)) *
            ((CTY) (wireProj Y (e := CellWordCode.eOf (KW)) ▷ (W0)) *
              kronConj (Y.O.res.α g₀) ((CTY) ((W0) ◁ wireProj Y (e := CellWordCode.eOf (KW))))) =
        (CTY) (wireProj Y (e := CellWordCode.eOf (KW)) ▷ (W0)) *
          kronConj (Y.O.res.α g₀) ((CTY) ((W0) ◁ wireProj Y (e := CellWordCode.eOf (KW)))))
    (hH : hWW = (List.replicate 4 [RecordDatum.wireDual, RecordDatum.wire]).flatten)
    (bp : (Cu).vacua.BlockLetterActs (RecordDatum.wireDual (R := X.fusedDatum (Eb)) : Fin (Rb).letters))
    (hbp : bp.Obimod) (hbpw : ∀ w, bp.Passes w)
    (hbp_p : bp.Phys (Np.bendWirePhysFrame R' Y.xfer Y.roots C Y.conj Y.keep X E false))
    (vsel : ((Rb).Reg → X.L.K) →
      Fin (X.fusedInputsSys (Eb).srt (Eb).rs (Eb).readerL (Eb).readerLaws).datum.slotMatePieces → (Ob).V) :
    CellBentData Y Np R' X E :=
  have hL := cellWireCell_crossLaws_of_pass Y N R' X (Eb) hK hO (KW) (PW) (UL₀) hN hper (cellSrcU_hom Y Np hper)
    (cellSrcU_dual_hom Y Np hper) (cellSrcU_unitary Y) (cellSrcUL_emb Y X) hNe hNm hNu (Ob) (Ab) (c₀b) (s₀b) Unit
    (Rb).unitIncZ (hostDB Y) (cellBlockRoot Y X) (Rb).unitSlotInc ⊤ hcd hQs (RecordDatum.unitIncZ_central (lawsb))
    (RecordDatum.unitIncZ_star (lawsb)) (RecordDatum.unitIncZ_idem (lawsb)) (RecordDatum.unitIncZ_letter (lawsb))
    (cellBlockRoot_spec Y X) (bent_hstabm Y N R' (KW) X (Eb) hK hO)
    (bent_hstabc Y N R' Kc zs hZ X (Eb) hK hO hF (cellBlockRoot Y X))
    (bent_hstabs_host Y Np R' X E hK hO Kc zs hZ hF)
    (RecordDatum.slotAction_unitIncZ (lawsb) ⊤) (RecordDatum.unitSlotInc_surj (R := Rb) ⊤)
    (fun c => cellWirePass₀_supp Y N R' X (Eb) hK hO (KW) (PW) (UL₀) hN hper (cellSrcU_hom Y Np hper)
      (cellSrcU_dual_hom Y Np hper) (cellSrcUL_emb Y X) hNe c) hcpass
    (cellWire_hbE_whole Y N R' X (Eb) hK hO (UL₀) hN hper (cellSrcU_hom Y Np hper) (cellSrcU_dual_hom Y Np hper)
      (cellSrcUL_emb Y X) hNe)
    (cellWire_hbM_whole Y N R' X (Eb) hK hO (UL₀) hN hper (cellSrcU_hom Y Np hper) (cellSrcU_dual_hom Y Np hper)
      (cellSrcUL_emb Y X) hNe hNm)
    (cellWire_hbW_whole Y N R' X (Eb) hK hO (UL₀) hN hper (cellSrcU_hom Y Np hper) (cellSrcU_dual_hom Y Np hper)
      (cellSrcUL_emb Y X) hNe) hsym
  { K := KW
    Pp := PW
    UL := UL₀
    hK := hK
    hO := hO
    hN := hN
    hper := hper
    h₁ := cellSrcU_hom Y Np hper
    h₂ := cellSrcU_dual_hom Y Np hper
    hU := cellSrcU_unitary Y
    hUL := cellSrcUL_emb Y X
    hNe := hNe
    hNm := hNm
    hNu := hNu
    O := Ob
    A := Ab
    c₀ := c₀b
    s₀ := s₀b
    dB := hostDB Y
    root := cellBlockRoot Y X
    hcd := hcd
    hQs := hQs
    root_spec := cellBlockRoot_spec Y X
    hstabm := bent_hstabm Y N R' (KW) X (Eb) hK hO
    hstabc := bent_hstabc Y N R' Kc zs hZ X (Eb) hK hO hF (cellBlockRoot Y X)
    hstabs := bent_hstabs_host Y Np R' X E hK hO Kc zs hZ hF
    hs := hs
    hne := by rw [hH]; simp
    hb := hostDB_pos Y
    hB := Nat.cast_ne_zero.mpr (hostDB_pos Y).ne'
    hcross := hL.1
    hca₀ := cellBent_hca₀_whole Y N R' X (Eb) hK hO (UL₀) hper (cellSrcU_hom Y Np hper) (cellSrcU_dual_hom Y Np hper)
      (cellSrcUL_emb Y X) hNe hNm hNu hN
    hcc₀ := cellBent_hcc₀_whole Y N R' X (Eb) hK hO (UL₀) hper (cellSrcU_hom Y Np hper) (cellSrcU_dual_hom Y Np hper)
      (cellSrcUL_emb Y X) hNe hNm hNu hN
    hcpass := hcpass
    hbraid := fun c _ v w => hL.2.pass_braid c v w
    hH := hH
    bp := bp
    hbp := hbp
    hbpw := hbpw
    hbp_p := hbp_p
    ξ := cellTurnedScale Y X
    hξ := cellTurnedScale_ne Y X turnedClassCount_ne
    hwire := cellWireCoactionActual Y Np
    vsel := vsel }

set_option maxHeartbeats 200000

end RNatCell

end Bent

end SymPlGH.Evaluation.Odd.Record
