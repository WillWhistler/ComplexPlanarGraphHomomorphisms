module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentVacua
public import SymPlGH.Evaluation.Odd.Record.Bent.BentCellAssembly
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostDBPos
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireCupPass
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentSupportNatural
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentRefinedFacts
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentCentreCopies
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Util.KernelParts
public import SymPlGH.Util.InlineProofsAll
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation

/-!
# The complete entries and the cap tests at every record frame from the data of the host of the cell

Lemmas 15.16, 15.17, 15.19 and 15.24.

At every record frame the inputs of the data of the host of the cell (`RNatCell.CellBentInputs`, assembled by
`RNatCell.cellBentDataOf` at the uncut host with the block dimension of the host) with the projection rule on the wire
letters, the copies of the centre realized at the bend frame and the positions and carriers at every corner
(`RNatBentFrameParts`) give the data of the host of the cell at the cell's own codes
(`rnatBentCellData_of_frameParts`): the readers of the slot pieces and the physical vacua of the host follow. These
data (`RNatBentCellData`) give the cell premises at the cell's own codes (`rnatBentCellsOwn_of_data`), so the cell
premises at every placement (`rnatBentCells_of_cellData`).
-/

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

universe u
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
open SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.OrderedCoordinateMatrix

section Bent

without_info_trees
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

namespace RNatCell


without_info_trees
open scoped Notation.Eb

without_info_trees
open scoped Notation.Rb_2

without_info_trees
open scoped Notation.lawsb_2

without_info_trees
open scoped Notation.Cfc

without_info_trees
open scoped Notation.srcD

without_info_trees
open scoped Notation.HostY

without_info_trees
open scoped Notation.LObjY

without_info_trees
open scoped Notation.AlphY

without_info_trees
open scoped Notation.CTY

without_info_trees
open scoped Notation.KW

without_info_trees
open scoped Notation.PW

without_info_trees
open scoped Notation.hWW

without_info_trees
open scoped Notation.eH

without_info_trees
open scoped Notation.mH

without_info_trees
open scoped Notation.uH

without_info_trees
open scoped Notation.Rn_2

without_info_trees
open scoped Notation.TPk

without_info_trees
open scoped Notation.W0

without_info_trees
open scoped Notation.UL₀

without_info_trees
open scoped Notation.p₀

without_info_trees
open scoped Notation.X₀

without_info_trees
open scoped Notation.c₀b

without_info_trees
open scoped Notation.rH

without_info_trees
open scoped Notation.s₀b

without_info_trees
open scoped Notation.Ob

without_info_trees
open scoped Notation.Ab

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "CuI" => cellWireCell Y N R' X (Eb) hK hO (KW) hNe hNm hNu (Ob) (Ab) (p₀) (X₀) (c₀b) (s₀b) Unit
  (Rb).unitIncZ (hostDB Y) (cellBlockRoot Y X) (Rb).unitSlotInc ⊤
  (obimod_cellWirePass₀ Y N R' X (Eb) hK hO (KW) (PW) (UL₀) hN hper (cellSrcU_hom Y Np hper)
    (cellSrcU_dual_hom Y Np hper) (cellSrcUL_emb Y X))
  (obimod_cellWireCross₀ Y N R' X (Eb) hK hO (KW) (PW) (UL₀) hN hper (cellSrcU_hom Y Np hper)
    (cellSrcU_dual_hom Y Np hper) (cellSrcUL_emb Y X) hNe) hcd hQs
  (RecordDatum.unitIncZ_central (lawsb)) (RecordDatum.unitIncZ_star (lawsb)) (RecordDatum.unitIncZ_idem (lawsb))
  (RecordDatum.unitIncZ_letter (lawsb)) (cellBlockRoot_spec Y X) (bent_hstabm Y N R' (KW) X (Eb) hK hO)
  (bent_hstabc Y N R' (zWordCode Y) zs hZ X (Eb) hK hO hF (cellBlockRoot Y X))
  (bent_hstabs_host Y Np R' X E hK hO (zWordCode Y) zs hZ hF)
  (RecordDatum.slotAction_unitIncZ (lawsb) ⊤) (RecordDatum.unitSlotInc_surj (R := Rb) ⊤)

without_info_trees
variable (Y : RNatCell S C finite) {N : FrobNewCodes S} (Np : N.Placement) {Cd : N.family.Coords} {k' : ℕ}
  (R' : Cd.FrameResolution k')
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
  (E : X.ExtendedReaders) (rd : ∀ j t, R'.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
  (hδ : (Np.familyRanges Y.xfer Y.roots C Y.conj Y.keep).FusedReadersActual Cd R' X E rd)


/-- **Two facts at a point** (the generic form of `CellBentRest`): the copy cut data `HCd` and the cut supports `HQs`,
at a point `_p` (the placement). -/
structure CellBentCopyFacts {T : Sort _} (_p : T) (HCd HQs : Prop) : Prop where
  /-- The copy cut data. -/
  hcd : HCd
  /-- The cut supports. -/
  hQs : HQs

with_proofs_inline_all
with_proofs_inline_all
/-- **The facts of the copies of the centre at a record frame of a placement** (Section 15): at the
code of the centre of the cell on the sort `zs`, for the copies of the centre with entries in
the field of the record, their copy cut data at the uncut host with their supports scaled to the unit of the uncut
host. -/
abbrev CellBentRest (hK : MatOverL X.L (Cfc).K) (hO : MatOverL X.L Y.O.res.ι) (zs : N.τ)
    (hZ : N.G.code zs = (zWordCode Y).codeR) (hF : CentreCopyField Y N R' (zWordCode Y) zs hZ X) : Prop :=
  CellBentCopyFacts Np (∀ i, RecordDatum.CopyCutData (lawsb) (eH) (mH) (uH) (X₀) (hostDB Y) ((c₀b) i) ((s₀b) i))
    (∀ i, RecordDatum.ocut (Rb) ((s₀b) i) (RecordDatum.copyCutO (lawsb) (mH) ((c₀b) i)) =
      RecordDatum.copyCutO (lawsb) (mH) ((c₀b) i))

/-- **Inputs with dependent parts** (the generic form of `CellBentInputs`): five conditions, a sort `zs` with a
condition, a condition on both, two facts on all three, and further data depending on everything before. -/
structure BentInputsG (PN Pper PNe PNm PNu : Prop) (τ : Type) (HZ : τ → Prop) (HF : (z : τ) → HZ z → Prop)
    (HCd HQs : (z : τ) → (h : HZ z) → HF z h → Prop)
    (Tail : PN → Pper → PNe → PNm → PNu → (z : τ) → (h : HZ z) → (f : HF z h) → HCd z h f → HQs z h f → Type u) :
    Type u where
  hN : PN
  hper : Pper
  hNe : PNe
  hNm : PNm
  hNu : PNu
  zs : τ
  hZ : HZ zs
  hF : HF zs hZ
  hcd : HCd zs hZ hF
  hQs : HQs zs hZ hF
  tail : Tail hN hper hNe hNm hNu zs hZ hF hcd hQs

/-- **A tail of inputs** (the generic form of `CellBentTail`): two conditions, data, and three laws of the data. -/
structure BentTailG (HSym HCpass : Prop) (BP : Type) (LawB LawW LawP : BP → Prop) (VS : Type) : Type where
  hsym : HSym
  hcpass : HCpass
  bp : BP
  hbp : LawB bp
  hbpw : LawW bp
  hbp_p : LawP bp
  vsel : VS

with_proofs_inline_all
with_proofs_inline_all
set_option maxHeartbeats 2000000 in
include Np in
/-- **The two-pair identity, the passage of the copies and the passages of the blocks** at the inputs of the data of
the host of the cell (`CellBentInputs`): the two-pair identity of the realized host at every slot move, the passage of
the copies through the wire letters by the passages of the uncut host, and lawful passages of the two blocks of the
host through the wire letters, realized physically at the bend frame. -/
abbrev CellBentTail (hK : MatOverL X.L (Cfc).K) (hO : MatOverL X.L Y.O.res.ι)
    (hN : ∀ b, CellNatural Y N R' X (Eb) (cellPassMap Y (PW) b)) (hper : 1 < period)
    (hNe : CellNatural Y N R' X (Eb) (CellWordCode.eOf (KW))) (hNm : CellNatural Y N R' X (Eb) (CellWordCode.muOf (KW)))
    (hNu : CellNatural Y N R' X (Eb) (CellWordCode.uOf (KW))) (zs : N.τ) (hZ : N.G.code zs = (zWordCode Y).codeR)
    (hF : CentreCopyField Y N R' (zWordCode Y) zs hZ X)
    (hcd : ∀ i, RecordDatum.CopyCutData (lawsb) (eH) (mH) (uH) (X₀) (hostDB Y) ((c₀b) i) ((s₀b) i))
    (hQs : ∀ i, RecordDatum.ocut (Rb) ((s₀b) i) (RecordDatum.copyCutO (lawsb) (mH) ((c₀b) i)) =
      RecordDatum.copyCutO (lawsb) (mH) ((c₀b) i)) : Type :=
  BentTailG (∀ k : (Rn).Perms, ∃ g₀ : SlotPerm (S.outer.slotCount Y.O.sort),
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
    (∀ c, CellWireLetters N R' X (Eb) c → ∀ i, RecordDatum.ocomp (lawsb) (p₀ c)
      (RecordDatum.otensor (lawsb) (centreCopy (Eb) hK hO hF (cellBlockRoot Y X) i)
      (RecordDatum.oid (lawsb) [c])) =
    RecordDatum.otensor (lawsb) (RecordDatum.oid (lawsb) [c]) (centreCopy (Eb) hK hO hF (cellBlockRoot Y X) i))
    ((CuI).vacua.BlockLetterActs (RecordDatum.wireDual (R := X.fusedDatum (Eb)) : Fin (Rb).letters))
    (fun bp => bp.Obimod) (fun bp => ∀ w, bp.Passes w)
    (fun bp => bp.Phys (Np.bendWirePhysFrame R' Y.xfer Y.roots C Y.conj Y.keep X E false))
    (((Rb).Reg → X.L.K) →
      Fin (X.fusedInputsSys (Eb).srt (Eb).rs (Eb).readerL (Eb).readerLaws).datum.slotMatePieces → (Ob).V)

include Np in
/-- **The inputs of the data of the host of the cell at a record frame** (Lemmas 15.16 and 15.17):
the naturality of the passages of the uncut host through the letters and of its
projection, product and unit for the passages of the extra words, a period above `1`, a sort of the new codes carrying
the code of the centre of the cell, the entries of the copies of the centre in the field of the record, the facts of the
copies there (`CellBentRest`), the two-pair identity of the realized host at every slot move, the passage of the
copies through the wire letters by the passages of the uncut host, and lawful passages of the two blocks of the host
through the wire letters, realized physically at the bend frame. -/
abbrev CellBentInputs (hK : MatOverL X.L (Cfc).K) (hO : MatOverL X.L Y.O.res.ι) : Type :=
  BentInputsG (∀ b, CellNatural Y N R' X (Eb) (cellPassMap Y (PW) b)) (1 < period)
    (CellNatural Y N R' X (Eb) (CellWordCode.eOf (KW))) (CellNatural Y N R' X (Eb) (CellWordCode.muOf (KW)))
    (CellNatural Y N R' X (Eb) (CellWordCode.uOf (KW))) N.τ (fun zs => N.G.code zs = (zWordCode Y).codeR)
    (fun zs hZ => CentreCopyField Y N R' (zWordCode Y) zs hZ X)
    (fun zs hZ hF => ∀ i, RecordDatum.CopyCutData (lawsb) (eH) (mH) (uH) (X₀) (hostDB Y) ((c₀b) i) ((s₀b) i))
    (fun zs hZ hF => ∀ i, RecordDatum.ocut (Rb) ((s₀b) i) (RecordDatum.copyCutO (lawsb) (mH) ((c₀b) i)) =
      RecordDatum.copyCutO (lawsb) (mH) ((c₀b) i))
    (fun hN hper hNe hNm hNu zs hZ hF hcd hQs =>
      CellBentTail Y Np R' X E hK hO hN hper hNe hNm hNu zs hZ hF hcd hQs)

without_info_trees
variable {Y Np R' X E} {hK : MatOverL X.L (Cfc).K} {hO : MatOverL X.L Y.O.res.ι}

/-- The two-pair identity of the realized host at every slot move. -/
abbrev CellBentInputs.hsym (B : CellBentInputs Y Np R' X E hK hO) := B.tail.hsym

/-- The passage of the copies of the centre through the wire letters. -/
abbrev CellBentInputs.hcpass (B : CellBentInputs Y Np R' X E hK hO) := B.tail.hcpass

with_proofs_inline_all
with_proofs_inline_all
/-- The passages and actions of the two blocks of the host on the wire letters. -/
abbrev CellBentInputs.bp (B : CellBentInputs Y Np R' X E hK hO) := B.tail.bp

/-- The bent passage of the inputs is a bimodule map. -/
theorem CellBentInputs.hbp (B : CellBentInputs Y Np R' X E hK hO) : B.bp.Obimod := B.tail.hbp

/-- The bent passage of the inputs passes every word. -/
theorem CellBentInputs.hbpw (B : CellBentInputs Y Np R' X E hK hO) : ∀ w, B.bp.Passes w := B.tail.hbpw

/-- The bent passage of the inputs is physical for the bent wire frame. -/
theorem CellBentInputs.hbp_p (B : CellBentInputs Y Np R' X E hK hO) :
    B.bp.Phys (Np.bendWirePhysFrame R' Y.xfer Y.roots C Y.conj Y.keep X E false) := B.tail.hbp_p

/-- **The supports of the copies of the centre scaled to the unit of the uncut host sum to a nonzero multiple of the
unit of the bend datum** (Lemma 15.17, `CellBentData.hs`), for bimodule copies, from the naturality of the unit of the
uncut host (`sum_centreSupp_smul_unit`). -/
theorem sum_centreSuppHost_bend {zs : N.τ} {hZ : N.G.code zs = (zWordCode Y).codeR}
    (hF : CentreCopyField Y N R' (zWordCode Y) zs hZ X)
    (hc : ∀ i, (Rn).OBimod (X.adjoinWireDatum_laws (Eb) false) (centreCopy (Eb) hK hO hF (cellBlockRoot Y X) i))
    (hNu : CellNatural Y N R' X (Eb) (CellWordCode.uOf (KW))) :
    ∃ lam : X.L.K, lam ≠ 0 ∧ ∑ i, (s₀b) i = lam • (Rb).unit := by
  have hU := obimod_zWordUnit Y N R' X (Eb) hK hO hNu
  have h := sum_centreSupp_bend Y N R' X (Eb) hK hO (zs := zs) (hZ := hZ) hF hc hU
  obtain ⟨lam, hl, hsum⟩ := h
  have hr : (Rn).conj (X.ι (KW).b_field.choose * (X.ι (zWordCode Y).b_field.choose)⁻¹) ≠ 0 :=
    (map_ne_zero _).mpr (mul_ne_zero (cellHost_b_ne Y N R' X (KW))
      (inv_ne_zero (cellHost_b_ne Y N R' X (zWordCode Y))))
  exact ⟨_, mul_ne_zero hr hl,
    (Finset.smul_sum ..).symm.trans ((congrArg ((rH) • ·) hsum).trans (smul_smul _ _ _))⟩

with_proofs_inline_all
with_proofs_inline_all
set_option maxHeartbeats 2000000 in
/-- **The data of the host of the cell from its inputs** (`cellBentDataOf`), with the code of the centre of the cell
(`zWordCode`), the supports of its copies scaled to the unit of the uncut host summing to a nonzero multiple of the
unit of the bend datum (`sum_centreSuppHost_bend`), the host word four pairs `[V^∨, V]` (`cellHostWord_eq`) and the
passages of its blocks. -/
def CellBentInputs.data (B : CellBentInputs Y Np R' X E hK hO) : CellBentData Y Np R' X E :=
  (kappr% (cellBentDataOf Y Np R' X E) hK hO B.hN B.hper B.hNe B.hNm B.hNu (zWordCode Y) B.zs B.hZ B.hF
    B.hcd B.hQs
    (sum_centreSuppHost_bend B.hF (fun i => X.unbend_obimod (Eb) false (B.hcd i).obimod_c) B.hNu) B.hcpass B.hsym
    (cellHostWord_eq Y N R' X (Eb)) B.bp B.hbp B.hbpw B.hbp_p B.tail.vsel)

/-- The block dimension of the data of the host from its inputs is that of the host of the cell. -/
theorem CellBentInputs.data_dB (B : CellBentInputs Y Np R' X E hK hO) : B.data.dB = hostDB Y := rfl

end RNatCell

end Bent

without_info_trees
open scoped RNatCell.Notation.NpD

without_info_trees
open scoped Notation.ND

without_info_trees
set_option hygiene false in
local notation "EJ" => H.refinedExtended HL LR

without_info_trees
set_option hygiene false in
local notation "hδJ" => (NpD).refinedReadersActual cell.xfer cell.roots C cell.conj cell.keep R' X
  (J R').1.toOpenedCompReaders hmem ((J R').2.1 X) (RNatCell.cellPlacement_jActualAdj cell _ L _) hHA

without_info_trees
open scoped RNatCell.Notation.hcJ

with_proofs_inline_all
with_proofs_inline_all
set_option maxHeartbeats 400000 in
/-- **The data of the host of the cell at the cell's own codes, at every record frame, with the projection rule and
the realized copies of the centre** (Lemmas 15.16, 15.17, 15.19 and 15.24): at every
placement of the cell's own codes with readers `J` of the comparison codes at the places of every frame, of the rank of
the block dimension of the cell, at every record frame with the readers of the action of `J` and with the column map
of the chain of the old reference, the resolution, the entries of the code of the centre and the opening of the cell
over the record field, at its minimal available root and support record, inputs of the data of the host of the cell
(`CellBentInputs`) whose data (`cellBentDataOf`) have vacua satisfying the projection rule on the wire letters for the
maps realized at the bend frame, copies of the centre realized at the bend frame with their adjoints, and premises,
with the readers and the physical vacua of the host so given, with positions and carriers at every corner. -/
def RNatBentFrameParts : Prop :=
  RNatBentAtFrames @fun _ _ _ _ _ C _ _ _ _ _ _ _ cell Lc L J _ _ Cd _ R' X hmem H HL LR _ _ _ _ _ hK hO _ _ _ _
      hsupp =>
  ∃ B : RNatCell.CellBentInputs cell (NpD) R' X (EJ) hK hO,
    ∃ hw : B.data.cw.vacua.ProjRuleOn B.data.fl.wire (fun {_} f =>
        ((NpD).bendWireFramePlacement R' cell.xfer cell.roots C cell.conj cell.keep X (EJ) false).ORealized R'.ι
          (X.bendWireDatum_laws (EJ) false) f),
    ∃ hc₀ : ∀ i,
        ((NpD).bendWireFramePlacement R' cell.xfer cell.roots C cell.conj cell.keep X (EJ) false).URealized R'.ι
          (X.bendWireDatum_laws (EJ) false) (B.data.c₀ i) ∧
        ((NpD).bendWireFramePlacement R' cell.xfer cell.roots C cell.conj cell.keep X (EJ) false).URealized R'.ι
          (X.bendWireDatum_laws (EJ) false) (RecordDatum.oadj (X.bendWireDatum_laws (EJ) false) (B.data.c₀ i)),
      ∃ rd : ∀ j t, R'.toMergedFrameFull.ReadImg (((EJ).rs j).w.get t) ((EJ).img j t),
      ∃ hδ : ((NpD).familyRanges cell.xfer cell.roots C cell.conj cell.keep).FusedReadersActual Cd R' X (EJ) rd,
      ∃ hc : FusedSlotCountsAt B.data.dB X (EJ),
      ∃ hrdV : B.data.cw.vacua.Readers B.data.rdW,
      ∃ hPV : B.data.cw.vacua.PhysVacua B.data.pfb,
      (B.data.premises rd hδ hsupp hrdV hPV hc).CornerParts

set_option maxHeartbeats 3000000 in
/-- **The data of the host of the cell from its parts at every record frame** (Lemmas 15.16 and 15.17): the readers
of the slot pieces from the projection rule (`CellBentData.readers`) and the physical vacua from the realized copies of
the centre (`CellBentData.physVacua`). -/
theorem rnatBentCellData_of_frameParts (h : RNatBentFrameParts) : RNatBentCellData := by
  intro q P Rp D s C hs finite roots pair _ _ S cell Lc L J hLc hN Cd k' R' X hmem H HL LR hHA hcnt hHZ hHZc hrank hK hO
    hR hE hD hav hsupp
  exact (h C hs finite roots pair S cell Lc L J hLc hN R' X hmem H HL LR hHA hcnt hHZ hHZc hrank hK hO hR hE
    hD hav hsupp).elim fun B hB =>
    hB.elim fun hw hB => hB.elim fun _ hB => hB.elim fun rd hB => hB.elim fun hδ hB => hB.elim fun hc hB =>
    hB.elim fun hr hB => hB.elim fun hv hP => kex% rd hδ B.data hr hv hc hP hw

with_proofs_inline_all
with_proofs_inline_all
set_option maxHeartbeats 400000 in
/-- **The frame parts of the data of the host of the cell with the member laws**
(Lemmas 15.16, 15.17, 15.19 and 15.24): as `RNatBentFrameParts`, with a relation of class corners below the
corners satisfying the member laws, passing the vacua, the readers and their mates, closed, covering the top labels and
orthogonal, and the positions and carriers with types at the class corners. -/
def RNatBentFramePartsMem : Prop :=
  RNatBentAtFrames @fun _ _ _ _ _ C _ _ _ _ _ _ _ cell Lc L J _ _ Cd _ R' X hmem H HL LR _ _ _ _ _ hK hO _ _ _ _
      hsupp =>
  ∃ B : RNatCell.CellBentInputs cell (NpD) R' X (EJ) hK hO,
    ∃ hw : B.data.cw.vacua.ProjRuleOn B.data.fl.wire (fun {_} f =>
        ((NpD).bendWireFramePlacement R' cell.xfer cell.roots C cell.conj cell.keep X (EJ) false).ORealized R'.ι
          (X.bendWireDatum_laws (EJ) false) f),
    ∃ hc₀ : ∀ i,
        ((NpD).bendWireFramePlacement R' cell.xfer cell.roots C cell.conj cell.keep X (EJ) false).URealized R'.ι
          (X.bendWireDatum_laws (EJ) false) (B.data.c₀ i) ∧
        ((NpD).bendWireFramePlacement R' cell.xfer cell.roots C cell.conj cell.keep X (EJ) false).URealized R'.ι
          (X.bendWireDatum_laws (EJ) false) (RecordDatum.oadj (X.bendWireDatum_laws (EJ) false) (B.data.c₀ i)),
      ∃ rd : ∀ j t, R'.toMergedFrameFull.ReadImg (((EJ).rs j).w.get t) ((EJ).img j t),
      ∃ hδ : ((NpD).familyRanges cell.xfer cell.roots C cell.conj cell.keep).FusedReadersActual Cd R' X (EJ) rd,
      ∃ hc : FusedSlotCountsAt B.data.dB X (EJ),
      ∃ hrdV : B.data.cw.vacua.Readers B.data.rdW,
      ∃ hPV : B.data.cw.vacua.PhysVacua B.data.pfb,
      ∃ Mb : _ → _ → Prop, RNatCell.MemberLaws R' X (EJ) Mb ∧
        (B.data.premises rd hδ hsupp hrdV hPV hc).MemberVacua Mb ∧
        (B.data.premises rd hδ hsupp hrdV hPV hc).ClassMates Mb ∧
        (B.data.premises rd hδ hsupp hrdV hPV hc).ClassReaders Mb ∧
        (B.data.premises rd hδ hsupp hrdV hPV hc).ClassClosed Mb ∧
        (B.data.premises rd hδ hsupp hrdV hPV hc).MemberCover Mb ∧
        (B.data.premises rd hδ hsupp hrdV hPV hc).MemberCoverRoot Mb ∧
        (B.data.premises rd hδ hsupp hrdV hPV hc).ClassOrth Mb ∧
        (B.data.premises rd hδ hsupp hrdV hPV hc).ClassScalar Mb ∧
        (B.data.premises rd hδ hsupp hrdV hPV hc).CornerPartsMem Mb ∧
        RNatCell.ConjLiftForm (Y := cell) (cell.realizeWire B.data.u)

set_option maxHeartbeats 3000000 in
/-- **The data of the host of the cell with the member laws from its parts at every record frame**
(Lemmas 15.16 and 15.17): as `rnatBentCellData_of_frameParts`. -/
theorem rnatBentCellDataMem_of_frameParts (h : RNatBentFramePartsMem) : RNatBentCellDataMem := by
  intro q P Rp D s C hs finite roots pair _ _ S cell Lc L J hLc hN Cd k' R' X hmem H HL LR hHA hcnt hHZ hHZc hrank hK hO
    hR hE hD hav hsupp
  exact (h C hs finite roots pair S cell Lc L J hLc hN R' X hmem H HL LR hHA hcnt hHZ hHZc hrank hK hO hR hE
    hD hav hsupp).elim fun B hB =>
    hB.elim fun hw hB => hB.elim fun hc₀ hB => hB.elim fun rd hB => hB.elim fun hδ hB => hB.elim fun hc hB =>
    hB.elim fun hr hB => hB.elim fun hv hB => hB.elim fun Mb hP =>
      kex% rd hδ B.data hr hv hc Mb hP.1 hP.2.1 hP.2.2.1 hP.2.2.2.1 hP.2.2.2.2.1 hP.2.2.2.2.2.1
        hP.2.2.2.2.2.2.1 hP.2.2.2.2.2.2.2.1 hP.2.2.2.2.2.2.2.2.1
        hP.2.2.2.2.2.2.2.2.2.1 hw hP.2.2.2.2.2.2.2.2.2.2 hc₀

/-- **The cell premises at every placement from the data of the host of the cell** (Lemma 15.17). -/
theorem rnatBentCells_of_cellData (h : RNatBentCellData) : RNatBentCells :=
  rnatBentCells_of_own (rnatBentCellsOwn_of_data h)

end SymPlGH.Evaluation.Odd.Record
