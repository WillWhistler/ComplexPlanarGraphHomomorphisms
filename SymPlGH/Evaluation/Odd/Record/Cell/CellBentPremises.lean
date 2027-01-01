module

public import SymPlGH.Evaluation.Odd.Record.EntryBentOwn
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireCorner
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedCountsUniform
public import SymPlGH.Evaluation.Odd.Record.Bent.BentWireSource
public import SymPlGH.Evaluation.Odd.Record.Wire.WireCellRepeatCut
public import SymPlGH.Evaluation.Odd.Record.Wire.WireCellAtomCover
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentCupCap
public import SymPlGH.Evaluation.Odd.Record.LegsX.FusedCoordsSys
public import SymPlGH.Evaluation.Odd.Record.HeadsAtOpenedReads
public import SymPlGH.Evaluation.Odd.Record.CouponsHostLaws
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.OwnCodesDiag
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation

/-!
# The cell premises at the bend datum from the host of the cell (Section 15)

Lemmas 15.16, 15.17, 15.19 and 15.24.

At a record frame, the host of the cell at the bend datum with the wire of the shore `false` with its one incidence,
the unit (`cellWireCell`, `cellWireCellUnit_laws`), gives the cell premises of the route (`BentCellPremises`) from the
data of the host (`CellBentData`):

* the letters are read on their words of wire letters (`cellWireFusedLetters`); every letter other than the wire letters
  on a fused pair word (`ResolvedChargedData.wireFl_of_not_wire`), and the readings are realized at the bend frame
  (`FrobNewCodes.Placement.bendWire_realized_wireφ`);
* the host word is `[wire, wireDual]` four times, the word of wire letters of the fused letter of the right shore
  repeated, so every atom of the scalars passing the embedded letters passes every vacuum on its projection
  (`RecordDatum.WireCell.ocut_e_eq_rcut_of_isAtom`);
* the supports of the copies of the centre sum to a nonzero multiple of the unit, so every atom of the scalars lies
  below the incidence of a diagonal type of the base pair (`CellBentData.exists_type_below_atom`);
* the dimension counts of the readers of the slots with the block dimension `d_B` (`FusedSlotCountsAt`), at the
  cell's own codes those of the action of `J` (`FusedSlotCounts`).

`CellBentData.premises` gives the premises from the readers and the physical vacua of the host; at the cell's own codes
with readers of the rank of the block dimension of the cell, data of the host with the positions and carriers at every
corner and the projection rule on the wire letters (`RNatBentCellData`) give `RNatBentCellsOwn`
(`rnatBentCellsOwn_of_data`). The host passes the cups and caps of every letter (`cellWirePass₀_hcup`,
`cellWirePass₀_hcap`) from the snake identities (`adjoinWireDatum_snake`) and the pivotal bend of the wire
(`cellWireLetter_pivot`).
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
open ComplexRecordData (carriedFibre)
open SymPlGH.Evaluation.Odd.Fine (corner_one one_mem_refAlg')

/-! ### The words of wire letters of the letters other than the wire letters -/

namespace ResolvedChargedData

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {Cd : F.Coords} {k : ℕ}
  (R : Cd.FrameResolution k) {V W : ℕ → F.Carrier (Fin qP)} {letterSort : Fin (2 * period) → σ}
  {pts : ∀ c, SortPoints R.toSlotFrame (letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin qP)}
  (X : ResolvedChargedData D period R.toSlotFrame (R.carrierLetters (frobChargedCarrier period V W)) letterSort
    (pointReaders R.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)

/-- **Every letter of the wire datum other than the wire letters is read on a fused pair word**: `[wire, wireDual]`
or `[wireDual, wire]`. -/
theorem wireFl_of_not_wire (c : Fin (X.adjoinWireDatum E false).letters) (hc : ¬ X.WireLetter R E c) :
    X.wireFl R E c = [RecordDatum.wire, RecordDatum.wireDual] ∨
      X.wireFl R E c = [RecordDatum.wireDual, RecordDatum.wire] := by
  revert hc
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun b => Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => l.elim0) j) b)
    i) c
  · exact fun hc => absurd (Or.inl rfl) hc
  · exact fun hc => absurd (Or.inr rfl) hc
  · exact fun _ => by first | exact Or.inl rfl | exact Or.inr rfl
  · exact fun _ => by first | exact Or.inl rfl | exact Or.inr rfl

/-- **The snake identities of the fused datum with the wire of the shore `false`**: those of the fused datum and of
the wire. -/
theorem adjoinWireDatum_snake : (X.adjoinWireDatum E false).Snake :=
  RecordDatum.adjoinWire_snake (X.fused_snakeSys E.srt E.rs E.readerL) (X.fusedWire_lawsSys E.srt E.rs E.readerL false)

/-- **The pivotal bend of the wire at the letters of the cell**: the adjoint of the cup of `W` is the cap of `Wᵛ`. -/
theorem cellWireLetter_pivot :
    RecordDatum.oadj (X.adjoinWireDatum_laws E false)
        (RecordDatum.ocup (X.adjoinWireDatum_laws E false) (X.cellWireLetter R E false)) =
      RecordDatum.ocap (X.adjoinWireDatum_laws E false) (X.cellWireLetter R E true) :=
  X.fusedWire_pivotVSys E.srt E.rs E.readerL E.readerLaws false

end ResolvedChargedData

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


open scoped Notation.Eb Notation.Rb_2 Notation.lawsb_2 Notation.Ib Notation.Wb Notation.rdW Notation.PFB Notation.Cfc
  Notation.srcD Notation.LObjY Notation.AlphY Notation.hW_eH_etc

set_option maxHeartbeats 1100000 in
include Np in
/-- **The data of the host of the cell at a record frame** (Lemmas 15.16 and 15.17): a code of the cell on a word
with passages through the letters, the source read in the record field,
the realized host natural, the slot orbit of the base pair with the labelled copies of the centre, their copy cuts and
supports summing to a nonzero multiple of the unit, the block dimension and its square root; the laws of the crossings,
the centre at the base pair, the passage of the centre copies and of the crossings through the wire letters; the host
word four pairs `[V^∨, V]`; lawful passages and actions of its two blocks on the letters, realized physically at the
bend frame; a nonzero scale of the contractions; the actual coactions of the support readers at the two wire letters. -/
structure CellBentData where
  /-- The word of the code. -/
  {U : Alpha.AWords (LObjY)}
  {e : U ⟶ U}
  {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Alpha.AWords (LObjY)) ⟶ U}
  /-- The code of the cell on the word. -/
  K : CellWordCode Y U e mu u
  {Pi : Alpha.aread (AlphY).obj U ⟶ Alpha.aread (AlphY).obj U}
  /-- The passages of the word through the letters. -/
  Pp : LetterPasses (AlphY) U e.hom Pi mu.hom u.hom
  /-- The source in the record field. -/
  UL : Matrix (Fin q) (Fin q) X.L.K
  hK : MatOverL X.L (Cfc).K
  hO : MatOverL X.L Y.O.res.ι
  hN : ∀ b, CellNatural Y N R' X (Eb) (cellPassMap Y Pp b)
  hper : 1 < period
  h₁ : FrobCodeFamily.Carrier.Hom (N.V' 1) (N.W' 1) (srcD)
  h₂ : FrobCodeFamily.Carrier.Hom (N.V' (period - 1)) (N.W' (period - 1)) ((srcD).map star)
  hU : (srcD)ᴴ * (srcD) = 1 ∧ (srcD) * (srcD)ᴴ = 1
  hUL : ∀ i j, X.L.complexEmbedding (UL i j) = (srcD) i j
  hNe : CellNatural Y N R' X (Eb) e
  hNm : CellNatural Y N R' X (Eb) mu
  hNu : CellNatural Y N R' X (Eb) u
  /-- The slot orbit of the base pair. -/
  O : RecordDatum.SlotOrbit (Rb)
  {ι : Type}
  [hι : Fintype ι]
  A : RecordDatum.LabelAction (Rb) ι
  /-- The labelled copies of the centre and their supports. -/
  c₀ : ι → (Rb).OMap [] (hW)
  s₀ : ι → (Rb).Reg → X.L.K
  /-- The block dimension and its square root. -/
  dB : ℕ
  root : X.L.K
  hcd : ∀ i, RecordDatum.CopyCutData (lawsb) (eH) (mH) (uH) (X₀) dB (c₀ i) (s₀ i)
  hQs : ∀ i, RecordDatum.ocut (Rb) (s₀ i) (RecordDatum.copyCutO (lawsb) (mH) (c₀ i)) =
    RecordDatum.copyCutO (lawsb) (mH) (c₀ i)
  root_spec : X.L.complexEmbedding root = ((Real.sqrt (dB : ℝ) : ℝ) : ℂ)
  hstabm : ∀ k, O.act k O.base = O.base → RecordDatum.otwist (lawsb) k (mH) = mH
  hstabc : ∀ k, O.act k O.base = O.base → ∀ j, RecordDatum.otwist (lawsb) k (c₀ j) = c₀ (A.act k j)
  hstabs : ∀ k, O.act k O.base = O.base → ∀ j, (Rb).slotAction k *ᵥ s₀ j = s₀ (A.act k j)
  hs : ∃ lam : X.L.K, lam ≠ 0 ∧ ∑ i, s₀ i = lam • (Rb).unit
  hne : hW ≠ []
  hb : 0 < dB
  hB : (dB : ℂ) ≠ 0
  hcross : (CUV).CrossLaws
  hca₀ : (RecordDatum.wordDagger (lawsb)).adjoint (sepMorW (RecordDatum.wordDagger (lawsb))
      (RecordDatum.wordRd (lawsb) (mH)) (RecordDatum.wordRd (lawsb) (uH)) (RecordDatum.wordRd (lawsb) (X₀))) =
    sepMorW (RecordDatum.wordDagger (lawsb)) (RecordDatum.wordRd (lawsb) (mH)) (RecordDatum.wordRd (lawsb) (uH))
      (RecordDatum.wordRd (lawsb) (X₀))
  hcc₀ : (RecordDatum.wordDagger (lawsb)).adjoint (RecordDatum.wordRd (lawsb) (mH)) ≫
      ((⟨hW⟩ : RecordDatum.WordCat (lawsb)) ◁ sepMorW (RecordDatum.wordDagger (lawsb))
        (RecordDatum.wordRd (lawsb) (mH)) (RecordDatum.wordRd (lawsb) (uH)) (RecordDatum.wordRd (lawsb) (X₀))) ≫
      RecordDatum.wordRd (lawsb) (mH) = (((dB : ℝ) : ℂ))⁻¹ • RecordDatum.wordRd (lawsb) (eH)
  hcpass : ∀ c, CellWireLetters N R' X (Eb) c → ∀ i, RecordDatum.ocomp (lawsb) (p₀ c)
      (RecordDatum.otensor (lawsb) (c₀ i) (RecordDatum.oid (lawsb) [c])) =
    RecordDatum.otensor (lawsb) (RecordDatum.oid (lawsb) [c]) (c₀ i)
  hbraid : ∀ c, CellWireLetters N R' X (Eb) c → ∀ v w, ((CUV).rX v w ▷ (wL)) ≫
      ((α_ ((CUV).rH w) ((CUV).rH v) (wL)).hom ≫ ((CUV).rH w ◁ (CUV).rP v c) ≫
        (α_ ((CUV).rH w) (wL) ((CUV).rH v)).inv ≫ ((CUV).rP w c ▷ (CUV).rH v) ≫
          (α_ (wL) ((CUV).rH w) ((CUV).rH v)).hom) =
    ((α_ ((CUV).rH v) ((CUV).rH w) (wL)).hom ≫ ((CUV).rH v ◁ (CUV).rP w c) ≫
      (α_ ((CUV).rH v) (wL) ((CUV).rH w)).inv ≫ ((CUV).rP v c ▷ (CUV).rH w) ≫
        (α_ (wL) ((CUV).rH v) ((CUV).rH w)).hom) ≫ ((wL) ◁ (CUV).rX v w)
  /-- The host word is four pairs `[V^∨, V]`. -/
  hH : hW = (List.replicate 4 [RecordDatum.wireDual, RecordDatum.wire]).flatten
  /-- The passages of the two blocks of the host through the wire letters. -/
  bp : (CUV).BlockLetterActs (RecordDatum.wireDual (R := X.fusedDatum (Eb)) : Fin (Rb).letters)
  hbp : bp.Obimod
  hbpw : ∀ w, bp.Passes w
  hbp_p : bp.Phys (PFB)
  /-- The scale of the contractions of the turned pair actions. -/
  ξ : X.L.K
  hξ : ξ ≠ 0
  /-- The coactions of the support readers at the two wire letters are actual. -/
  hwire : ∀ d : Degree period,
    d = ExpansionTable.pairDegV period false ∨ d = -ExpansionTable.pairDegV period false →
    (Np.familyRanges Y.xfer Y.roots C Y.conj Y.keep).LetterCoactionActual
      (N.letterSort (Charged.chargeOf period (Charged.dletter period false d))) (Charged.dletter period false d)
      (S.rd (Charged.chargeOf period (Charged.dletter period false d))).proj
  /-- The vacuum of each piece at each atom: the place pair of the cut of its slot piece. -/
  vsel : ((Rb).Reg → X.L.K) → Fin (Ib).datum.slotMatePieces → O.V

attribute [instance] CellBentData.hι

variable {Y Np R' X E}

open scoped Notation.CuI

include Np in
/-- **The laws of the host of the cell from its data.** -/
theorem CellBentData.laws (I : CellBentData Y Np R' X E) : (CuI).Laws :=
  cellWireCellUnit_laws Y N R' X (Eb) I.hK I.hO I.K I.Pp I.UL I.hN I.hper I.h₁ I.h₂ I.hU I.hUL I.hNe I.hNm I.hNu I.O
    I.A I.c₀ I.s₀ I.dB I.root I.hcd I.hQs I.root_spec I.hstabm I.hstabc I.hstabs I.hne I.hb I.hcross I.hca₀ I.hcc₀
    I.hcpass I.hbraid
    (fun c => (X.bendWire_cupLaw_iff (Eb) false _ _ c).2
      (cellWirePass₀_hcup Y N R' X (Eb) I.hK I.hO I.K I.Pp I.UL I.hN I.hper I.h₁ I.h₂ I.hU I.hUL I.hNe
        (X.adjoinWireDatum_snake R' (Eb)) (X.cellWireLetter_pivot R' (Eb)) c))
    (fun c => (X.bendWire_capLaw_iff (Eb) false _ _ c).2
      (cellWirePass₀_hcap Y N R' X (Eb) I.hK I.hO I.K I.Pp I.UL I.hN I.hper I.h₁ I.h₂ I.hU I.hUL I.hNe
        (X.adjoinWireDatum_snake R' (Eb)) (X.cellWireLetter_pivot R' (Eb)) c))

include Np in
/-- **The letters of the bent datum read on words of wire letters at the host of the cell.** -/
def CellBentData.fl (I : CellBentData Y Np R' X E) : (CuI).vacua.FusedLetters :=
  cellWireFusedLetters Y N R' X (Eb) I.hK I.hO I.K I.Pp I.UL I.hN I.hper I.h₁ I.h₂ I.hU I.hUL I.hNe I.hNm I.hNu I.O
    I.A I.c₀ I.s₀ Unit (Rb).unitIncZ I.dB I.root (Rb).unitSlotInc ⊤ I.hcd I.hQs (RecordDatum.unitIncZ_central (lawsb))
    (RecordDatum.unitIncZ_star (lawsb)) (RecordDatum.unitIncZ_idem (lawsb)) (RecordDatum.unitIncZ_letter (lawsb))
    I.root_spec I.hstabm I.hstabc I.hstabs (RecordDatum.slotAction_unitIncZ (lawsb) ⊤)
    (RecordDatum.unitSlotInc_surj (R := Rb) ⊤)

include Np in
/-- **The host of the cell from its data.** -/
abbrev CellBentData.cw (I : CellBentData Y Np R' X E) : RecordDatum.WireCell (lawsb) := CuI

include Np in
/-- **Every atom of the scalars lies below the incidence of a diagonal type of the base pair** (Section 15): the
supports of the copies of the centre sum to a nonzero multiple of the unit at the base, hence at every position. -/
theorem CellBentData.exists_type_below_atom (I : CellBentData Y Np R' X E) {c : (Rb).Reg → X.L.K}
    (hc : ((RecordDatum.WireCell.lifts (CuI)).scalarLetterAlgebra (RecordDatum.WireCell.lifts_laws I.laws)
      (Set.range RecordDatum.wemb)).IsAtom c) :
    ∃ t, (Rb).prod c ((RecordDatum.WireCell.lifts (CuI)).inc t) = c := by
  obtain ⟨lam, hlam, hsum⟩ := I.hs
  obtain ⟨i, -, hi⟩ := RecordDatum.RecordVacua.exists_type_below_atom_of_sum (X := (CuI).vacua)
    (RecordDatum.WireCell.lifts_laws I.laws) hc I.O.base (@Finset.univ _ I.hι) hlam
    (RecordDatum.SlotOrbit.sum_suppAt_eq_smul_unit (laws := lawsb) I.O I.A hsum I.O.base) ()
    ((Rb).prod_unit_right' (lawsb) c)
  exact ⟨⟨I.O.base, i, i, ()⟩, hi⟩

include Np in
/-- The readers of the slot pieces of the bent datum, at the host of the cell. -/
abbrev CellBentData.rdW (_I : CellBentData Y Np R' X E) := rdW

include Np in
/-- The physical frame of the bend datum, at the host of the cell. -/
abbrev CellBentData.pfb (_I : CellBentData Y Np R' X E) := PFB

include Np in
/-- **The host word repeats the word of wire letters of the fused letter of the right shore.** -/
theorem CellBentData.host_eq (I : CellBentData Y Np R' X E) :
    (CuI).host =
      (List.replicate 4 (I.fl.fl (RecordDatum.wemb (R := X.fusedSys (Eb).srt (Eb).rs (Eb).readerL) (1 : Fin
          2)))).flatten :=
  I.hH

set_option maxHeartbeats 600000 in
include Np in
/-- **The types of the selected pieces of the host of the cell** (Lemma 15.17): for every atom of the scalars passing
the embedded letters read as `1` and every slot piece whose reader the atom does not cut to zero, a type at the vacuum
of the piece below the atom whose cut units act as the identity on the piece (`PieceUnitLaws`). -/
def CellBentData.PieceTypes (I : CellBentData Y Np R' X E) : Prop :=
  ∀ {c₀ : (Rb).Reg → X.L.K},
    ((RecordDatum.WireCell.lifts (CuI)).scalarLetterAlgebra (RecordDatum.WireCell.lifts_laws I.laws)
      (Set.range RecordDatum.wemb)).IsAtom c₀ →
    ∑ i, (Rb).reading i * c₀ i = 1 → ∀ a, RecordDatum.ocut (Rb) c₀ (I.rdW a) ≠ 0 → ∃ t : (CuI).vacua.WT,
      t.1 = I.vsel c₀ a ∧ (Rb).prod c₀ ((CuI).vacua.wholeLifts.inc t) = c₀ ∧
        PieceUnitLaws Np R' X E (CuI) I.fl I.hH I.bp I.ξ
          (fun _ => X.wireFl_of_not_wire R' (Eb) _ (RecordDatum.not_wire_wemb _)) c₀ a t

include Np in
/-- **The cell premises of the route at the bend datum from the data of the host of the cell**
(Section 13 and Lemmas 15.16, 15.17 and 15.18), its vacua passing the readers of the slot pieces and
realized physically, when the readers of
the fused letters have the dimension counts of the block dimension of the host. -/
def CellBentData.premises (I : CellBentData Y Np R' X E) (hX : X.SupportRecord pair)
    (hrdV : I.cw.vacua.Readers I.rdW) (hPV : I.cw.vacua.PhysVacua I.pfb)
    (hcounts : FusedSlotCountsAt I.dB X E) :
    BentCellPremises Y Np R' X E where
  Cw := by kernel_exact (CuI)
  hC := by kernel_exact (I.laws)
  hslot := rfl
  Fl := by kernel_exact (I.fl)
  hH := by kernel_exact (I.hH)
  bp := by kernel_exact (I.bp)
  hbp := by kernel_exact (I.hbp)
  hbpw := by kernel_exact (I.hbpw)
  hbp_p := by kernel_exact (I.hbp_p)
  ξ := by kernel_exact (I.ξ)
  hξ := by kernel_exact (I.hξ)
  hFl := by kernel_exact (X.wireFl_of_not_wire R' (Eb))
  hreal := by kernel_exact (Np.bendWire_realized_wireφ R' Y.xfer Y.roots C Y.conj Y.keep X E rd hδ hX I.hwire I.hUL)
  Y := by kernel_exact (RecordDatum.WireCell.vacuaOf (lawsb) I.laws)
  hY := by kernel_exact (RecordDatum.WireCell.vacuaOf_laws (lawsb) I.laws)
  hrdV := by kernel_exact (hrdV)
  hPV := by kernel_exact (hPV)
  hcV := by kernel_exact (fun (c₀ : (Rb).Reg → X.L.K) (hc : ((RecordDatum.WireCell.lifts (CuI)).scalarLetterAlgebra
      (RecordDatum.WireCell.lifts_laws I.laws) (Set.range RecordDatum.wemb)).IsAtom c₀) v =>
    RecordDatum.WireCell.ocut_e_eq_rcut_of_isAtom (CuI) I.fl
      ((RecordDatum.WireCell.lifts (CuI)).scalarLetterAlgebra (RecordDatum.WireCell.lifts_laws I.laws)
        (Set.range RecordDatum.wemb)) ⟨(1 : Fin 2), rfl⟩ 4 I.host_eq hc v)
  below := by kernel_exact (fun (c : (Rb).Reg → X.L.K) (hc : ((RecordDatum.WireCell.lifts (CuI)).scalarLetterAlgebra
      (RecordDatum.WireCell.lifts_laws I.laws) (Set.range RecordDatum.wemb)).IsAtom c) => I.exists_type_below_atom hc)
  hcounts := by kernel_exact (hcounts)
  vsel := by kernel_exact (I.vsel)

/-- **The vacua of the host of the cell pass every central element passing the embedded letters on their
projections** (Section 15): the host word repeats the word of wire letters of the fused letter of the right shore. -/
theorem CellBentData.ocut_e_eq_rcut (I : CellBentData Y Np R' X E) {z : (Rb).Reg → X.L.K}
    (hz : (Rb).LetterCentralOn (lawsb) (Set.range RecordDatum.wemb) z) (v : (CuI).V) :
    RecordDatum.ocut (Rb) z ((CuI).e v) = RecordDatum.rcut (lawsb) z ((CuI).e v) :=
  RecordDatum.WireCell.ocut_e_eq_rcut_replicate (CuI) I.fl hz ⟨(1 : Fin 2), rfl⟩ 4 I.host_eq v

include Np in
/-- **The host of the cell from its data has the form of the host of the cell** (Lemmas 15.16 and 15.17), at the code,
the passages, the source, the slot orbit, the copies of the centre and their supports of the data. -/
theorem CellBentData.hostCellForm (I : CellBentData Y Np R' X E) (hu : ConjLiftForm (Y := Y) (Y.realizeWire I.u))
    (hc₀ : ∀ i, (Np.bendWireFramePlacement R' Y.xfer Y.roots C Y.conj Y.keep X E false).URealized R'.ι
        (X.bendWireDatum_laws E false) (I.c₀ i) ∧
      (Np.bendWireFramePlacement R' Y.xfer Y.roots C Y.conj Y.keep X E false).URealized R'.ι
        (X.bendWireDatum_laws E false) (RecordDatum.oadj (X.bendWireDatum_laws E false) (I.c₀ i))) :
    HostCellForm Y N Np R' X E I.cw :=
  ⟨_, _, _, _, I.K, _, I.Pp, I.UL, I.hK, I.hO, I.hN, I.hper, I.h₁, I.h₂, I.hU, I.hUL, I.hNe, I.hNm, I.hNu, I.O, _,
    I.hι, I.A, I.c₀, I.s₀, I.dB, I.root, I.hcd, I.hQs, I.root_spec, I.hstabm, I.hstabc, I.hstabs, rfl, hu, hc₀⟩

end RNatCell

end Bent

open scoped RNatCell.Notation.NpD Notation.ND

set_option hygiene false in
local notation "EJ" => H.refinedExtended HL LR

set_option hygiene false in
local notation "hδJ" => (NpD).refinedReadersActual cell.xfer cell.roots C cell.conj cell.keep R' X
  (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)
  (RNatCell.cellPlacement_jActualAdj cell (cellCodes cell Lc) L (J R').1.toOpenedCompReaders) hHA

open scoped RNatCell.Notation.hcJ

/-- **A statement at every record frame of every placement of the cell's own codes** (Section 15): at
every placement of the cell's own codes with readers `J` of the comparison codes, at every record frame with the readers
of the action of `J` over whose field the frame chain, the residues and the resolution of the cell and the entries of
the code of the centre are defined, at its minimal available root and support record, the statement `Φ`. -/
def RNatBentAtFrames (Φ :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
    (C : FramedCyclicPresentation D (2 ^ s)), 1 < s → ∀ finite : C.HasFiniteRawType, D.ConjugationRoots →
    ∀ (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
    [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
    (Lc : RNatSort → LeftOpenedCode S) (L : CrossLaws (cellCodes cell Lc))
    (J : RNatCell.CellReadersActP cell (cellCodes cell Lc) L), cell.OwnCodesJ Lc →
    RNatCodes cell (NpD) →
    ∀ {Cd : (ND).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
      (X : ResolvedChargedData D (2 ^ s) R'.toSlotFrame (R'.carrierLetters (ND).charged) (ND).letterSort
        (pointReaders R'.toSlotFrame ((ND).points R') ((ND).readers R')))
      (_hmem : ∀ j (i : Fin (X.base.slots ((ResolvedChargedData.srtJ (L := L)) j))) p q,
        X.openedReaderJ (J R').1.toOpenedCompReaders j i p q ∈
          X.L.complexEmbedding.range)
      (H : (X.extendedReadersOfOpened (J R').1.toOpenedCompReaders _hmem ((J R').2.1 X)).HeadCuts)
      (HL : H.Legs) (LR : H.LegReads HL)
      (_hHA : cell.HeadsAtOpened rfl R' X
        (X.extendedReadersOfOpened (J R').1.toOpenedCompReaders _hmem ((J R').2.1 X)) H HL LR)
      (_hcnt : ((X.extendedReadersOfOpened (J R').1.toOpenedCompReaders _hmem ((J R').2.1 X)).headPieces H).CountsAt
        (cell.hostDB : X.L.K))
      (_hHZ : cell.CentreCutsTurned L H) (_hHZc : cell.CentreCutsTurnedComm L H)
      (_hrank : ∀ (t : (ND).τ) (j : Fin 2), HEq t (RNatSort.comp j) → Cd.rank (Sum.inr t) ≠ 0)
      (_hK : MatOverL X.L (FrameChain.frameChainOf S.outer (ND).G (ND).mixed Cd cell.O R').K)
      (_hO : MatOverL X.L cell.O.res.ι)
      (_hR : MatOverL X.L R'.ι) (_hE : ∀ z ∈ RNatCell.centreEntries cell Cd, z ∈ X.L.complexEmbedding.range)
      (_hD : cell.OwnDiagIn Lc Cd X.L),
      ComplexRecordData.MinimalAvailableProj (C := X.complexData)
        (((NpD).familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R') X.h →
      ∀ _hsupp : X.SupportRecord pair, Prop) :
    Prop :=
  ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
  (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType) (roots : D.ConjugationRoots)
  (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
  [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
  (Lc : RNatSort → LeftOpenedCode S) (L : CrossLaws (cellCodes cell Lc))
  (J : RNatCell.CellReadersActP cell (cellCodes cell Lc) L) (hLc : cell.OwnCodesJ Lc) (hN : RNatCodes cell (NpD))
  {Cd : (ND).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
    (X : ResolvedChargedData D (2 ^ s) R'.toSlotFrame (R'.carrierLetters (ND).charged) (ND).letterSort
      (pointReaders R'.toSlotFrame ((ND).points R') ((ND).readers R')))
    (hmem : ∀ j (i : Fin (X.base.slots ((ResolvedChargedData.srtJ (L := L)) j))) p q,
      X.openedReaderJ (J R').1.toOpenedCompReaders j i p q ∈
        X.L.complexEmbedding.range)
    (H : (X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)).HeadCuts)
    (HL : H.Legs) (LR : H.LegReads HL)
    (hHA : cell.HeadsAtOpened rfl R' X
      (X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)) H HL LR)
    (hcnt : ((X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)).headPieces H).CountsAt
      (cell.hostDB : X.L.K))
    (hHZ : cell.CentreCutsTurned L H) (hHZc : cell.CentreCutsTurnedComm L H)
    (hrank : ∀ (t : (ND).τ) (j : Fin 2), HEq t (RNatSort.comp j) → Cd.rank (Sum.inr t) ≠ 0)
    (hK : MatOverL X.L (FrameChain.frameChainOf S.outer (ND).G (ND).mixed Cd cell.O R').K)
    (hO : MatOverL X.L cell.O.res.ι)
    (hR : MatOverL X.L R'.ι) (hE : ∀ z ∈ RNatCell.centreEntries cell Cd, z ∈ X.L.complexEmbedding.range)
    (hD : cell.OwnDiagIn Lc Cd X.L)
    (hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
      (((NpD).familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R') X.h)
    (hsupp : X.SupportRecord pair),
  Φ C hs finite roots pair S cell Lc L J hLc hN R' X hmem H HL LR hHA hcnt hHZ hHZc hrank hK hO hR hE hD hav hsupp

set_option maxHeartbeats 400000 in
/-- **The data of the host of the cell at the cell's own codes** (Lemmas 15.16, 15.17, 15.19 and 15.24): at every
placement of the cell's own codes with readers `J` of the comparison codes at the places of every frame, of the rank
of the block dimension of the cell, at every record frame with the readers of the action of `J` over whose field the
frame chain, the residues and the resolution of the cell and the entries of the code of the centre are defined, at its
minimal available root and support record, data of the host of the cell with the block dimension of the cell, readers
and physical vacua of its host, whose premises have positions and carriers at every corner and whose vacua satisfy the
projection rule on the wire letters for the maps realized at the bend frame. -/
def RNatBentCellData : Prop :=
  RNatBentAtFrames @fun _ _ _ _ _ C _ _ _ _ _ _ _ cell Lc L J _ _ Cd _ R' X hmem H HL LR _ _ _ _ _ _ _ _ _ _ _ hsupp =>
    ∃ rd : ∀ j t, R'.toMergedFrameFull.ReadImg (((EJ).rs j).w.get t) ((EJ).img j t),
    ∃ hδ : ((NpD).familyRanges cell.xfer cell.roots C cell.conj cell.keep).FusedReadersActual Cd R' X (EJ) rd,
    ∃ I : RNatCell.CellBentData cell (NpD) R' X (EJ),
      ∃ hrdV : I.cw.vacua.Readers I.rdW, ∃ hPV : I.cw.vacua.PhysVacua I.pfb,
        ∃ hc : FusedSlotCountsAt I.dB X (EJ),
        (I.premises rd hδ hsupp hrdV hPV hc).CornerParts ∧
        (I.premises rd hδ hsupp hrdV hPV hc).Cw.vacua.ProjRuleOn
          (I.premises rd hδ hsupp hrdV hPV hc).Fl.wire (fun {_} f =>
          ((NpD).bendAdjoinFramePlacement R' cell.xfer cell.roots C cell.conj cell.keep X (EJ) false).ORealized R'.ι
            (RecordDatum.adjoinWire_laws (X.fusedInputsSys (EJ).srt (EJ).rs (EJ).readerL (EJ).readerLaws).laws
              (RecordDatum.WireLetters.Laws.toBend (X.fused_dual_dualSys (EJ).srt (EJ).rs (EJ).readerL)
                (X.fusedWire_lawsSys (EJ).srt (EJ).rs (EJ).readerL false))) f)

/-- **The cell premises at the cell's own codes from the data of the host of the cell** (Section 15):
`RNatBentCellsOwn` from `RNatBentCellData`. -/
theorem rnatBentCellsOwn_of_data (h : RNatBentCellData) : RNatBentCellsOwn := by
  intro q P Rp D s C hs finite roots pair _ _ S cell Lc L J hLc hN Cd k' R' X hmem H HL LR hHA hcnt hHZ hHZc hrank hK hO
    hR hE hD hav hsupp
  obtain ⟨_, _, _, _, _, _, hP, hw⟩ := h C hs finite roots pair S cell Lc L J
    (neZero_transport (fun i => @RNatCell.OwnCodesJ q P Rp D (2 ^ s) i pair S C finite _ _ cell Lc) _ _ hLc)
    hN R' X hmem H HL LR hHA hcnt hHZ hHZc hrank hK hO hR hE hD hav hsupp
  exact ⟨_, hP, hw⟩

set_option maxHeartbeats 400000 in
/-- **The data of the host of the cell at the cell's own codes with the member laws**
(Lemmas 15.16, 15.17, 15.19 and 15.24): as `RNatBentCellData`, with a relation of class corners
below the corners satisfying the member laws, passing
the vacua, the readers and their mates, closed and covering the top labels, and the positions and carriers with types
at the class corners. -/
def RNatBentCellDataMem : Prop :=
  RNatBentAtFrames @fun _ _ _ _ _ C _ _ _ _ _ _ _ cell Lc L J _ _ Cd _ R' X hmem H HL LR _ _ _ _ _ _ _ _ _ _ _ hsupp =>
    ∃ rd : ∀ j t, R'.toMergedFrameFull.ReadImg (((EJ).rs j).w.get t) ((EJ).img j t),
    ∃ hδ : ((NpD).familyRanges cell.xfer cell.roots C cell.conj cell.keep).FusedReadersActual Cd R' X (EJ) rd,
    ∃ I : RNatCell.CellBentData cell (NpD) R' X (EJ),
      ∃ hrdV : I.cw.vacua.Readers I.rdW, ∃ hPV : I.cw.vacua.PhysVacua I.pfb,
        ∃ hc : FusedSlotCountsAt I.dB X (EJ),
      ∃ Mb : _ → _ → Prop, RNatCell.MemberLaws R' X (EJ) Mb ∧
        (I.premises rd hδ hsupp hrdV hPV hc).MemberVacua Mb ∧ (I.premises rd hδ hsupp hrdV hPV hc).ClassMates Mb ∧
        (I.premises rd hδ hsupp hrdV hPV hc).ClassReaders Mb ∧
        (I.premises rd hδ hsupp hrdV hPV hc).ClassClosed Mb ∧ (I.premises rd hδ hsupp hrdV hPV hc).MemberCover Mb ∧
        (I.premises rd hδ hsupp hrdV hPV hc).MemberCoverRoot Mb ∧
        (I.premises rd hδ hsupp hrdV hPV hc).ClassOrth Mb ∧
        (I.premises rd hδ hsupp hrdV hPV hc).ClassScalar Mb ∧
        (I.premises rd hδ hsupp hrdV hPV hc).CornerPartsMem Mb ∧
        (I.premises rd hδ hsupp hrdV hPV hc).Cw.vacua.ProjRuleOn
          (I.premises rd hδ hsupp hrdV hPV hc).Fl.wire (fun {_} f =>
          ((NpD).bendAdjoinFramePlacement R' cell.xfer cell.roots C cell.conj cell.keep X (EJ) false).ORealized R'.ι
            (RecordDatum.adjoinWire_laws (X.fusedInputsSys (EJ).srt (EJ).rs (EJ).readerL (EJ).readerLaws).laws
              (RecordDatum.WireLetters.Laws.toBend (X.fused_dual_dualSys (EJ).srt (EJ).rs (EJ).readerL)
                (X.fusedWire_lawsSys (EJ).srt (EJ).rs (EJ).readerL false))) f) ∧
        RNatCell.ConjLiftForm (Y := cell) (cell.realizeWire I.u) ∧
        ∀ i, ((NpD).bendWireFramePlacement R' cell.xfer cell.roots C cell.conj cell.keep X (EJ) false).URealized R'.ι
            (X.bendWireDatum_laws (EJ) false) (I.c₀ i) ∧
          ((NpD).bendWireFramePlacement R' cell.xfer cell.roots C cell.conj cell.keep X (EJ) false).URealized R'.ι
            (X.bendWireDatum_laws (EJ) false) (RecordDatum.oadj (X.bendWireDatum_laws (EJ) false) (I.c₀ i))

set_option maxHeartbeats 800000 in
/-- **The cell premises at the cell's own codes with the member laws from the data of the host of the cell**
(Lemmas 15.17, 15.19 and 15.24): `RNatBentCellsOwnMem` from `RNatBentCellDataMem`. -/
theorem rnatBentCellsOwnMem_of_data (h : RNatBentCellDataMem) : RNatBentCellsOwnMem := by
  intro q P Rp D s C hs finite roots pair _ _ S cell Lc L J hLc hN Cd k' R' X hmem H HL LR hHA hcnt hHZ hHZc hrank hK hO
    hR hE hD hav hsupp
  obtain ⟨_, _, I, _, _, _, Mb, hMb, hV, hT, hcr, hcl, hcov, hcovr, hor, hS, hP, hw, hu, hc₀⟩ :=
    h C hs finite roots pair S cell Lc L J
    (neZero_transport (fun i => @RNatCell.OwnCodesJ q P Rp D (2 ^ s) i pair S C finite _ _ cell Lc) _ _ hLc)
    hN R' X hmem H HL LR hHA hcnt hHZ hHZc hrank hK hO hR hE hD hav hsupp
  exact ⟨_, Mb, hMb, hV, hT, hcr, hcl, hcov, hcovr, hor, hS, hP, hw, by kernel_exact I.hostCellForm hu hc₀⟩

end SymPlGH.Evaluation.Odd.Record
