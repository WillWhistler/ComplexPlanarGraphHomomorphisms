module

public import SymPlGH.Evaluation.Odd.Record.Member.MemberReaderTerms
public import SymPlGH.Evaluation.Odd.Record.Wire.WireFrameFrob
public import SymPlGH.Evaluation.Odd.Record.Wire.WireMapLaws
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotPieces
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedLetterPass
public import SymPlGH.Evaluation.Odd.Record.Wire.WireFusedLetters
public import SymPlGH.Evaluation.Odd.Record.Notation
public import SymPlGH.Evaluation.Odd.Record.Wire.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The realized pieces at the member frame of the fused datum with the wire (Section 15)

Lemma 15.17 (actual maps, full powers being used inside), Theorem 15.20 (the density `P = u u^*`),
Theorem 13.16 and Lemmas 13.19, 13.25, 13.27 and 13.28 (the frame realization of the record generators), Lemma 15.17
(the source identification), Lemma 15.17 (the wire of a shore and the pairs), Theorem 15.22, Lemma 15.17 (the readers
of the pieces), Lemma 15.17 (the fused letters read on the wire words).

* `realized_adjoinWire_readerOfSlot`, `realized_adjoinWire_slotPieceReader`: at any placement of a datum with the wire
  adjoined that carries the realized pieces of the record terms, **the readers of the pieces of the datum, read in the
  datum with the wire, are realized**: each is an opened reader of the datum with the wire or an identity;
* `LegsX.FlatReadWord`, `LegsX.realized_word_of_flatRead`: **a map between words of grouped letters read on the flat
  words by a palette map is realized** at the member frame of a merged frame (`LegsX.mergedBankMem_of_flatWord`);
* `CodeRanges.adjoinWire_rootPieces`: **the realized pieces of the record terms at the member frame of the fused datum
  with the wire** (the placement of `CodeRanges.adjoinWire_frobFrameParts`), from the same members: the frame product,
  the slot exchanges, the right merges, the passages of the full frame through the words of letters, the coactions of
  the readers of the charged letters at the wire letters and of the fused letters at the pairs, and the coupons; there
  the slot action is realized (`CodeRanges.adjoinWire_slotAction_realized`), and so is the completion of a map between
  words read on the flat words by a palette map (`CodeRanges.adjoinWire_realized_ocomplete`);
* `CodeRanges.adjoinWire_flatRead_fusedWire`, `CodeRanges.adjoinWire_flatRead_fusedSource`: **the identifications of
  the fused letters with the wire words are read on the flat words by palette maps**: the identity of the pair
  `l(false, −1) l(false, 1)`, and on the pair `l(true, 1) l(true, −1)` the tensor product of the conjugate edge map and
  the edge map of the right shore for the normalised source `U = H / √q`; so the identifications are realized
  (`CodeRanges.adjoinWire_realized_fusedWireIso`, `CodeRanges.adjoinWire_realized_fusedSourceIso_src`), and so are the
  readings of the letters of the wire datum on words of wire letters (`CodeRanges.adjoinWire_realized_wireφ`,
  `CodeRanges.adjoinWire_realized_wireFusedLetters_φ`);
* at the new codes of Theorem 13.16 placed on the local palette,
  `FrobNewCodes.Placement.adjoinWire_rootPieces` and **the
  densities of the reader terms and of the reader cups carried to the words of wire letters are realized**
  (`FrobNewCodes.Placement.adjoinWire_readerTerm_good`, `FrobNewCodes.Placement.adjoinWire_readerCup_good`), for
  letters read on words of wire letters by realized readings, such as those of `wireFusedLetters`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces Word PhysicalFrame
open SymPlGH.Record.Direct (emptyChart unitColumn copyProduct isometry_submatrix)
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ### The readers of the pieces read in the datum with the wire -/

namespace LinePlacement

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} {W : R₀.WireLetters} {P : Type} [Fintype P]
  [DecidableEq P] {sortP : P → (R₀.adjoinWire W).sorts} {T : Type} [Fintype T] [DecidableEq T] {qP : ℕ}
  {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {Lp : LinePlacement (R₀.adjoinWire W) sortP T (Rp := Rp)}
  {ι : Matrix T (R₀.adjoinWire W).Reg ℂ} {lawsW : (R₀.adjoinWire W).Laws}

/-- **The reader of a letter at a slot piece, read in the datum with the wire, is realized** (Lemmas 15.17 and 13.19):
it is an opened reader of the datum with the wire, or an identity. -/
theorem realized_adjoinWire_readerOfSlot (h : Lp.RootPieces ι lawsW) (laws₀ : R₀.Laws) (hW : W.Laws)
    (s' : R₀.SlotPiece) :
    Lp.ORealized ι lawsW (RecordDatum.adjoinWireMap W [s'.1] [s'.1] (RecordDatum.readerOfSlot laws₀ s')) := by
  unfold RecordDatum.readerOfSlot
  split_ifs with hs
  · rw [RecordDatum.adjoinWire_map_oreader laws₀ hW]
    exact ORealized.oreader h _ _
  · rw [RecordDatum.adjoinWire_map_oid laws₀ hW]
    exact ORealized.oid _

/-- **The readers of the pieces, read in the datum with the wire, are realized** (Lemma 15.17). -/
theorem realized_adjoinWire_slotPieceReader (h : Lp.RootPieces ι lawsW) (laws₀ : R₀.Laws) (hW : W.Laws)
    (p : Fin R₀.slotPieces) :
    Lp.ORealized ι lawsW (RecordDatum.adjoinWireMap W [R₀.slotPieceBase p] [R₀.slotPieceBase p]
      (R₀.slotPieceReader laws₀ p)) :=
  realized_adjoinWire_readerOfSlot h laws₀ hW (R₀.slotPieceEquiv.symm p)

end LinePlacement

/-! ### Maps between words of grouped letters read on the flat words -/

section MergedFlat

open OrderedCoordinateMatrix SymPlGH.Evaluation.Odd.Record.ExpansionCoupons ChargedFrame
  SymPlGH.Evaluation.Odd.Record.LegsX

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period]

local notation "Rl" => FramedCyclicPresentation.localPalette D period
local notation "hLo" => localPalette_leftOrder_dvd D period
local notation "hRo" => localPalette_rightOrder_dvd D period
local notation "dq" => (fun _ : Fin (Charged.dLetters period) => qP)
local notation "PMc" => PM Rl period hLo hRo (frameEmb D)

namespace LegsX

variable (D)

variable {L : ExactFieldPresentation} (Dd : RecordDatum L) (pw : Fin Dd.letters → List (Fin (Charged.dLetters period)))
  (pc : ∀ k, Fin (Dd.letterDim k) ≃ WordIdx (fun _ : Fin (Charged.dLetters period) => qP) (pw k))

/-- **A map between words of grouped letters read on the flat words by a palette map** (Theorem 15.22: a realisable
tensor is a member up to a nonzero scalar): a palette map on the flat words of the two words whose entries at the flat
coordinates are those of the map. -/
def FlatReadWord {U V : List (Fin Dd.letters)} (Tm : Matrix (WordIdx Dd.letterDim V) (WordIdx Dd.letterDim U) ℂ) :
    Prop :=
  ∃ M : Matrix (WordIdx dq (RecordDatum.flatWords pw V)) (WordIdx dq (RecordDatum.flatWords pw U)) ℂ,
    PMc (RecordDatum.flatWords pw U) (RecordDatum.flatWords pw V) M ∧
    ∀ z z', M (flatOf Dd pw pc V z) (flatOf Dd pw pc U z') = Tm z z'

variable {slots : Dd.sorts → ℕ} (MF : MergedFrame Dd.sorts slots Dd.rdim) (slotOf : Fin Dd.slotWidth → MF.Q)
  (typed : ∀ s v, v ∈ slotLegs Dd s → MF.sortQ (slotOf v) = s) (hslot : Function.Injective slotOf)
  (Mem : ∀ X' Y' : Word (BlockLetter Dd.sorts Dd.letters),
    Mat (blockLetterDim (fun x => Fintype.card (SlotPB Dd MF.sortP (T := MF.T) x.2)) Dd.letterDim) X' Y' → Prop)
  (Lp : LinePlacement Dd MF.sortP MF.T (Rp := FramedCyclicPresentation.localPalette D period))
  (hword : ∀ k, Lp.letterWord k = chargeWord (FramedCyclicPresentation.localPalette D period) period
    (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period) (pw k))
  (hchart : ∀ k, HEq (Lp.letterChart k) (groupChart D Dd pw pc k))

include slotOf typed hslot Mem hword hchart in
/-- **A map between words of grouped letters read on the flat words by a palette map is realized** at the placement
Lemma 17.24 and Theorem 15.22. -/
theorem realized_word_of_flatRead (C : FramedCyclicPresentation D period) (positive : 0 < qP)
    {U V : List (Fin Dd.letters)} {Tm : Matrix (WordIdx Dd.letterDim V) (WordIdx Dd.letterDim U) ℂ}
    (hT : FlatReadWord D Dd pw pc Tm) : Lp.Realized MF.ι (.word U) (.word V) Tm := by
  obtain ⟨M, hM, hTM⟩ := hT
  exact Lp.realized_word MF.ι Tm (Lp.shapeMem_word_of_bankMem MF slotOf typed hslot Mem Tm
    (mergedBankMem_of_flatWord D Dd pw pc MF slotOf typed hslot Mem Lp.placement hword hchart C positive Tm hM hTM))

end LegsX

end MergedFlat

/-! ### The member frame of the fused datum with the wire -/

section FrobFrameParts

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record PhysicalFrame
open SymPlGH.Evaluation.Odd.Record.ExpansionCoupons ChargedFrame
open scoped Kronecker

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period]

open scoped Notation.Lp Notation.cw Notation.cwi

namespace CodeRanges

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {V W : ℕ → F.Carrier (Fin qP)}
  (Cr : CodeRanges D period F V W)
  (full : ∀ t, Cr.emb t * (Cr.emb t)ᴴ ∈ (Lp).currentCodeMapBank (shores (Cr.amb t)) (shores (Cr.amb t))
    (currents (Cr.amb t)) (currents (Cr.amb t)) (Cr.ambChart t) (Cr.ambChart t))
  (ew : EmptyWire D period) (Cd : F.Coords) {k : ℕ} (R : Cd.FrameResolution k) {letterSort : Fin (2 * period) → σ}
  {pts : ∀ c, SortPoints R.toSlotFrame (letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin qP)}
  (X : ResolvedChargedData D period R.toSlotFrame (R.carrierLetters (frobChargedCarrier period V W)) letterSort
    (pointReaders R.toSlotFrame pts rdr))
  (E : X.ExtendedReaders) (s : Bool) (Cp : FramedCyclicPresentation D period) (positive : 0 < qP)
  (rd : ∀ j t, R.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
  (rdW : ∀ c : Fin (2 * period), R.toMergedFrameFull.ReadAt (letterSort c) (pts c))
  (pair : OddSupportPair (FramedCyclicPresentation.localPalette D period))

open scoped Notation.WFP Notation.slotW Notation.typedW Notation.injW

set_option hygiene false in
local notation "WFP0" => Cr.adjoinWireFramePlacement full ew Cd R X E false Cp positive

set_option hygiene false in
local notation "dq" => (fun _ : Fin (Charged.dLetters period) => qP)

/-- The flat words of the fused letter of the left shore and of the wire word `[wireDual, wire]` agree (Lemma 15.17):
the pair `l(false, −1) l(false, 1)`. -/
theorem adjoinWire_flatWords_fusedWire :
    RecordDatum.flatWords (X.adjoinWirePairOf E false) [RecordDatum.wemb (R := X.fusedSys E.srt E.rs E.readerL) (0 :
      Fin 2)] =
      RecordDatum.flatWords (X.adjoinWirePairOf E false) [RecordDatum.wireDual, RecordDatum.wire] := by
  show (X.pairOf 0 ++ [] : List (Fin X.base.letters)) =
    ([X.base.dual (Charged.dletter period false (ExpansionTable.pairDegV period false))] :
        List (Fin X.base.letters)) ++
      (([Charged.dletter period false (ExpansionTable.pairDegV period false)] : List (Fin X.base.letters)) ++ [])
  rw [X.dual_wireLetter false, ExpansionTable.neg_pairDegV]
  rfl

/-- **The identification of the fused letter of the left shore with the wire word is read on the flat words by a
palette map** (Lemma 15.17): the identity of the pair `l(false, −1) l(false, 1)`. -/
theorem adjoinWire_flatRead_fusedWire :
    LegsX.FlatReadWord D (X.adjoinWireDatum E false) (X.adjoinWirePairOf E false) (X.adjoinWireCoord E false)
      (U := [RecordDatum.wemb (R := X.fusedSys E.srt E.rs E.readerL) (0 : Fin 2)])
      (V := [RecordDatum.wireDual, RecordDatum.wire])
      ((Matrix.of fun x y => if x = X.fusedWireEquiv E y then (1 : X.L.K) else 0).map X.L.complexEmbedding) := by
  have hUV := adjoinWire_flatWords_fusedWire Cd R X E
  let _ : DecidableEq (WordIdx dq (RecordDatum.flatWords (X.adjoinWirePairOf E false)
      [RecordDatum.wemb (R := X.fusedSys E.srt E.rs E.readerL) (0 : Fin 2)])) := wordIdxDecEq dq _
  refine ⟨(1 : Matrix (WordIdx dq (RecordDatum.flatWords (X.adjoinWirePairOf E false)
      [RecordDatum.wemb (R := X.fusedSys E.srt E.rs E.readerL) (0 : Fin 2)])) (WordIdx dq (RecordDatum.flatWords
      (X.adjoinWirePairOf E false) [RecordDatum.wemb (R := X.fusedSys E.srt E.rs E.readerL) (0 : Fin 2)])) ℂ).submatrix
      (cast (congrArg (WordIdx dq) hUV.symm)) id, ?_, ?_⟩
  · exact LegsX.pm_congr D period rfl hUV (LegsX.pm_one D period _) _
      (LegsX.heq_wordMat rfl hUV fun y x => rfl)
  · intro z z'
    have h1 : cast (congrArg (WordIdx dq) hUV.symm)
        (LegsX.flatOf (X.adjoinWireDatum E false) (X.adjoinWirePairOf E false) (X.adjoinWireCoord E false) _ z) =
        (appendEquiv dq (X.pairOf 0) []).symm (z, ()) :=
      eq_of_heq ((cast_heq _ _).trans HEq.rfl)
    have h2 : LegsX.flatOf (X.adjoinWireDatum E false) (X.adjoinWirePairOf E false) (X.adjoinWireCoord E false) _ z' =
        (appendEquiv dq (X.pairOf 0) []).symm (X.fusedWireEquiv E z', ()) := rfl
    rw [Matrix.submatrix_apply, id]
    refine (congrArg₂ (fun a b => (1 : Matrix (WordIdx dq (RecordDatum.flatWords (X.adjoinWirePairOf E false)
      [RecordDatum.wemb (R := X.fusedSys E.srt E.rs E.readerL) (0 : Fin 2)])) (WordIdx dq (RecordDatum.flatWords
      (X.adjoinWirePairOf E false) [RecordDatum.wemb (R := X.fusedSys E.srt E.rs E.readerL) (0 : Fin 2)])) ℂ) a b)
      h1 h2).trans ?_
    by_cases hz : z = X.fusedWireEquiv E z'
    · refine (congrArg (fun w => (1 : Matrix (WordIdx dq (RecordDatum.flatWords (X.adjoinWirePairOf E false)
        [RecordDatum.wemb (R := X.fusedSys E.srt E.rs E.readerL) (0 : Fin 2)])) (WordIdx dq (RecordDatum.flatWords
        (X.adjoinWirePairOf E false) [RecordDatum.wemb (R := X.fusedSys E.srt E.rs E.readerL) (0 : Fin 2)])) ℂ) w
        ((appendEquiv dq (X.pairOf 0) []).symm (X.fusedWireEquiv E z', ())))
        (congrArg (fun w => (appendEquiv dq (X.pairOf 0) []).symm (w, ())) hz)).trans
        ((Matrix.one_apply_eq _).trans ?_)
      exact (map_one X.L.complexEmbedding).symm.trans (congrArg X.L.complexEmbedding (ite_eq_left hz).symm)
    · refine (Matrix.one_apply_ne
        (fun h => hz (Prod.mk.inj ((appendEquiv dq (X.pairOf 0) []).symm.injective h)).1)).trans ?_
      exact (map_zero X.L.complexEmbedding).symm.trans (congrArg X.L.complexEmbedding (ite_eq_right hz).symm)

set_option hygiene false in
local notation "Rl" => FramedCyclicPresentation.localPalette D period

set_option hygiene false in
local notation "hLo" => localPalette_leftOrder_dvd D period

set_option hygiene false in
local notation "hRo" => localPalette_rightOrder_dvd D period

include positive in
/-- **The identification of the fused letter of the right shore with the wire word through the normalised source is
read on the flat words by a palette map** (Lemmas 15.16 and 15.17): on the pair `l(true, 1) l(true, −1)`, the
matrix `U̅ ⊗ U` of the normalised source `U = H / √q` is the tensor product of the conjugate edge map of the right
shore from `l(true, 1)` to `l(false, −1)` and its edge map from `l(true, −1)` to `l(false, 1)`, the core read with the
left colour first, for any reading `UL` of the normalised source in the field of the record. -/
theorem adjoinWire_flatRead_fusedSource (laws : (X.adjoinWireDatum E false).Laws)
    {UL : Matrix (Fin qP) (Fin qP) X.L.K}
    (hUL : ∀ i j, X.L.complexEmbedding (UL i j) = OddSupportPair.ShoreMatrices.srcU D i j) :
    LegsX.FlatReadWord D (X.adjoinWireDatum E false) (X.adjoinWirePairOf E false) (X.adjoinWireCoord E false)
      ((X.fusedSourceMat R E UL).map X.L.complexEmbedding) := by
  have : Nonempty (Fin qP) := ⟨⟨0, positive⟩⟩
  have hc : hadamardClassScale (Fin qP) ≠ 0 := hadamardClassScale_ne_zero' (Fin qP)
  have cl := chargeLetter_letter Rl period hLo hRo
  have rm1 : (chargeCurrent Rl period hLo hRo true (-1)).2 = -1 := by
    simp only [chargeCurrent, map_neg, map_one]
  have lm1 : (chargeCurrent Rl period hLo hRo false (-1)).1 = -1 := by
    simp only [chargeCurrent, map_neg, map_one]
  have rp1 : (chargeCurrent Rl period hLo hRo true 1).2 = 1 := by
    simp only [chargeCurrent, map_one]
  have lp1 : (chargeCurrent Rl period hLo hRo false 1).1 = 1 := by
    simp only [chargeCurrent, map_one]
  have hU : LegsX.PM Rl period hLo hRo (frameEmb D) [Charged.dletter period true Degree.negOne]
      [Charged.dletter period false Degree.one]
      (edgeMapMat (hadamardClassScale (Fin qP)) (fun x y => frameEmb D (blockAt D.presentation true x y))) := by
    unfold LegsX.PM
    exact IsPaletteMap.of_eq (isPaletteMap_edgeMap_right (cl true Degree.negOne) (cl false Degree.one) rm1 lp1 hc)
      (by funext y x; rfl)
  have hUb : LegsX.PM Rl period hLo hRo (frameEmb D) [Charged.dletter period true Degree.one]
      [Charged.dletter period false Degree.negOne]
      (edgeMapMat (star (hadamardClassScale (Fin qP)))
        (fun x y => star (frameEmb D (blockAt D.presentation true x y)))) := by
    unfold LegsX.PM
    exact IsPaletteMap.of_eq
      (isPaletteMap_conjEdgeMap_right (cl true Degree.one) (cl false Degree.negOne) rp1 lm1 hc) (by funext y x; rfl)
  have hu : ([Charged.dletter period true Degree.one] ++ [Charged.dletter period true Degree.negOne] :
      List (Fin (Charged.dLetters period))) =
      RecordDatum.flatWords (X.adjoinWirePairOf E false)
        [RecordDatum.wemb (R := X.fusedSys E.srt E.rs E.readerL) (1 : Fin 2)] :=
    rfl
  have hv : ([Charged.dletter period false Degree.negOne] ++ [Charged.dletter period false Degree.one] :
      List (Fin (Charged.dLetters period))) =
      RecordDatum.flatWords (X.adjoinWirePairOf E false) [RecordDatum.wireDual, RecordDatum.wire] := by
    show _ = ([X.base.dual (Charged.dletter period false (ExpansionTable.pairDegV period false))] :
        List (Fin X.base.letters)) ++
      (([Charged.dletter period false (ExpansionTable.pairDegV period false)] : List (Fin X.base.letters)) ++ [])
    rw [X.dual_wireLetter false, ExpansionTable.neg_pairDegV]
    rfl
  have key : ∀ a₁ a₂ b₁ b₂ : Fin qP,
      star (hadamardClassScale (Fin qP)) * star (frameEmb D (blockAt D.presentation true b₁ a₁)) *
        (hadamardClassScale (Fin qP) * frameEmb D (blockAt D.presentation true b₂ a₂)) =
      X.L.complexEmbedding ((UL.map (X.adjoinWireDatum E false).conj) a₁ b₁ * UL a₂ b₂) := by
    intro a₁ a₂ b₁ b₂
    refine Eq.trans ?_ ((map_mul X.L.complexEmbedding _ _).trans (congrArg₂ (· * ·)
      ((laws.conj_embedding _).trans (congrArg (starRingEnd ℂ) (hUL a₁ b₁))) (hUL a₂ b₂))).symm
    show star (hadamardClassScale (Fin qP)) * star (frameEmb D (D.presentation.block a₁ b₁)) *
        (hadamardClassScale (Fin qP) * frameEmb D (D.presentation.block a₂ b₂)) =
      starRingEnd ℂ (hadamardClassScale (Fin qP) * frameEmb D (D.presentation.block a₁ b₁)) *
        (hadamardClassScale (Fin qP) * frameEmb D (D.presentation.block a₂ b₂))
    rw [starRingEnd_apply, star_mul']
  refine ⟨Matrix.of fun a b => star (hadamardClassScale (Fin qP)) *
      star (frameEmb D (blockAt D.presentation true b.1 a.1)) *
      (hadamardClassScale (Fin qP) * frameEmb D (blockAt D.presentation true b.2.1 a.2.1)),
    LegsX.pm_congr D period hu hv (hUb.append hU) _ (LegsX.heq_wordMat hu hv fun y x => rfl), ?_⟩
  exact fun z z' => key z.1 z.2.1 (X.fusedCoord E 1 z'.1).1 (X.fusedCoord E 1 z'.1).2.1

end CodeRanges

end FrobFrameParts

/-! ### At the new codes placed on the local palette -/

section FrobWirePlacement

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record PhysicalFrame

variable {q : ℕ} {Pr : Presentation q q} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

namespace FrobNewCodes

namespace Placement

variable {N : FrobNewCodes S} (Np : N.Placement) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {Y : SupportFinePalette (core D.presentation) pair.rightSupport pair.leftSupport}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ Y.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ Y.palette.rightOrder}
  (xfer : FineToLocal D period Y hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (C : FramedCyclicPresentation D period) (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
  (E : X.ExtendedReaders)
  (positive : 0 < q)

set_option hygiene false in
local notation "EJ" => E

set_option hygiene false in
local notation "NFP" => (Np.familyRanges xfer roots C conj keep).adjoinWireFramePlacement
  (Np.familyRanges_full xfer roots C conj keep) (local_emptyWire xfer S.charts roots C conj keep) Cd R' X (EJ) false C
  positive

set_option hygiene false in
local notation "lawsN" => X.adjoinWireDatum_laws (EJ) false

set_option hygiene false in
local notation "rdN" => fun p => RecordDatum.adjoinWireMap (X.fusedWireSys (EJ).srt (EJ).rs (EJ).readerL false)
  [(X.fusedSys (EJ).srt (EJ).rs (EJ).readerL).slotPieceBase p] [(X.fusedSys (EJ).srt (EJ).rs
    (EJ).readerL).slotPieceBase p]
  ((X.fusedSys (EJ).srt (EJ).rs (EJ).readerL).slotPieceReader laws₀ p)

end Placement

end FrobNewCodes

end FrobWirePlacement

end SymPlGH.Evaluation.Odd.Record
