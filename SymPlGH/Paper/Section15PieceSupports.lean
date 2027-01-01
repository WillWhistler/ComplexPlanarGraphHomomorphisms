module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentLiveChartSlot
public import SymPlGH.Paper.Section15PieceTransport

/-!
# The two supports of a whole piece at a cell of the bend datum

The left weight of a piece `Θ` on a letter `b` is the Gram of its bend, the state on `[b, b^∨]`
obtained by bending its right end. When that Gram is a nonzero multiple `δ p` of an available
projection `p`, then `p` fixes `Θ` on the left, and no nonzero central idempotent below `p`
annihilates `Θ` on the left (`leftSupport_of_bendGram`): the cut by `1 - p` has a bend with zero
Gram, so it vanishes; and the cut by `y ≤ p` has Gram `δ y`. The right weight is the left weight of
the mate `Θ^∨` on the dual letter, since `Θk = Θ` exactly when `kΘ^∨ = Θ^∨`
(`rightSupport_of_mate`). So two such Grams give the two supports of the piece
(`pieceSupports_of_bendGrams`).

At a cell of the bend datum the projections of the slot pieces and of their duals are realized at
the member frame placement, so the Grams of their bends are zero or actual. An actual Gram is a
nonzero multiple of an available projection. The mate of the projection of a slot piece is the
projection of its dual piece. So every slot piece has its two supports among the available
projections (`exists_slotPieceSupports`).

Paper: Lemma 15.17(d); Section 15.12, Step 9.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15

open SymPlGH.Evaluation.Odd.Record RecordDatum
open PlanarCounting.Statement (ExactFieldPresentation)

section Abstract

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **The left support of a piece from the Gram of its bend**: if the Gram of the bend of `Θ` is
`δ p` with `δ ≠ 0` and `p` a central idempotent, then `pΘ = Θ`, and no nonzero central idempotent
below `p` annihilates `Θ` on the left. -/
theorem leftSupport_of_bendGram (hs : R.Snake) {b : Fin R.letters} {Θ : R.OMap [b] [b]} (hv : R.OBimod laws Θ)
    {p : R.Reg → L.K} (hpc : R.IsCentral p) (hpp : R.prod p p = p) {δ : L.K} (hδ : δ ≠ 0)
    (hg : R.gramValue (atUnit (R.regAlgebra laws) (letterBend laws b Θ)) = δ • p) :
    ocut R p Θ = Θ ∧
      ∀ y, R.IsCentral y → R.prod y y = y → R.prod y p = y → ocut R y Θ = 0 → y = 0 := by
  have hB : R.OBimod laws (letterBend laws b Θ) := obimod_bent hv
  have hz : letterBend laws b (0 : R.OMap [b] [b]) = 0 := by
    unfold letterBend
    rw [otensor_zero_left, ocomp_zero_left]
  have hz' : atUnit (R.regAlgebra laws) (0 : R.OMap [] [b, R.dual b]) = 0 := by ext i j; simp [atUnit]
  refine ⟨?_, fun y hy hyy hyp h0 => ?_⟩
  · -- the cut by `1 - p` vanishes
    set y := R.unit - p with hydef
    have hyc : R.IsCentral y := R.isCentral_sub (isCentral_unit laws) hpc
    have hyp : R.prod y p = 0 := by
      rw [hydef, R.prod_sub_left', R.prod_unit_left' laws, hpp, sub_self]
    have hyy : R.prod y y = y := by
      conv_lhs => rw [hydef]
      rw [R.prod_sub_right', hyp, sub_zero, R.prod_comm_of_central hyc, R.prod_unit_left' laws]
    have hcut := gramValue_ocut hyc (star_eq_of_centralIdem laws hyc hyy) hyy hB
    rw [hg, R.prod_smul_right, hyp, smul_zero, ← letterBend_ocut hyc] at hcut
    have hyv : R.OBimod laws (ocut R y Θ) := obimod_ocut hyc hv
    have hB' : R.OBimod laws (letterBend laws b (ocut R y Θ)) := obimod_bent hyv
    have h0 : ocut R y Θ = 0 := by
      apply eq_zero_of_letterBend_eq_zero hs hyv
      apply eq_zero_of_oadj_ocomp_eq_zero hB'.1
      rw [(oadj_ocomp_eq_ocut_gramValue hB').2, hcut, ocut_zero_left]
    calc ocut R p Θ = ocut R p Θ + ocut R y Θ := by rw [h0, add_zero]
      _ = ocut R (p + y) Θ := (ocut_add_cuts p y Θ).symm
      _ = Θ := by rw [hydef, add_sub_cancel]; exact ocut_unit laws Θ
  · -- below `p` the Gram is `δ y`
    have hcut := gramValue_ocut hy (star_eq_of_centralIdem laws hy hyy) hyy hB
    rw [hg, R.prod_smul_right, hyp, ← letterBend_ocut hy, h0, hz, hz'] at hcut
    have heq : δ • y = 0 := hcut.symm.trans (by ext i; simp [gramValue])
    exact (smul_eq_zero.mp heq).resolve_left hδ

/-- **The right support of a piece from the left support of its mate**: if `Q` fixes the mate `Θ^∨`
on the left and no nonzero central idempotent below `Q` annihilates `Θ^∨` on the left, then
`ΘQ = Θ` and no nonzero central idempotent below `Q` annihilates `Θ` on the right. -/
theorem rightSupport_of_mate (snake : R.Snake) {b x : Fin R.letters} (hb : x = R.dual b) {Θ : R.OMap [b] [b]}
    (hΘ : R.OBimod laws Θ) {Θ' : R.OMap [x] [x]}
    (hΘ' : Θ' = ocast R (congrArg (fun z => [z]) hb).symm (congrArg (fun z => [z]) hb).symm (mateLetter laws b Θ))
    {Q : R.Reg → L.K} (hQc : R.IsCentral Q) (hfix : ocut R Q Θ' = Θ')
    (hfaith : ∀ y, R.IsCentral y → R.prod y y = y → R.prod y Q = y → ocut R y Θ' = 0 → y = 0) :
    rcut laws Q Θ = Θ ∧
      ∀ y, R.IsCentral y → R.prod y y = y → R.prod y Q = y → rcut laws y Θ = 0 → y = 0 := by
  refine ⟨(rcut_eq_self_mate_iff snake hb hΘ hΘ' hQc).mpr hfix, fun y hy hyy hyQ h0 => ?_⟩
  refine hfaith y hy hyy hyQ (not_not.mp fun h => ?_)
  exact ((rcut_ne_zero_mate_iff snake hb hΘ hΘ' hy).mpr h) h0

/-- The mate of a bimodule map, cast to the dual letter, is a bimodule map. -/
theorem obimod_mate_cast {b x : Fin R.letters} (hb : x = R.dual b) {Θ : R.OMap [b] [b]} (hΘ : R.OBimod laws Θ)
    {Θ' : R.OMap [x] [x]}
    (hΘ' : Θ' = ocast R (congrArg (fun z => [z]) hb).symm (congrArg (fun z => [z]) hb).symm (mateLetter laws b Θ)) :
    R.OBimod laws Θ' := by
  subst hb
  subst hΘ'
  exact obimod_mateLetter hΘ

/-- **The two supports of a piece from the Grams of the bends of the piece and of its mate**: if the
Gram of the bend of `Θ` is `δ Q'` and that of its mate `Θ^∨` is `δ' Q`, with `δ, δ' ≠ 0` and `Q'`, `Q`
available, then `Q'` and `Q` are the two supports of `Θ`. -/
theorem pieceSupports_of_bendGrams {Av : (R.Reg → L.K) → Prop} (hAv : ∀ z, Av z → R.IsCentral z ∧ R.prod z z = z)
    (snake : R.Snake) {b x : Fin R.letters} (hb : x = R.dual b) {Θ : R.OMap [b] [b]} (hΘ : R.OBimod laws Θ)
    {Θ' : R.OMap [x] [x]}
    (hΘ' : Θ' = ocast R (congrArg (fun z => [z]) hb).symm (congrArg (fun z => [z]) hb).symm (mateLetter laws b Θ))
    {Q' Q : R.Reg → L.K} (hQ' : Av Q') (hQ : Av Q) {δ δ' : L.K} (hδ : δ ≠ 0) (hδ' : δ' ≠ 0)
    (hg : R.gramValue (atUnit (R.regAlgebra laws) (letterBend laws b Θ)) = δ • Q')
    (hg' : R.gramValue (atUnit (R.regAlgebra laws) (letterBend laws x Θ')) = δ' • Q) :
    PieceSupports laws Av Θ Q' Q := by
  obtain ⟨hl1, hl2⟩ := leftSupport_of_bendGram snake hΘ (hAv _ hQ').1 (hAv _ hQ').2 hδ hg
  obtain ⟨hm1, hm2⟩ := leftSupport_of_bendGram snake (obimod_mate_cast hb hΘ hΘ') (hAv _ hQ).1 (hAv _ hQ).2 hδ' hg'
  obtain ⟨hr1, hr2⟩ := rightSupport_of_mate snake hb hΘ hΘ' (hAv _ hQ).1 hm1 hm2
  exact ⟨hQ', hl1, hl2, hQ, hr1, hr2⟩

end Abstract

section Bent

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes PhysicalFrame
open SymPlGH.Even.Record (pointReaders)
open RecordDatum.WholeLifts RNatCell

variable {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]
  {cell : RNatCell S C finite} {N : FrobNewCodes S} {Np : N.Placement} {Cd : N.family.Coords} {k' : ℕ}
  {R' : Cd.FrameResolution k'}
  {X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R'))}
  {E : X.ExtendedReaders}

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
local notation "lawsb" => adjoinWire_laws (Ib).laws (hWb)

set_option hygiene false in
local notation "rdW" => RecordDatum.wireSmReader (Wb) (Ib).laws

set_option hygiene false in
local notation "baseW" => (wemb ∘ (Ib).datum.smBase : Fin (Ib).datum.slotMatePieces → Fin (Rb).letters)

set_option hygiene false in
local notation "AvB" => FrobNewCodes.Placement.bendAvail R' Np cell.xfer cell.roots C cell.conj cell.keep X E

set_option hygiene false in
local notation "WFPB" => Np.bendAdjoinFramePlacement R' cell.xfer cell.roots C cell.conj cell.keep X E false

/-- **The Gram of the bend of a realized piece is a nonzero multiple of an available projection** at
a cell of the bend datum. -/
theorem bendGram_avail_of_realized (rd : ∀ j t, R'.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
    (hδ : (Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).FusedReadersActual Cd R' X E rd)
    (hsupp : X.SupportRecord pair) {b : Fin (Rb).letters} {Θ : (Rb).OMap [b] [b]} (hΘb : (Rb).OBimod (lawsb) Θ)
    (hΘ : (WFPB).ORealized R'.ι (lawsb) Θ) :
    ∃ Q, AvB Q ∧ ∃ δ : X.L.K, δ ≠ 0 ∧
      (Rb).gramValue (atUnit ((Rb).regAlgebra (lawsb)) (letterBend (lawsb) b Θ)) = δ • Q := by
  have hwire := Np.wireCoactionActual cell.xfer cell.roots C cell.conj cell.keep finite false
  have hP := Np.bendAdjoin_rootPieces R' cell.xfer cell.roots C cell.conj cell.keep X E rd hδ hsupp false hwire
  have hcup_r := Np.bendAdjoin_realized_ocup R' cell.xfer cell.roots C cell.conj cell.keep X E rd hδ hsupp false hwire
  have hB : (WFPB).ORealized R'.ι (lawsb) (letterBend (lawsb) b Θ) :=
    LinePlacement.ORealized.ocomp (LinePlacement.ORealized.otensor hP R'.iso
      (fun h => local_adjoint C cell.conj cell.keep h) hΘ (LinePlacement.ORealized.oid _)) (hcup_r b)
  exact FrobNewCodes.Placement.bendWire_gram_avail finite (obimod_bent hΘb)
    (FrobNewCodes.Placement.bendAdjoin_gram_act_of_realized R' Np cell.xfer cell.roots C cell.conj cell.keep X E hB)

/-- **Every slot piece has its two supports among the available projections** at a cell of the bend
datum: available projections `Q'` and `Q` fixing the projection `Θ` of the piece at its left and
right end, below which no nonzero central idempotent annihilates `Θ`. The left one comes from the
Gram of the bend of `Θ`, the right one from that of the projection of the dual piece, the mate of
`Θ`. -/
theorem exists_slotPieceSupports (rd : ∀ j t, R'.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
    (hδ : (Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).FusedReadersActual Cd R' X E rd)
    (hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
      ((Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R') X.h)
    (hsupp : X.SupportRecord pair) (p : Fin (Ib).datum.slotMatePieces) :
    ∃ Q' Q, PieceSupports (lawsb) (AvB) (rdW p) Q' Q := by
  have hk' : 0 < k' := ComplexRecordData.rdim_pos_of_minimalAvailableProj hav
  have hwire := Np.wireCoactionActual cell.xfer cell.roots C cell.conj cell.keep finite false
  have hsnake : (Rb).Snake := adjoinWire_snake (X.fusedBend_snakeSys (E).srt (E).rs (E).readerL) (hWb)
  have hrdb : ∀ a, (Rb).OBimod (lawsb) (rdW a) := fun a => obimod_wireSmReader (Ib).laws (hWb) a
  have hpI := X.fusedBend_pivotalBends'Sys (E).srt (E).rs (E).readerL
  have hposI : ∀ a, 0 < (Ib).datum.readerCount a := (E).readerCount_pos hk'
  have hb := RecordDatum.wemb_smBase_smDualPiece (W := Wb) hposI hpI.1 p
  have hq := RecordDatum.wireSmReader_smDualPiece (Ib).laws (hWb) (X.fusedBend_snakeSys (E).srt (E).rs (E).readerL)
    (X.fusedBend_standardBendsSys (E).srt (E).rs (E).readerL) hpI hposI p
  have hΘR := Np.bendAdjoin_realized_wireSmReader R' cell.xfer cell.roots C cell.conj cell.keep X E rd hδ hsupp
    false hwire p
  have hΘqR := Np.bendAdjoin_realized_wireSmReader R' cell.xfer cell.roots C cell.conj cell.keep X E rd hδ hsupp
    false hwire ((Ib).datum.smDualPiece hpI.1 p)
  obtain ⟨Q', hQ', δ, hδ0, hg⟩ := bendGram_avail_of_realized rd hδ hsupp (hrdb p) hΘR
  obtain ⟨Q, hQ, δ', hδ0', hg'⟩ := bendGram_avail_of_realized rd hδ hsupp (hrdb _) hΘqR
  exact ⟨Q', Q, pieceSupports_of_bendGrams (fun z hz => FrobNewCodes.Placement.bendAvail_centralIdem hz) hsnake
    hb (hrdb p) hq hQ' hQ hδ0 hδ0' hg hg'⟩

end Bent

end SymPlGH.Paper.Section15
