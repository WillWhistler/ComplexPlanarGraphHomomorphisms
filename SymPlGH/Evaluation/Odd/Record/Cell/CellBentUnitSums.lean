module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellBlockScalarsElement
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentTurnedRealized
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostSideMirror
public import SymPlGH.Evaluation.Odd.Record.BendWireSnakePairings
public import SymPlGH.Evaluation.Odd.Record.VerificationInvariants
public import SymPlGH.Evaluation.Odd.Record.Cell.CellUnitChartBase
public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedUnitSum
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentHUA
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreCopyHostSum
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireCellSum
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The unit chart at a position and the sums of the turned actions of the cut units (Section 15)

Lemma 15.17 (the transported index is used at the far end of a passage; the right action of the
vacuum block through the host product), Lemma 15.16 (the realized units cut by the position),
Lemma 13.27 (the data at a position are the slot twists of the data at the base).

* `RNatCell.cellBent_unitChart_at`: **the opened chart at a position takes the unit there to the cut cup**:
  `Φ_v ∘ U_v = b c · cup_W ∘ r(g · x)`, `g` the permutation of `v`, `x` the realized position of the cell, `b` the scale
  of the unit and `c` the value `c_S²` (`realNat_unit_cellPhi` at the base, twisted by `cellBent_hcol_of_base`);
* `RNatCell.cellBent_cutUnits_sums`: **the turned actions of the cut units sum to right multiplications beside the
  letters**: on `W`, `Σ_k ξ a(U Q_k) = ξ b c (1 ⊗ r(g · x))`, and on `Wᵛ`, `Σ_k ξ a'(U Q_k) = ξ b c (r(g · x) ⊗ 1)`
  (the sums `hsumL`, `hsumR` of the operator data of a live piece, with `BoL`, `BoR` these right multiplications),
  from the sum of the cut units to the unit (`RNatCell.cell_sum_words`) and the unit chart
  (`RNatCell.cellBent_cutUnits_after_units`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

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

private theorem scale_after_twist {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)
    {u : List (Fin R.letters)} (g : R.Perms) (c : L.K) (x : R.Reg → L.K) (f : R.OMap [] u) :
    RecordDatum.ocomp laws f (RecordDatum.rmulO laws (R.slotAction g *ᵥ (c • x))) =
      c • RecordDatum.ocomp laws f (RecordDatum.rmulO laws (R.slotAction g *ᵥ x)) := by
  rw [Matrix.mulVec_smul, RecordDatum.rmulO_smul, ocomp_smul_right]

section Bent

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

namespace RNatCell

set_option maxRecDepth 6000
set_option maxHeartbeats 2200000

variable (Y : RNatCell S C finite) {N : FrobNewCodes S} (Np : N.Placement) {Cd : N.family.Coords} {k' : ℕ}
  (R' : Cd.FrameResolution k')
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
  (E : X.ExtendedReaders) (rd : ∀ j t, R'.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
  (hδ : (Np.familyRanges Y.xfer Y.roots C Y.conj Y.keep).FusedReadersActual Cd R' X E rd)


open scoped Notation.Eb Notation.Rb_2 Notation.lawsb_2 Notation.Cfc Notation.srcD Notation.HostY Notation.LObjY
  Notation.AlphY Notation.CTY Notation.KW Notation.PW Notation.hWW Notation.eH Notation.mH Notation.uH Notation.Rn_2
  Notation.TPk Notation.W0 Notation.UL₀ Notation.p₀ Notation.X₀ Notation.c₀b_2 Notation.rH Notation.s₀b_2

variable (hK : MatOverL X.L (Cfc).K) (hO : MatOverL X.L Y.O.res.ι)
  (hN : ∀ b, CellNatural Y N R' X (Eb) (cellPassMap Y (PW) b)) (hper : 1 < period)
  (hNe : CellNatural Y N R' X (Eb) (CellWordCode.eOf (KW))) (hNm : CellNatural Y N R' X (Eb) (CellWordCode.muOf (KW)))
  (hNu : CellNatural Y N R' X (Eb) (CellWordCode.uOf (KW))) (zs : N.τ) (hZ : N.G.code zs = (zWordCode Y).codeR)
  (hF : CentreCopyField Y N R' (zWordCode Y) zs hZ X) (rest : CellBentRest Y Np R' X E hK hO zs hZ hF)

open scoped Notation.Ob Notation.Ab Notation.CuI_dW Notation.ExtCY_2 Notation.EActY Notation.EDagY Notation.cw
  Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.StrandY_2 Notation.Bw Notation.BB
  Notation.PhiV Notation.C₀ Notation.snake_b Notation.SWB Notation.cupW

set_option hygiene false in
local notation "Ib" => X.fusedInputs (Eb).srt (Eb).readerL (Eb).readerLaws

open scoped Notation.yE_RCo Notation.TLo


set_option hygiene false in
local notation "SumWY" => cellWireCell_sum_rU_rQ Y N R' X (Eb) hK hO (KW) hNe hNm hNu (Ob) (Ab) (p₀) (X₀) (c₀b)
  (s₀b) Unit
  (Rb).unitIncZ (hostDB Y) (cellBlockRoot Y X) (Rb).unitSlotInc ⊤
  (obimod_cellWirePass₀ Y N R' X (Eb) hK hO (KW) (PW) (UL₀) hN hper (cellSrcU_hom Y Np hper)
    (cellSrcU_dual_hom Y Np hper) (cellSrcUL_emb Y X))
  (obimod_cellWireCross₀ Y N R' X (Eb) hK hO (KW) (PW) (UL₀) hN hper (cellSrcU_hom Y Np hper)
    (cellSrcU_dual_hom Y Np hper) (cellSrcUL_emb Y X) hNe) rest.hcd rest.hQs
  (RecordDatum.unitIncZ_central (lawsb)) (RecordDatum.unitIncZ_star (lawsb)) (RecordDatum.unitIncZ_idem (lawsb))
  (RecordDatum.unitIncZ_letter (lawsb)) (cellBlockRoot_spec Y X) (bent_hstabm Y N R' (KW) X (Eb) hK hO)
  (bent_hstabc Y N R' (zWordCode Y) zs hZ X (Eb) hK hO hF (cellBlockRoot Y X))
  (bent_hstabs_host Y Np R' X E hK hO (zWordCode Y) zs hZ hF)
  (RecordDatum.slotAction_unitIncZ (lawsb) ⊤) (RecordDatum.unitSlotInc_surj (R := Rb) ⊤)

open scoped Notation.cSY Notation.eV

set_option maxHeartbeats 4700000 in
/-- **The opened chart at a position takes the unit there to the cut cup** (Section 15): with the
realized position of the cell the cut of the empty identity by a central `x`, `Φ_v ∘ U_v = b c · cup_W ∘ r(g · x)`,
`g` the permutation of `v`, `b` the scale of the unit of the host and `c` the value `c_S²` in the field of the
record. -/
theorem cellBent_unitChart_at {x : (Rn).Reg → X.L.K} (hxc : (Rn).IsCentral x)
    (hpx : realNat Y N R' X (Eb) hK hO (cellPosAW Y) (cellPosAW_actual Y) =
      RecordDatum.ocut (Rn) x (RecordDatum.oid (X.adjoinWireDatum_laws (Eb) false) (cellWord Y N R' X (Eb) (𝟙_ _))))
    (v : (CuI).vacua.V)
    (hH : (CuI).vacua.host v = [dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW]) :
    ∃ c : X.L.K, X.L.complexEmbedding c = (cSY) * (cSY) ∧
      RecordDatum.ocomp (lawsb) (RecordDatum.ocast (Rb) hH.symm rfl (PhiV)) ((CuI).vacua.unit v) =
        (X.ι (KW).b_field.choose * c) • RecordDatum.ocomp (lawsb) (cupW) (RecordDatum.rmulO (lawsb) (eV)) := by
  have cert := realNat_unit_cellPhi Y N R' X (Eb) hK hO (cupWire_actual Y)
    (X.adjoinWireDatum_pivotalBends' (Eb) false) (capAdjWire_actual Y) hxc hpx
  let c := cert.choose
  have hb := cert.choose_spec.2
  refine ⟨c, cert.choose_spec.1, ?_⟩
  have hcupO := RecordDatum.obimod_ocup (lawsb) (X.cellWireLetter R' (Eb) false)
  have hcupT := RecordDatum.otwist_ocup (laws := lawsb) ((Ob).shift v) (X.cellWireLetter R' (Eb) false)
  have h0 := cellBent_hcol_of_base Y Np R' X E hK hO hN hper hNe hNm hNu zs hZ hF rest v hH hcupO hcupT
    (κ' := Unit) (fun _ => uH) (fun _ => (X.ι (KW).b_field.choose * c) • x) (fun _ => by kernel_exact hb) ()
  kernel_exact h0.trans (scale_after_twist (lawsb) ((Ob).shift v) (X.ι (KW).b_field.choose * c) x (cupW))

set_option maxHeartbeats 3600000 in
/-- **The cut units at a position sum to the unit there** (Section 15): the copies of the centre sum to the
unit of the host at the base, so the cut units sum to the projected unit, which is the unit. -/
theorem cell_sum_words (hX : (CuI).vacua.RecordLaws) (v : (CuI).vacua.V) :
    letI : Fintype ((CuI).vacua.ι v) := inferInstanceAs (Fintype (Fin ((Rb).slots (Sum.inr zs))))
    ∑ k, (CuI).vacua.rU v ≫ (CuI).vacua.rQ v k = (CuI).vacua.rU v := by
  letI : Fintype ((CuI).vacua.ι v) := inferInstanceAs (Fintype (Fin ((Rb).slots (Sum.inr zs))))
  have hsum : ∑ k, (CuI).vacua.rU v ≫ (CuI).vacua.rQ v k =
      (CuI).vacua.rU v ≫ (CuI).vacua.rE v := by
    kernel_exact (SumWY) (sum_centreCopy_eq_hostUnit Y N R' X (Eb) hK hO hF) v
  exact hsum.trans (hX.unit_supp v)

set_option maxHeartbeats 3400000 in
/-- **The turned actions of the cut units sum to right multiplications, from the unit chart**
(Lemmas 15.16 and 15.17): if
the cut units sum to the unit and the opened chart takes the unit to `b c · cup_W ∘ r(g · x)`, the two sums of
`cellBent_cutUnits_sums` hold with the scalar `c`. -/
theorem cellBent_cutUnits_after_units (hX : (CuI).vacua.RecordLaws)
    (hNB : ∀ b x, CellNatural Y N R' X (Eb) (blockPassMap Y b x)) (hNC : ∀ b, CellNatural Y N R' X (Eb) (cellChart Y b))
    (hNS : ∀ b, CellNatural Y N R' X (Eb) (𝟙 (StrandY b).obj))
    (hNX : ∀ x b, CellNatural Y N R' X (Eb) ((StrandY x).pass (blockWord Y b)))
    {x : (Rn).Reg → X.L.K} (hxc : (Rn).IsCentral x)
    (v : (CuI).vacua.V)
    (hH : (CuI).vacua.host v = [dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW])
    [Fintype ((CuI).vacua.ι v)]
    (hsumW : ∑ k, (CuI).vacua.rU v ≫ (CuI).vacua.rQ v k = (CuI).vacua.rU v)
    (c : X.L.K) (hunit :
      RecordDatum.ocomp (lawsb) (RecordDatum.ocast (Rb) hH.symm rfl (PhiV)) ((CuI).vacua.unit v) =
        (X.ι (KW).b_field.choose * c) • RecordDatum.ocomp (lawsb) (cupW) (RecordDatum.rmulO (lawsb) (eV))) :
      ∑ k, copyStateAct (RecordDatum.wordRd (lawsb) (cellTurnedScale Y X • (CuI).vacua.turnedSideRU (BB) v hH))
          ((CuI).vacua.rU v ≫ (CuI).vacua.rQ v k) =
        RecordDatum.wordRd (lawsb) ((cellTurnedScale Y X * (X.ι (KW).b_field.choose * c)) •
          (RecordDatum.otensor (lawsb) (RecordDatum.oid (lawsb) [dW]) (RecordDatum.rmulO (lawsb) (eV)) :
            (Rb).OMap [dW] [dW])) ∧
      ∑ k, (ρ_ (⟨[(Rb).dual dW]⟩ : RecordDatum.WordCat (lawsb))).inv ≫
          ((⟨[(Rb).dual dW]⟩ : RecordDatum.WordCat (lawsb)) ◁ ((CuI).vacua.rU v ≫ (CuI).vacua.rQ v k)) ≫
          RecordDatum.wordRd (lawsb) (cellTurnedScale Y X • (CuI).vacua.turnedSideLU (BB) v hH) =
        RecordDatum.wordRd (lawsb) ((cellTurnedScale Y X * (X.ι (KW).b_field.choose * c)) •
          (RecordDatum.otensor (lawsb) (RecordDatum.rmulO (lawsb) (eV)) (RecordDatum.oid (lawsb) [(Rb).dual dW]) :
            (Rb).OMap [(Rb).dual dW] [(Rb).dual dW])) := by
  have hpivN : (Rn).PivotalBends' := X.adjoinWireDatum_pivotalBends' (Eb) false
  have hl := X.bendWirePair_laws R' (Eb) (snake_b) hpivN rfl
  have hBo : (BB).Obimod := by
    kernel_exact cellBentInputsBP_obimod Y Np R' X E hK hO hN hper hNe hNm hNu zs hZ hF rest hNB hNC
  have hc₀ : (Rb).OBimod (lawsb) ((Ob).mapAt (lawsb) (cellCross Y N R' X (Eb) hK hO true false) v) :=
    cellCrossAt_obimod (Y := Y) (R' := R') (X := X) (E := E) (hK := hK) (hO := hO) (hNX := hNX true false) (v := v)
  have hΦ₀ := RecordDatum.obimod_ocomp (RecordDatum.obimod_pairMidO (laws := lawsb) dW (BB).hdd)
    (RecordDatum.obimod_ocomp (RecordDatum.obimod_otensor (hBo.chart v false) (hBo.chart v true)) hc₀)
  have hΦ := RecordDatum.obimod_ocast (R := Rb) (laws := lawsb) hH.symm rfl hΦ₀
  have hcupO := RecordDatum.obimod_ocup (lawsb) (X.cellWireLetter R' (Eb) false)
  have hel := fun k => cellBent_turned_element Y Np R' X E hK hO hN hper hNe hNm hNu zs hZ hF rest hX hNB hNC hNS
    hNX (cupWire_actual Y) hpivN (X.bendWirePairW R' (Eb) (snake_b)) hl.1 v k hH
  have hsum := RecordDatum.RecordVacua.sum_cutUnits_of_word (X := (CuI).vacua) v hsumW
  have he : (Rb).IsCentral (eV) := PhaseMember.isCentral_slotAction (lawsb) ((Ob).shift v) hxc
  exact ⟨RecordDatum.RecordVacua.cutUnits_turnedR_sum_cup hBo (cellTurnedScale Y X) v hH
      (X.bendWirePairW R' (Eb) (snake_b)) hl.1 hcupO hl.2.2.2 _ hΦ (fun k => (hel k).1) hsum _ he hunit,
    RecordDatum.RecordVacua.cutUnits_turnedL_sum_cup hBo (cellTurnedScale Y X) v hH
      (X.bendWirePairW R' (Eb) (snake_b)) hl.1 hcupO hl.2.2.2 _ hΦ (fun k => (hel k).2) hsum _ he hunit⟩

end RNatCell

end Bent

end SymPlGH.Evaluation.Odd.Record
