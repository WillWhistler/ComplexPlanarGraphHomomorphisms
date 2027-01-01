module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellBlockScalarsElement
public import SymPlGH.Evaluation.Odd.Record.Member.MemberCopyOver
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentTurnedRealized
public import SymPlGH.Evaluation.Odd.Record.VerificationInvariants
public import SymPlGH.Evaluation.Odd.Record.OneLetterPinnedRight
public import SymPlGH.Evaluation.Odd.Record.PositionTwistedRefPin
public import SymPlGH.Evaluation.Odd.Record.RightMiddleData
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The right blocks of the cut units before the carry, at a live member, from the left witness
(Lemmas 15.16 and 15.17)

Lemma 15.17 (the right action on `dᵛ`), Lemma 15.17 (the right
action of the vacuum block through the host product; one module law of the whole host serves every block),
Lemma 15.16 (the realized units cut by the position).

Write `B_i = ξ a'(y_i ⊗ 1)` for the right operator of the block `i` on `dᵛ` before the carry `C` through `d`, and
`V = (1 ⊗ (A ⊗ B))((L_e ⊗ 1) Θ)` for the copy of the cut reader.

* `RNatCell.cellBent_carried_over`: the carried right blocks take a copy over the field to copies over the field;
  `RNatCell.cellBent_dual_copy_at`: the copies of the centre pass the dual wire letter and are fixed by the projection;
* `RNatCell.cellBent_right_middle_consumer`: from one left block fixing `V`, `Σ_i B_i = a (α F_o β ⊗ 1)` at the
  copied point pair `o`, the carried total `C(Σ_i B_i)` fixes `V` and the image of every carried block, the carried
  blocks are idempotent on their images and sum to `1` on `V`, and the carried total and blocks commute with the
  reference left multiplications, given the two sums of the cut units (`cellBent_cutUnits_sums`) and their block laws
  (`cellBent_turnedCutUnit_blocks`) (`RecordDatum.RecordVacua.right_middle_data` at the cell, the gap
  `gap_total_eq`).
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
open SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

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
  Notation.PhiV Notation.C₀ Notation.snake_b Notation.SWB Notation.cupW Notation.Ib Notation.yE_RCo
  Notation.TLo Notation.CopyCoords Notation.VCo Notation.LX Notation.HB Notation.wT Notation.PbS Notation.jk Notation.Fs
  Notation.Bc Notation.Cc Notation.αv_βv_etc Notation.HU Notation.Qv_2 Notation.Y2_Y12 Notation.Y1 Notation.x2

set_option hygiene false in
local notation "S0L" => RecordDatum.ocast (Rb) (by rw [hH]; rfl) rfl
      (RecordDatum.ocomp (lawsb) (RecordDatum.ocomp (lawsb) (RecordDatum.ocomp (lawsb)
        (RecordDatum.leftActDv (lawsb) dW (BB).hdd)
        (RecordDatum.otensor (lawsb) (cellChartRec Y N R' X (Eb) hK hO false) (RecordDatum.oid (lawsb) [(Rb).dual dW])))
          (RecordDatum.oadj (lawsb) (cellBlockPass Y N R' X (Eb) hK hO false false)))
        (RecordDatum.otensor (lawsb) (RecordDatum.ocomp (lawsb) (RecordDatum.ocomp (lawsb)
            (RecordDatum.leftActDv (lawsb) dW (BB).hdd)
            (RecordDatum.otensor (lawsb) (cellChartRec Y N R' X (Eb) hK hO true)
              (RecordDatum.oid (lawsb) [(Rb).dual dW])))
            (RecordDatum.oadj (lawsb) (cellBlockPass Y N R' X (Eb) hK hO true false)))
          (RecordDatum.oid (lawsb) [dW, (Rb).dual dW, dW, (Rb).dual dW])) :
        (Rb).OMap (([(Rb).dual dW] ++ [dW, (Rb).dual dW, dW, (Rb).dual dW]) ++ [dW, (Rb).dual dW, dW, (Rb).dual dW])
          [(Rb).dual dW])

set_option hygiene false in
local notation "G2" => RecordDatum.ocomp (lawsb) (RecordDatum.otensor (lawsb) (RecordDatum.oid (lawsb) [dW]) (S0L))
  (RecordDatum.letterCable (lawsb) (eH) (p₀) (x2))

open scoped Notation.eJ Notation.Bv

set_option hygiene false in
local notation "PP" => (Rb).wordPassC (lawsb) [dW]

open scoped Notation.eV

set_option maxHeartbeats 7300000 in
/-- **The right blocks before the carry from one left block** (Lemmas 15.16 and 15.17): with the realized position of
the cell the cut of the empty identity by a central `x`, and a left block `k_L` whose operator fixes `V`, there is a
scalar `a` with `Σ_i B_i = a (α F_o β ⊗ 1)` at the copied point pair `o`; the carried total fixes `V` and the image of
every carried block; the carried blocks are idempotent on their images and sum to `1` on `V`; the carried total and
every carried block commute with every reference left multiplication beside the identity. -/
theorem cellBent_right_middle_consumer (hX : (CuI).vacua.RecordLaws)
    (hNB : ∀ b x, CellNatural Y N R' X (Eb) (blockPassMap Y b x)) (hNC : ∀ b, CellNatural Y N R' X (Eb) (cellChart Y b))
    (hNS : ∀ b, CellNatural Y N R' X (Eb) (𝟙 (StrandY b).obj))
    (hNX : ∀ x b, CellNatural Y N R' X (Eb) ((StrandY x).pass (blockWord Y b)))
    (hcup : cupWire Y ∈ (EActY).actual) (hpiv : (Rn).PivotalBends')
    (Pr : ExactPairing (⟨[(Rb).dual dW]⟩ : RecordDatum.WordCat (lawsb)) ⟨[dW]⟩)
    (hε : Pr.evaluation' = RecordDatum.wordRd (lawsb) (RecordDatum.capDual (lawsb) dW (BB).hdd))
    {x : (Rn).Reg → X.L.K} (hxc : (Rn).IsCentral x)
    (hpx : realNat Y N R' X (Eb) hK hO (cellPosAW Y) (cellPosAW_actual Y) =
      RecordDatum.ocut (Rn) x (RecordDatum.oid (X.adjoinWireDatum_laws (Eb) false) (cellWord Y N R' X (Eb) (𝟙_ _))))
    (v : (CuI).vacua.V)
    (hH : (CuI).vacua.host v = [dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW])
    (c : X.L.K) [Fintype ((CuI).vacua.ι v)] [dv : DecidableEq ((CuI).vacua.ι v)]
    (hsums :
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
            (Rb).OMap [(Rb).dual dW] [(Rb).dual dW])))
    (hblk :
    (∀ i k,
      copyStateAct (RecordDatum.wordRd (lawsb) (cellTurnedScale Y X • (CuI).vacua.turnedSideRU (BB) v hH))
          ((CuI).vacua.rU v ≫ (CuI).vacua.rQ v i) ≫
        copyStateAct (RecordDatum.wordRd (lawsb) (cellTurnedScale Y X • (CuI).vacua.turnedSideRU (BB) v hH))
          ((CuI).vacua.rU v ≫ (CuI).vacua.rQ v k) =
      if i = k then copyStateAct (RecordDatum.wordRd (lawsb) (cellTurnedScale Y X • (CuI).vacua.turnedSideRU (BB) v hH))
          ((CuI).vacua.rU v ≫ (CuI).vacua.rQ v i) else 0) ∧
    (∀ i k,
      ((ρ_ (⟨[(Rb).dual dW]⟩ : RecordDatum.WordCat (lawsb))).inv ≫
          ((⟨[(Rb).dual dW]⟩ : RecordDatum.WordCat (lawsb)) ◁ ((CuI).vacua.rU v ≫ (CuI).vacua.rQ v i)) ≫
          RecordDatum.wordRd (lawsb) (cellTurnedScale Y X • (CuI).vacua.turnedSideLU (BB) v hH)) ≫
        ((ρ_ (⟨[(Rb).dual dW]⟩ : RecordDatum.WordCat (lawsb))).inv ≫
          ((⟨[(Rb).dual dW]⟩ : RecordDatum.WordCat (lawsb)) ◁ ((CuI).vacua.rU v ≫ (CuI).vacua.rQ v k)) ≫
          RecordDatum.wordRd (lawsb) (cellTurnedScale Y X • (CuI).vacua.turnedSideLU (BB) v hH)) =
      if i = k then (ρ_ (⟨[(Rb).dual dW]⟩ : RecordDatum.WordCat (lawsb))).inv ≫
          ((⟨[(Rb).dual dW]⟩ : RecordDatum.WordCat (lawsb)) ◁ ((CuI).vacua.rU v ≫ (CuI).vacua.rQ v i)) ≫
          RecordDatum.wordRd (lawsb) (cellTurnedScale Y X • (CuI).vacua.turnedSideLU (BB) v hH) else 0))
    {m : Type} (V : Matrix ((Rb).Reg × (Y12)) m ℂ) (kL : (CuI).vacua.ι v) (hi : (LX (TLo kL)) * V = V) :
    ∃ a : ℂ, (∑ i, Bv i = a • ((αv * (show Matrix (Rb).Reg (Rb).Reg ℂ from Fs (oneSlotRefPt S)) * βv) ⊗ₖ
      (1 : Matrix (Y2) (Y2) ℂ))) ∧
      RecordDatum.rightCutOp (PP) (∑ i, Bv i) * V = V ∧
      (∀ k, RecordDatum.rightCutOp (PP) (∑ i, Bv i) * ((RCo k) * V) = (RCo k) * V) ∧
      (∀ k, (RCo k) * ((RCo k) * V) = (RCo k) * V) ∧ (∑ k, (RCo k) * V = V) ∧
      ∀ G ∈ (Rb).refAlgebra (lawsb),
        RecordDatum.rightCutOp (PP) (∑ i, Bv i) * (G ⊗ₖ (1 : Matrix (Y12) (Y12) ℂ)) =
          (G ⊗ₖ (1 : Matrix (Y12) (Y12) ℂ)) * RecordDatum.rightCutOp (PP) (∑ i, Bv i) ∧
        ∀ k, (RCo k) * (G ⊗ₖ (1 : Matrix (Y12) (Y12) ℂ)) = (G ⊗ₖ (1 : Matrix (Y12) (Y12) ℂ)) * (RCo k) := by
  have he : (Rb).IsCentral (eV) := PhaseMember.isCentral_slotAction (lawsb) ((Ob).shift v) hxc
  have hr : (Rb).OBimod (lawsb) (RecordDatum.rmulO (lawsb) (eV)) := by
    rw [RecordDatum.rmulO_eq_ocut he]
    exact RecordDatum.obimod_ocut he (RecordDatum.obimod_oid (lawsb) [])
  have hBoR := obimod_smul (cellTurnedScale Y X * (X.ι (KW).b_field.choose * c))
    (RecordDatum.obimod_otensor hr (RecordDatum.obimod_oid (lawsb) [(Rb).dual dW]))
  have hBoL := obimod_smul (cellTurnedScale Y X * (X.ι (KW).b_field.choose * c))
    (RecordDatum.obimod_otensor (RecordDatum.obimod_oid (lawsb) [dW]) hr)
  have hgap := RecordDatum.gap_total_eq (laws := lawsb) dW [(Rb).dual dW] (RecordDatum.rmulO (lawsb) (eV))
    (cellTurnedScale Y X * (X.ι (KW).b_field.choose * c)) hBoR
  have hB : (BB).Obimod := by
    kernel_exact cellBentInputsBP_obimod Y Np R' X E hK hO hN hper hNe hNm hNu zs hZ hF rest hNB hNC
  have hv := fun k => cellBent_turnedSide_values_of_element Y Np R' X E hK hO hN hper hNe hNm hNu zs hZ hF rest hX
    hNB hNC hNS hNX hcup hpiv Pr hε v k hH (cellTurnedScale Y X)
  have hic := (congrArg (fun M => (LX M) * V) (hv kL).1).trans hi
  have h := RecordDatum.RecordVacua.right_middle_data hX hB (cellTurnedScale Y X) v hH
    ((CuI).vacua.obimod_unit v) (fun k => (CuI).vacua.obimod_Q v k) hblk.1 _ hBoL hsums.1 hblk.2 _ hBoR hsums.2 hgap
    V kL hic (fun k => Bv k) (fun k => (hv k).2)
  have hF₀ := position_twisted_eq_refPin Y R' X E hK hO hxc hpx ((Ob).shift v)
  refine ⟨X.L.complexEmbedding (cellTurnedScale Y X * (X.ι (KW).b_field.choose * c)),
    h.1.trans ((RecordDatum.middle_total_atUnit (laws := lawsb) _ _ _).trans ?_), h.2⟩
  kernel_exact congrArg (fun M => X.L.complexEmbedding (cellTurnedScale Y X * (X.ι (KW).b_field.choose * c)) •
    (M ⊗ₖ (1 : Matrix (Y2) (Y2) ℂ))) hF₀

set_option maxHeartbeats 2600000 in
/-- **The carried right blocks keep a copy over the field** (Lemma 15.17): each `C(B_k) V` is over the field
when `V` is. -/
theorem cellBent_carried_over (hX : (CuI).vacua.RecordLaws)
    (hNB : ∀ b x, CellNatural Y N R' X (Eb) (blockPassMap Y b x)) (hNC : ∀ b, CellNatural Y N R' X (Eb) (cellChart Y b))
    (hNS : ∀ b, CellNatural Y N R' X (Eb) (𝟙 (StrandY b).obj))
    (hNX : ∀ x b, CellNatural Y N R' X (Eb) ((StrandY x).pass (blockWord Y b)))
    (hcup : cupWire Y ∈ (EActY).actual) (hpiv : (Rn).PivotalBends')
    (Pr : ExactPairing (⟨[(Rb).dual dW]⟩ : RecordDatum.WordCat (lawsb)) ⟨[dW]⟩)
    (hε : Pr.evaluation' = RecordDatum.wordRd (lawsb) (RecordDatum.capDual (lawsb) dW (BB).hdd))
    (v : (CuI).vacua.V)
    (hH : (CuI).vacua.host v = [dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW])
    {m : Type} {V : Matrix ((Rb).Reg × (Y12)) m ℂ} (hV : MatOverL X.L V) :
    ∀ k, MatOverL X.L ((RCo k) * V) := by
  have hBo : (BB).Obimod := by
    kernel_exact cellBentInputsBP_obimod Y Np R' X E hK hO hN hper hNe hNm hNu zs hZ hF rest hNB hNC
  intro k
  have hf := RecordDatum.obimod_stateActRO
    (RecordDatum.obimod_ocomp ((CuI).vacua.obimod_Q v k) ((CuI).vacua.obimod_unit v))
    (RecordDatum.RecordVacua.obimod_turnedSideL hBo (cellTurnedScale Y X) v k hH)
  have hv := (cellBent_turnedSide_values_of_element Y Np R' X E hK hO hN hper hNe hNm hNu zs hZ hF rest hX hNB
    hNC hNS hNX hcup hpiv Pr hε v k hH (cellTurnedScale Y X)).2
  exact MatOverL.carried_image [dW] hf (Bv k) hv hV

/-- **The copies of the centre pass the dual wire letter and are fixed by the projection of the host** (Lemma 15.17):
the two copy premises of the pinned right block at every label `k`. -/
theorem cellBent_dual_copy_at (v : (CuI).vacua.V)
    (hcopy : ∀ c, X.WireLetter R' (Eb) c → ∀ i, RecordDatum.ocomp (lawsb) ((p₀) c)
      (RecordDatum.otensor (lawsb) ((c₀b) i) (RecordDatum.oid (lawsb) [c])) =
        RecordDatum.otensor (lawsb) (RecordDatum.oid (lawsb) [c]) ((c₀b) i)) :
    (∀ k : (CuI).vacua.ι v, RecordDatum.ocomp (lawsb) ((p₀) ((Rb).dual dW))
        (RecordDatum.otensor (lawsb) ((c₀b) (jk)) (RecordDatum.oid (lawsb) [(Rb).dual dW])) =
      RecordDatum.otensor (lawsb) (RecordDatum.oid (lawsb) [(Rb).dual dW]) ((c₀b) (jk))) ∧
    (∀ k : (CuI).vacua.ι v, RecordDatum.ocomp (lawsb) (eH) ((c₀b) (jk)) = (c₀b) (jk)) :=
  ⟨fun k => hcopy ((Rb).dual dW) (Or.inl rfl) (jk), fun k => (rest.hcd (jk)).c_e⟩

end RNatCell

end Bent

end SymPlGH.Evaluation.Odd.Record
