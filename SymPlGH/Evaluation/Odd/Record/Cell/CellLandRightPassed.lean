module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCutUnitTurnedPinnedR
public import SymPlGH.Evaluation.Odd.Record.LandOfPinnedCopy
public import SymPlGH.Evaluation.Odd.Record.RightTurnedPassed
public import SymPlGH.Evaluation.Odd.Record.LandOfPinnedRange
public import SymPlGH.Evaluation.Odd.Record.LetterCableState
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCable
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCoherence
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireProjRule
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireLaws
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The carried right turned operator of the host of the cell lands through the passages of the copy (Lemma 15.17)

Lemma 15.17 (reading the diagonal at the common reference: the copies pass the letters,
`r_(B,S)(j_i ⊗ 1_S) = 1_S ⊗ ĵ_i`, `r_(B̂,Sᵛ)(ĵ_i ⊗ 1_(Sᵛ)) = 1_(Sᵛ) ⊗ j_i`), Lemma 15.17 (the right
action on `dᵛ` carried back through `d`), Lemma 15.18.

`RNatCell.cellBent_RCo_pinned`: **carried through `d`, the right action of the cut unit is pinned on the pair word**,
`RCo k = ξ Σ_((h, h'), s) α_g (F_s w(h, h') R_h) α_g⁻¹ ⊗ Q_(h', s)`, when the passages of the host through `d` and `dᵛ`
pass the copy of the centre and the pair action `G₂` is pinned. `G₂` is the realization of `g₂ = cab ≫ α ≫ (W ◁
cellSideLU)` on `Host ⊗ W Wᵛ` (`RNatCell.heq_pairAct_realNat`, through `letterCable_hostCable` and
`heq_realNat_cellSideLU_base`), so its pinned readings are those of `g₂`. `RNatCell.cellBent_landR_passed`: **the
carried right operator `RCo k` of `copyMemberOps_of_land` fixes the copy `(L_(c₀) ⊗ (A ⊗ B)) Θ` of a reader `Θ` in the
range of `K₀ D`**, when the passages of the host through `d` and `dᵛ` pass the copy of the centre at `j = g⁻¹ · k`
(`cellWirePass₀_centreCopy_cell` at the cell's own codes) and the realization of the pair action `G₂ = (1_d ⊗ S₀) P_(d
dᵛ)` (`P` the cable of the host passages) is pinned, together with the pin selection, the column readings through `A ⊗
B`, the idempotence of the place cut, its commutation with `K₀` and the twisted pins commuting with the twisted right
multiplications on `M K₀ D`: carried through `d`, the right action of the cut unit on `dᵛ` is the twisted left action of
the copy on the pair word through `G₂` (`RecordDatum.rightCutOp_unitValC_otwist_stateActRO_of_passes`), which is pinned
(`RecordDatum.unitValC_stateActO_pinnedCopy`) and lands (`land_of_pinnedCopyJ_whole`). The pinned form of `G₂` follows
from a realization of the pair action (`RNatCell.unitValC_pairAct_pinned_of_heq`).

`RNatCell.cellBent_landR_transported`: **with the transported pairing on a piece**, `RCo k = ξ Σ α_g (F_s w(h, π h')
R_h) α_g⁻¹ ⊗ Q_(h', s)` (the column leg of the copy read at the transported index of the piece, Lemma 15.17), the
carried right operator fixes `M Θ` from the pin selection on `M Θ`, the transported agreement
`(L ⊗ (σ_(π k) − σ'_k)) Θ = 0`, the place cut fixing `Θ` and the commutation of the twisted pins on `M Θ`
(`land_of_pinnedCopyJ_transported`).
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
open scoped Kronecker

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
  (E : X.ExtendedReaders)

open scoped Notation.Eb Notation.Rb_2 Notation.lawsb_2 Notation.RLaws_2 Notation.Cfc Notation.srcD Notation.HostY
  Notation.LObjY Notation.AlphY Notation.CTY Notation.KW Notation.PW Notation.hWW Notation.eH Notation.mH Notation.uH
  Notation.Rn_2 Notation.TPk Notation.W0 Notation.UL₀ Notation.p₀ Notation.X₀ Notation.c₀b Notation.rH Notation.s₀b

variable (hK : MatOverL X.L (Cfc).K) (hO : MatOverL X.L Y.O.res.ι)
  (hN : ∀ b, CellNatural Y N R' X (Eb) (cellPassMap Y (PW) b)) (hper : 1 < period)
  (hNe : CellNatural Y N R' X (Eb) (CellWordCode.eOf (KW))) (hNm : CellNatural Y N R' X (Eb) (CellWordCode.muOf (KW)))
  (hNu : CellNatural Y N R' X (Eb) (CellWordCode.uOf (KW))) (zs : N.τ) (hZ : N.G.code zs = (zWordCode Y).codeR)
  (hF : CentreCopyField Y N R' (zWordCode Y) zs hZ X) (rest : CellBentRest Y Np R' X E hK hO zs hZ hF)

open scoped Notation.Ob Notation.Ab Notation.CuI_dW Notation.ExtCY_2 Notation.EActY Notation.EDagY Notation.cw
  Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.StrandY_2 Notation.Bw Notation.BB
  Notation.HB Notation.wT Notation.jk

set_option hygiene false in
local notation "Fs" s:max => (show Matrix (Rb).Reg (Rb).Reg ℂ from
  frobRight (Cd.compMul R'.ι) ((Cfc).K * pairPinCol Y.O.res (cellPairEquiv Y s)))

open scoped Notation.Bc Notation.Cc Notation.Y1 Notation.Y2_Y12 Notation.αv_βv_etc Notation.PhiV Notation.yE_RCo

set_option hygiene false in
local notation "x2" => ([dW, (Rb).dual dW] : List (Fin (Rb).letters))

/-- **A letter before two words is the letter before any word equal to their concatenation.** -/
theorem singleton_append_append_eq {α : Type} (a : α) (l m h : List α) (hH : h = l ++ m) :
    ([a] ++ l) ++ m = [a] ++ h := by
  rw [hH, List.append_assoc]

set_option maxRecDepth 8192 in
set_option hygiene false in
local notation "S0L" => (RecordDatum.ocast (Rb) (singleton_append_append_eq ((Rb).dual dW)
      [dW, (Rb).dual dW, dW, (Rb).dual dW] [dW, (Rb).dual dW, dW, (Rb).dual dW] _ hH) rfl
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
          [(Rb).dual dW]))

set_option hygiene false in
local notation "G2" => (RecordDatum.ocomp (lawsb) (RecordDatum.otensor (lawsb) (RecordDatum.oid (lawsb) [dW]) (S0L))
  (RecordDatum.letterCable (lawsb) (eH) (p₀) (x2)))

open scoped Notation.eJ

set_option hygiene false in
local notation "QJ" => fun (h' : (zWordCode Y).codeR.H) (s : oneSlotPt S) =>
  (HMul.hMul (α := Matrix (WordIdx (Rb).letterDim (x2))
      (WordIdx (Rb).letterDim ((CuI).vacua.host v ++ (x2))) ℂ)
    (β := Matrix (WordIdx (Rb).letterDim ((CuI).vacua.host v ++ (x2)))
      (WordIdx (Rb).letterDim (x2)) ℂ)
    (γ := Matrix (WordIdx (Rb).letterDim (x2)) (WordIdx (Rb).letterDim (x2)) ℂ) (PG₂ s)
    (RecordDatum.colExt (x2) (Matrix.of fun
      (z : WordIdx (Rb).letterDim (((AlphY).rword (HostY).obj).map (cw)))
      (_ : WordIdx (Rb).letterDim []) =>
        (zWordCode Y).rangeIso (cellPairEquiv Y s, wireEquiv Y N R' X (Eb) ((AlphY).rword (HostY).obj) z)
          h'))).submatrix (eJ) (eJ)

set_option maxHeartbeats 8000000 in
/-- **The pair action is pinned when it is a realization** (Lemma 15.17): if `G₂` is, up to its words, the
realization of an actual map `g₂` of the cell, its value is the sum over the pins of `F_s` beside the pinned readings
of `g₂`. -/
theorem unitValC_pairAct_pinned_of_heq (v : (CuI).vacua.V)
    (hH : (CuI).vacua.host v = [dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW])
    {U W : Detectors.Alpha.AWords (LObjY)} (g₂ : U ⟶ W) (hg₂ : g₂.hom ∈ (EActY).actual)
    (hu₂ : (CuI).vacua.host v ++ (x2) = cellWord Y N R' X (Eb) U) (hv₂ : (x2) = cellWord Y N R' X (Eb) W)
    (hG : HEq (G2) (realNat Y N R' X (Eb) hK hO g₂ hg₂)) :
    (Rb).unitValC (lawsb) (G2) = ∑ s : oneSlotPt S, Fs s ⊗ₖ
      ((Matrix.of fun z y => pairReadAll Y g₂ (s, z) (s, y)).submatrix (cellWordEquiv Y N R' X (Eb) W)
        (cellWordEquiv Y N R' X (Eb) U)).submatrix
          (Equiv.cast (congrArg (WordIdx (Rb).letterDim) hv₂))
          (Equiv.cast (congrArg (WordIdx (Rb).letterDim) hu₂)) :=
  RecordDatum.unitValC_kron_of_heq (lawsb) hu₂ hv₂ hG _ _
    (unitValC_realNat_eq_sum_pairReadAll Y N R' X (Eb) hK hO hg₂)

open scoped Notation.YB Notation.CBaseY Notation.W2_cab_etc Notation.hg2

/-- A realization in the coordinates transported along identifications of words is the realization, up to the
words. -/
theorem heq_realNatAt_cast_trans {U W : Detectors.Alpha.AWords (LObjY)} (g : U ⟶ W) (hg : g.hom ∈ (EActY).actual)
    {x x' y y' : List (Fin (Rn).letters)} (hx : x = x') (hy : y = y')
    (ex : WordIdx (Rn).letterDim x' ≃ Fine.wordTy (YB) ((CBaseY) U))
    (ey : WordIdx (Rn).letterDim y' ≃ Fine.wordTy (YB) ((CBaseY) W)) :
    HEq (realNatAt Y N R' X (Eb) hK hO g hg ((Equiv.cast (congrArg (WordIdx (Rn).letterDim) hx)).trans ex)
      ((Equiv.cast (congrArg (WordIdx (Rn).letterDim) hy)).trans ey))
      (realNatAt Y N R' X (Eb) hK hO g hg ex ey) := by
  subst hx hy
  exact HEq.rfl

/-- **A realization in the coordinates of the juxtaposed words is the realization**, up to the words. -/
theorem heq_realNatAt_jSrc {U V V' W' : Detectors.Alpha.AWords (LObjY)} (g : U ⊗ V ⟶ V' ⊗ W')
    (hg : g.hom ∈ (EActY).actual) :
    HEq (realNatAt Y N R' X (Eb) hK hO g hg (jSrc Y N R' X (Eb) U V) (jSrc Y N R' X (Eb) V' W'))
      (realNat Y N R' X (Eb) hK hO g hg) := by
  have h1 := appendIdx_cellWordEquiv Y N R' X (Eb) U V
  have h2 := appendIdx_cellWordEquiv Y N R' X (Eb) V' W'
  have e : realNatAt Y N R' X (Eb) hK hO g hg (jSrc Y N R' X (Eb) U V) (jSrc Y N R' X (Eb) V' W') =
      realNatAt Y N R' X (Eb) hK hO g hg
        ((Equiv.cast (congrArg (WordIdx (Rn).letterDim) (List.map_append (f := cw)
          (l₁ := (AlphY).rword U) (l₂ := (AlphY).rword V)).symm)).trans (cellWordEquiv Y N R' X (Eb) (U ⊗ V)))
        ((Equiv.cast (congrArg (WordIdx (Rn).letterDim) (List.map_append (f := cw)
          (l₁ := (AlphY).rword V') (l₂ := (AlphY).rword W')).symm)).trans
            (cellWordEquiv Y N R' X (Eb) (V' ⊗ W'))) :=
    congrArg₂ (fun a b => realNatAt Y N R' X (Eb) hK hO g hg a b) h1 h2
  exact (heq_of_eq e).trans (heq_realNatAt_cast_trans (Y := Y) (R' := R') (X := X) (E := E) (hK := hK) (hO := hO) g hg
    (List.map_append (f := cw) (l₁ := (AlphY).rword U) (l₂ := (AlphY).rword V)).symm
    (List.map_append (f := cw) (l₁ := (AlphY).rword V') (l₂ := (AlphY).rword W')).symm
    (cellWordEquiv Y N R' X (Eb) (U ⊗ V)) (cellWordEquiv Y N R' X (Eb) (V' ⊗ W')))

set_option maxHeartbeats 8000000 in
/-- **The pair action is the realization of the cable followed by the turned right actions on `Wᵛ` beside `W`**
(Lemma 15.17): `(1_d ⊗ S₀) P_(d dᵛ)` is, up to its words, the realization of
`g₂ = cab ≫ α ≫ (W ◁ cellSideLU)`. -/
theorem heq_pairAct_realNat (hNB : ∀ b x, CellNatural Y N R' X (Eb) (blockPassMap Y b x))
    (hNC : ∀ b, CellNatural Y N R' X (Eb) (cellChart Y b))
    (hNE : ∀ b, CellNatural Y N R' X (Eb) (𝟙 (blockWord Y b)))
    (hcup : cupWire Y ∈ (EActY).actual) (hpiv : (Rn).PivotalBends') (v : (CuI).vacua.V)
    (hH : (CuI).vacua.host v = [dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW])
    (hu₂ : (CuI).vacua.host v ++ (x2) = cellWord Y N R' X (Eb) ((HostY).obj ⊗ (W2)))
    (hv₂ : (x2) ++ (CuI).vacua.host v = cellWord Y N R' X (Eb) ((W2) ⊗ (HostY).obj))
    (hl₂ : [(Rb).dual dW] ++ (CuI).vacua.host v = cellWord Y N R' X (Eb) (wireListWord Y [false] ⊗ (HB))) :
    HEq (G2) (realNat Y N R' X (Eb) hK hO (g2) (hg2)) := by
  have hT := hostCable_actual Y (KW) (PW) [true, false]
  have hLU := cellSideLU_actual Y hcup
  have hW : (wireLetterWord Y true ◁ cellSideLU Y).hom ∈ (EActY).actual := (EActY).whiskerLeft_mem _ hLU
  have hψ : ((α_ (wireLetterWord Y true) (wireListWord Y [false]) (HostY).obj).hom ≫
      (wireLetterWord Y true ◁ cellSideLU Y)).hom ∈ (EActY).actual :=
    (EActY).comp_mem ((EActY).associator_mem _ _ _) hW
  have s1 := ocomp_realNat Y N R' X (Eb) hK hO hT hψ
  have s2 := realNat_assoc_comp Y N R' X (Eb) hK hO hW hψ
  have h1 : InducedCategory.Hom.hom (𝟙 (wireLetterWord Y true)) ∈ (EActY).actual := (EActY).id_mem _
  have s3 := (realNat_of_eq Y N R' X (Eb) hK hO (MonoidalCategory.id_tensorHom _ _).symm hW
    (actual_tensorHom_cell Y h1 hLU)).trans (realNat_tensorHom Y N R' X (Eb) hK hO h1 hLU)
  have s4 := realNat_id_wireLetter Y N R' X (Eb) hK hO true h1
  have hpt := obimod_cellBlockPass Y N R' X (Eb) hK hO true false (hNB true false)
  have hct := obimod_realNat Y N R' X (Eb) hK hO (cellChart_actual Y true) (hNC true)
  have hef := obimod_realNat Y N R' X (Eb) hK hO (g := 𝟙 (blockWord Y false)) ((EActY).id_mem _) (hNE false)
  have hS0LU := (RecordDatum.heq_ocast (R := Rb) (u' := [(Rb).dual dW] ++ (CuI).vacua.host v)
    (v' := [(Rb).dual dW]) (by rw [hH]; rfl) rfl _).trans
    (heq_realNat_cellSideLU_base Y N R' X (Eb) hK hO hcup hpiv hpt hct hef).symm
  have hgA : HEq (RecordDatum.otensor (lawsb) (RecordDatum.oid (lawsb) [dW]) (S0L))
      (RecordDatum.otensor (RLaws) (realNat Y N R' X (Eb) hK hO (𝟙 (wireLetterWord Y true)) h1)
        (realNat Y N R' X (Eb) hK hO (cellSideLU Y) hLU)) :=
    RecordDatum.heq_otensor (R := Rb) (laws := lawsb) rfl rfl hl₂ rfl
      ((RecordDatum.heq_oid (R := Rb) (laws := lawsb) rfl).trans (heq_of_eq s4.symm)) hS0LU
  have hgB : HEq (RecordDatum.otensor (RLaws) (realNat Y N R' X (Eb) hK hO (𝟙 (wireLetterWord Y true)) h1)
      (realNat Y N R' X (Eb) hK hO (cellSideLU Y) hLU))
      (realNat Y N R' X (Eb) hK hO (wireLetterWord Y true ◁ cellSideLU Y) hW) :=
    (RecordDatum.heq_ocast _ _ _).symm.trans (heq_of_eq s3.symm)
  have hgC : HEq (realNat Y N R' X (Eb) hK hO (wireLetterWord Y true ◁ cellSideLU Y) hW)
      (realNat Y N R' X (Eb) hK hO ((α_ (wireLetterWord Y true) (wireListWord Y [false]) (HostY).obj).hom ≫
        (wireLetterWord Y true ◁ cellSideLU Y)) hψ) :=
    (RecordDatum.heq_ocast _ _ _).symm.trans (heq_of_eq s2.symm)
  have hL := letterCable_hostCable Y N R' X (Eb) hK hO (KW) (PW) (p₀)
    (fun b => cellWirePass₀_cellWireLetter Y N R' X (Eb) hK hO (KW) (PW) (UL₀) b) [true, false]
  have hbend := letterCable_bendDatum_eq (N := N) (R' := R') (X := X) (E := Eb) (eH) (p₀) (x2)
  have hf : HEq (RecordDatum.letterCable (lawsb) (eH) (p₀) (x2)) (realNat Y N R' X (Eb) hK hO (cab) hT) :=
    (heq_of_eq (hbend.trans hL)).trans (heq_realNatAt_jSrc (Y := Y) (R' := R') (X := X) (E := E) (hK := hK) (hO := hO)
      (cab) hT)
  exact (RecordDatum.heq_ocomp (R := Rb) (laws := lawsb) hu₂ hv₂ rfl (hgA.trans (hgB.trans hgC)) hf).trans
    (heq_of_eq s1)

end RNatCell

end Bent

end SymPlGH.Evaluation.Odd.Record
