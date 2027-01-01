module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegCommRealize
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeTurnedLegCommR
public import SymPlGH.Evaluation.Odd.Chains.MidActRightComm
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The whole turned right action of the host of the cell commutes with a realized left leg (Lemmas 15.17 and 15.18)

Lemma 15.17 (the left leg of `J` acts by the
left action on `S`), Lemma 15.17 (the host acts on the second letter by its whole turned right action),
Lemma 15.18.

The mirror of the left law. A commutation `α⁻¹ (l ▷ B) A = (X ◁ A) l` of a right action `A` and a left action `l` over
the alphabet of the cell is realized at the record as the square `A₁ (g₁ ⊗ 1) = g₁ (1 ⊗ A₁)` of the realizations
(`RNatCell.realNat_rightLeft_osquare`). The turned right action of the host on `dᵛ`, the two blocks in turn after a
host map, commutes with a left leg commuting with the turned right actions of both blocks
(`RNatCell.cellSideL_rightLeftComm`). At vacua with realized block data the whole turned right action then commutes
with the twisted realization of the leg (`RNatCell.wholeTurnedL_rightLeftComm_realNat`); for the left leg of a chart
with `LegsCrossBlocksL` this is `RNatCell.wholeTurnedL_legComm_realNat`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RNatCell

open SymPlGH.Even.Record

open scoped Notation.Rn Notation.RLaws Notation.LObjY Notation.EActY

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

open scoped Notation.Rb_3 Notation.lawsb_3 Notation.dW_2 Notation.HB Notation.wT


/-- **A commutation of a right and a left action over the alphabet of the cell is realized as a square of opened
maps** (Lemma 15.17): for `α⁻¹ (l ▷ B) A = (X ◁ A) l` with `N` a word whose realized identity
is the opened identity, the realizations `A₁`, `g₁` (along the record words) satisfy `A₁ (g₁ ⊗ 1) = g₁ (1 ⊗ A₁)` as
soon as `g₁` is a bimodule map and `A₁` is left linear. -/
theorem realNat_rightLeft_osquare {B N' Xw : Detectors.Alpha.AWords (LObjY)} {A : N' ⊗ B ⟶ N'} {l : Xw ⊗ N' ⟶ N'}
    (hA : A.hom ∈ (EActY).actual) (hl : l.hom ∈ (EActY).actual)
    (hM : realNat Y N R' X E hK hO (𝟙 N') ((EActY).id_mem _) = RecordDatum.oid (RLaws) (cellWord Y N R' X E N'))
    (hc : Chains.RightLeftComm A l)
    {A₁ : (Rn).OMap (cellWord Y N R' X E N' ++ cellWord Y N R' X E B) (cellWord Y N R' X E N')}
    {g₁ : (Rn).OMap (cellWord Y N R' X E Xw ++ cellWord Y N R' X E N') (cellWord Y N R' X E N')}
    (hA₁ : HEq A₁ (realNat Y N R' X E hK hO A hA)) (hg₁ : HEq g₁ (realNat Y N R' X E hK hO l hl))
    (hg₁b : (Rn).OBimod (RLaws) g₁) (hA₁l : (Rn).LeftLinear A₁) :
    RecordDatum.ocomp (RLaws) A₁ (RecordDatum.otensor (RLaws) g₁ (RecordDatum.oid (RLaws) (cellWord Y N R' X E B))) =
      RecordDatum.ocast (Rn) (List.append_assoc (cellWord Y N R' X E Xw) (cellWord Y N R' X E N')
          (cellWord Y N R' X E B)).symm rfl
        (RecordDatum.ocomp (RLaws) g₁ (RecordDatum.otensor (RLaws)
          (RecordDatum.oid (RLaws) (cellWord Y N R' X E Xw)) A₁)) := by
  have oB := RecordDatum.obimod_oid (RLaws) (cellWord Y N R' X E B)
  have oX := RecordDatum.obimod_oid (RLaws) (cellWord Y N R' X E Xw)
  have oM := RecordDatum.obimod_oid (RLaws) (cellWord Y N R' X E N')
  -- the left side: the realized identity of `B` is absorbed by `A₁`
  have hQB : (Rn).LeftComm (RLaws) (realNat Y N R' X E hK hO (𝟙 B) ((EActY).id_mem _)) :=
    leftComm_realNatAt Y N R' X E hK hO ((EActY).id_mem _) _ _
  have eL : RecordDatum.otensor (RLaws) g₁ (realNat Y N R' X E hK hO (𝟙 B) ((EActY).id_mem _)) =
      RecordDatum.ocomp (RLaws)
      (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) (cellWord Y N R' X E N'))
        (realNat Y N R' X E hK hO (𝟙 B) ((EActY).id_mem _)))
      (RecordDatum.otensor (RLaws) g₁ (RecordDatum.oid (RLaws) (cellWord Y N R' X E B))) := by
    rw [RecordDatum.otensor_ocomp (RLaws) _ _ _ _ hg₁b.2.2 hQB, RecordDatum.ocomp_oid_right,
      RecordDatum.ocomp_oid_left (RLaws) g₁ hg₁b.1]
  have aL := ocomp_realNat_absorbR Y N R' X E hK hO hA hM hA₁
  have hLs : RecordDatum.ocomp (RLaws) A₁
      (RecordDatum.otensor (RLaws) g₁ (realNat Y N R' X E hK hO (𝟙 B) ((EActY).id_mem _))) =
      RecordDatum.ocomp (RLaws) A₁
        (RecordDatum.otensor (RLaws) g₁ (RecordDatum.oid (RLaws) (cellWord Y N R' X E B))) := by
    rw [eL, RecordDatum.ocomp_assoc, aL]
  -- the right side: the realized identity of `Xw` is absorbed by `g₁`
  have eR : RecordDatum.otensor (RLaws) (realNat Y N R' X E hK hO (𝟙 Xw) ((EActY).id_mem _)) A₁ =
      RecordDatum.ocomp (RLaws)
      (RecordDatum.otensor (RLaws) (realNat Y N R' X E hK hO (𝟙 Xw) ((EActY).id_mem _))
        (RecordDatum.oid (RLaws) (cellWord Y N R' X E N')))
      (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) (cellWord Y N R' X E Xw)) A₁) := by
    rw [RecordDatum.otensor_ocomp (RLaws) _ _ _ _ oX.2.2 oM.2.1, RecordDatum.ocomp_oid_right,
      RecordDatum.ocomp_oid_left (RLaws) A₁ hA₁l]
  have aR := ocomp_realNat_absorbL Y N R' X E hK hO hl hM hg₁
  have hRs : RecordDatum.ocomp (RLaws) g₁
      (RecordDatum.otensor (RLaws) (realNat Y N R' X E hK hO (𝟙 Xw) ((EActY).id_mem _)) A₁) =
      RecordDatum.ocomp (RLaws) g₁
        (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) (cellWord Y N R' X E Xw)) A₁) := by
    rw [eR, RecordDatum.ocomp_assoc, aR]
  -- the realized commutation
  have hWr : (l ▷ B).hom ∈ (EActY).actual := (EActY).whiskerRight_mem _ hl
  have hWl : (Xw ◁ A).hom ∈ (EActY).actual := (EActY).whiskerLeft_mem _ hA
  have hlA : ((l ▷ B) ≫ A).hom ∈ (EActY).actual := (EActY).comp_mem hWr hA
  have hαlA : ((α_ Xw N' B).inv ≫ (l ▷ B) ≫ A).hom ∈ (EActY).actual :=
    (EActY).comp_mem (ChainData.associator_inv_actual (act := EActY) _ _ _) hlA
  have e0 := realNat_of_eq Y N R' X E hK hO hc hαlA ((EActY).comp_mem hWl hl)
  have l1 := heq_realNat_assocInv_comp Y N R' X E hK hO hlA hαlA
  have l2 := ocomp_realNat Y N R' X E hK hO hWr hA
  have l3 := heq_realNat_whiskerRight_id Y N R' X E hK hO hl B hWr
  have r1 := ocomp_realNat Y N R' X E hK hO hWl hl
  have r2 := heq_realNat_whiskerLeft_id Y N R' X E hK hO Xw hA hWl
  have c1 := RecordDatum.heq_ocomp_congr (RLaws)
    ((congrArg (· ++ cellWord Y N R' X E B) (cellWord_tensor Y N R' X E Xw N')).trans
      (cellWord_tensor Y N R' X E (Xw ⊗ N') B)) (cellWord_tensor Y N R' X E N' B) rfl hA₁
    ((RecordDatum.heq_otensor_congr (RLaws) (cellWord_tensor Y N R' X E Xw N') rfl rfl rfl hg₁ HEq.rfl).trans
      l3.symm)
  have c2 := RecordDatum.heq_ocomp_congr (RLaws)
    ((congrArg (cellWord Y N R' X E Xw ++ ·) (cellWord_tensor Y N R' X E N' B)).trans
      (cellWord_tensor Y N R' X E Xw (N' ⊗ B))) (cellWord_tensor Y N R' X E Xw N') rfl hg₁
    ((RecordDatum.heq_otensor_congr (RLaws) rfl rfl (cellWord_tensor Y N R' X E N' B) rfl HEq.rfl hA₁).trans
      r2.symm)
  have H1 : HEq (RecordDatum.ocomp (RLaws) A₁
        (RecordDatum.otensor (RLaws) g₁ (RecordDatum.oid (RLaws) (cellWord Y N R' X E B))))
      (RecordDatum.ocomp (RLaws) g₁
        (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) (cellWord Y N R' X E Xw)) A₁)) :=
    ((((heq_of_eq hLs.symm).trans c1).trans (heq_of_eq l2)).trans
      ((l1.symm.trans (heq_of_eq e0)).trans (heq_of_eq r1.symm))).trans (c2.symm.trans (heq_of_eq hRs))
  exact eq_of_heq (H1.trans (RecordDatum.heq_ocast _ _ _).symm)

/-- **The realized right-left square along identified record words.** -/
theorem realNat_rightLeft_osquare_of {B N' Xw : Detectors.Alpha.AWords (LObjY)} {A : N' ⊗ B ⟶ N'}
    {l : Xw ⊗ N' ⟶ N'} (hA : A.hom ∈ (EActY).actual) (hl : l.hom ∈ (EActY).actual)
    (hM : realNat Y N R' X E hK hO (𝟙 N') ((EActY).id_mem _) = RecordDatum.oid (RLaws) (cellWord Y N R' X E N'))
    (hc : Chains.RightLeftComm A l) {h e y : List (Fin (Rn).letters)} (hh : cellWord Y N R' X E B = h)
    (he : cellWord Y N R' X E N' = e) (hy : cellWord Y N R' X E Xw = y) {A₁ : (Rn).OMap (e ++ h) e}
    {g₁ : (Rn).OMap (y ++ e) e} (hA₁ : HEq A₁ (realNat Y N R' X E hK hO A hA))
    (hg₁ : HEq g₁ (realNat Y N R' X E hK hO l hl)) (hg₁b : (Rn).OBimod (RLaws) g₁) (hA₁l : (Rn).LeftLinear A₁) :
    RecordDatum.ocomp (RLaws) A₁ (RecordDatum.otensor (RLaws) g₁ (RecordDatum.oid (RLaws) h)) =
      RecordDatum.ocast (Rn) (List.append_assoc y e h).symm rfl
        (RecordDatum.ocomp (RLaws) g₁ (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) y) A₁)) := by
  subst hh he hy
  exact realNat_rightLeft_osquare Y N R' X E hK hO hA hl hM hc hA₁ hg₁ hg₁b hA₁l

/-- **The turned right action of the host on `dᵛ`, the two blocks in turn after a host map `e`, commutes with a left
leg** whose commutation holds for both blocks (Lemma 15.17). -/
theorem cellSideL_rightLeftComm {H : Detectors.Alpha.AWords (LObjY)}
    (l : H ⊗ wireListWord Y [false] ⟶ wireListWord Y [false])
    (h : ∀ b, Chains.RightLeftComm (cellTurnDv Y b) l) (e : HB ⟶ HB) :
    Chains.RightLeftComm ((wireListWord Y [false] ◁ e) ≫ cellSideLU Y) l :=
  Chains.cutRight_rightComm e (Chains.tensorActR_rightComm (h true) (h false))

open scoped Notation.wF

/-- **The twisted realization of a left leg on `dᵛ`**, as an opened map of the datum with bent coupons. -/
abbrev twistedLegL (k : (Rb).Perms) {H : Detectors.Alpha.AWords (LObjY)} (l : H ⊗ wF ⟶ wF)
    (hl : l.hom ∈ (EActY).actual) :
    (Rb).OMap (cellWord Y N R' X E H ++ ([(Rb).dual dW] : List (Fin (Rn).letters))) [(Rb).dual dW] :=
  RecordDatum.otwist (lawsb) k (RecordDatum.ocast (Rb)
    (show cellWord Y N R' X E (H ⊗ wF) = cellWord Y N R' X E H ++ ([(Rb).dual dW] : List (Fin (Rn).letters)) from
      (cellWord_tensor Y N R' X E H wF).symm)
    (show cellWord Y N R' X E wF = [(Rb).dual dW] from rfl) (realNat Y N R' X E hK hO l hl))

/-- **The realized square of the untwisted whole turned right action with a realized left leg** (Lemma 15.17): when the
untwisted turned right action `S₀` on `dᵛ` is the realization of `cellSideLU` and `e₀` is the realization of a host
map `e`, a left leg `l` on `dᵛ` commuting with the turned right actions of both blocks makes a square with
`S₀ (1 ⊗ e₀)`. -/
theorem wholeSideL_osquare_realNat (V : RecordDatum.RecordVacua (lawsb)) {B : V.BlockLetterActs dW} (hB : B.Obimod)
    (k : (Rb).Perms) (v : V.V)
    (hH : V.host v = [dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW])
    {S₀ : (Rb).OMap (([(Rb).dual dW] : List (Fin (Rb).letters)) ++ V.host v) [(Rb).dual dW]}
    (hS₀l : (Rb).LeftLinear S₀) (hS : V.turnedSideLU B v hH = RecordDatum.otwist (lawsb) k S₀)
    (hS₀ : HEq S₀ (realNat Y N R' X E hK hO (cellSideLU Y) (cellSideLU_actual Y (cupWire_actual Y))))
    {e : HB ⟶ HB} (he : e.hom ∈ (EActY).actual) {e₀ : (Rb).OMap (V.host v) (V.host v)}
    (he₀ : V.e v = RecordDatum.otwist (lawsb) k e₀) (hE : HEq e₀ (realNat Y N R' X E hK hO e he))
    {H : Detectors.Alpha.AWords (LObjY)} (l : H ⊗ wF ⟶ wF) (hl : l.hom ∈ (EActY).actual)
    (hlc : ∀ b, Chains.RightLeftComm (cellTurnDv Y b) l) (hNl : CellNatural Y N R' X E l) :
    RecordDatum.ocomp (lawsb) (RecordDatum.ocomp (lawsb) S₀
        (RecordDatum.otensor (lawsb) (RecordDatum.oid (lawsb) [(Rb).dual dW]) e₀))
      (RecordDatum.otensor (lawsb) (RecordDatum.ocast (Rb)
        (show cellWord Y N R' X E (H ⊗ wF) = cellWord Y N R' X E H ++ ([(Rb).dual dW] : List (Fin (Rn).letters)) from
          (cellWord_tensor Y N R' X E H wF).symm)
        (show cellWord Y N R' X E wF = [(Rb).dual dW] from rfl) (realNat Y N R' X E hK hO l hl))
        (RecordDatum.oid (lawsb) (V.host v))) =
    RecordDatum.ocast (Rb) (List.append_assoc _ _ _).symm rfl
      (RecordDatum.ocomp (lawsb) (RecordDatum.ocast (Rb)
        (show cellWord Y N R' X E (H ⊗ wF) = cellWord Y N R' X E H ++ ([(Rb).dual dW] : List (Fin (Rn).letters)) from
          (cellWord_tensor Y N R' X E H wF).symm)
        (show cellWord Y N R' X E wF = [(Rb).dual dW] from rfl) (realNat Y N R' X E hK hO l hl))
        (RecordDatum.otensor (lawsb) (RecordDatum.oid (lawsb) (cellWord Y N R' X E H))
          (RecordDatum.ocomp (lawsb) S₀
            (RecordDatum.otensor (lawsb) (RecordDatum.oid (lawsb) [(Rb).dual dW]) e₀)))) := by
  have hcup := cupWire_actual Y
  have hSa := cellSideLU_actual Y hcup
  have heT : (wF ◁ e).hom ∈ (EActY).actual := (EActY).whiskerLeft_mem _ he
  have hAa : ((wF ◁ e) ≫ cellSideLU Y).hom ∈ (EActY).actual := (EActY).comp_mem heT hSa
  have hc := cellSideL_rightLeftComm Y l hlc e
  have hh : cellWord Y N R' X E HB = V.host v := by rw [hH]; rfl
  have c := ocomp_realNat Y N R' X E hK hO heT hSa
  have w2 := (heq_realNat_whiskerLeft_id Y N R' X E hK hO wF he heT).trans
    (RecordDatum.heq_otensor_congr (RLaws) rfl rfl rfl rfl
      (heq_of_eq (realNat_id_wireSingle Y N R' X E hK hO false)) HEq.rfl)
  have hA₁ : HEq (RecordDatum.ocomp (lawsb) S₀
        (RecordDatum.otensor (lawsb) (RecordDatum.oid (lawsb) [(Rb).dual dW]) e₀))
      (realNat Y N R' X E hK hO ((wF ◁ e) ≫ cellSideLU Y) hAa) :=
    (RecordDatum.heq_ocomp_congr (RLaws) ((congrArg ([(Rb).dual dW] ++ ·) hh.symm).trans
        (cellWord_tensor Y N R' X E wF HB))
      ((congrArg ([(Rb).dual dW] ++ ·) hh.symm).trans (cellWord_tensor Y N R' X E wF HB)) rfl hS₀
      ((RecordDatum.heq_otensor_congr (RLaws) rfl rfl hh.symm hh.symm HEq.rfl hE).trans w2.symm)).trans
      (heq_of_eq c)
  have hlb : (Rn).OBimod (RLaws) (RecordDatum.ocast (Rn)
      (show cellWord Y N R' X E (H ⊗ wF) = cellWord Y N R' X E H ++ cellWord Y N R' X E wF from
        (cellWord_tensor Y N R' X E H wF).symm) rfl (realNat Y N R' X E hK hO l hl)) :=
    RecordDatum.obimod_ocast _ _ (obimod_realNat Y N R' X E hK hO hl hNl)
  have hq := realNat_rightLeft_osquare_of Y N R' X E hK hO hAa hl (realNat_id_wireSingle Y N R' X E hK hO false) hc
    hh rfl rfl (g₁ := RecordDatum.ocast (Rn)
        (show cellWord Y N R' X E (H ⊗ wF) = cellWord Y N R' X E H ++ cellWord Y N R' X E wF from
          (cellWord_tensor Y N R' X E H wF).symm) rfl (realNat Y N R' X E hK hO l hl)) hA₁
    (RecordDatum.heq_ocast _ _ _) hlb
    (RecordDatum.leftLinear_ocomp_of_left (laws := lawsb) hS₀l _)
  exact hq

set_option maxHeartbeats 700000 in
/-- **The whole turned right action of vacua with realized block data commutes with a twisted realized left leg**
(Lemmas 15.17 and 15.18): for vacua of the datum with bent coupons whose
passages through `dᵛ` and charts at `v` are the twists by `k` of the realized block passages and charts and whose
projection there is the twist of the realization of a host map `e`, every left leg `l` on `dᵛ` commuting with the
turned right actions of both blocks, natural for the extra words, gives `α (y ◁ W) g = (g ▷ h) W` for the whole
turned right action `W` and the twisted realization `g` of `l`. -/
theorem wholeTurnedL_rightLeftComm_realNat (hpiv : (Rn).PivotalBends') (V : RecordDatum.RecordVacua (lawsb))
    (B : V.BlockLetterActs dW) (hB : B.Obimod) (k : (Rb).Perms) (v : V.V) (ξ : X.L.K)
    (hH : V.host v = [dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW])
    (hP : ∀ b, B.passDv v b = RecordDatum.otwist (lawsb) k (cellBlockPass Y N R' X E hK hO b false))
    (hF : ∀ b, B.chart v b = RecordDatum.otwist (lawsb) k (cellChartRec Y N R' X E hK hO b))
    (hpt : (Rn).OBimod (RLaws) (cellBlockPass Y N R' X E hK hO true false))
    (hct : (Rn).OBimod (RLaws) (cellChartRec Y N R' X E hK hO true))
    (hef : (Rn).OBimod (RLaws) (cellBlockE Y N R' X E hK hO false))
    {e : HB ⟶ HB} (he : e.hom ∈ (EActY).actual) {e₀ : (Rb).OMap (V.host v) (V.host v)}
    (he₀ : V.e v = RecordDatum.otwist (lawsb) k e₀) (hE : HEq e₀ (realNat Y N R' X E hK hO e he))
    {H : Detectors.Alpha.AWords (LObjY)} (l : H ⊗ wF ⟶ wF) (hl : l.hom ∈ (EActY).actual)
    (hlc : ∀ b, Chains.RightLeftComm (cellTurnDv Y b) l) (hNl : CellNatural Y N R' X E l) :
    (α_ (⟨cellWord Y N R' X E H⟩ : RecordDatum.WordCat (lawsb)) ⟨[(Rb).dual dW]⟩ (V.rH v)).hom ≫
        ((⟨cellWord Y N R' X E H⟩ : RecordDatum.WordCat (lawsb)) ◁ V.wholeTurnedL B ξ v hH) ≫
          RecordDatum.wordRd (lawsb) (twistedLegL Y N R' X E hK hO k l hl) =
      (RecordDatum.wordRd (lawsb) (twistedLegL Y N R' X E hK hO k l hl) ▷ V.rH v) ≫ V.wholeTurnedL B ξ v hH := by
  have hS := V.turnedSideLU_eq_otwist B (fun _ => k) v hH (fun b => cellBlockPass Y N R' X E hK hO b false)
    (fun b => cellChartRec Y N R' X E hK hO b) hP hF
  have hL := (RecordDatum.obimod_leftActDv (laws := lawsb) dW B.hdd).1
  have hg₁ : (Rb).LeftLinear (RecordDatum.ocast (Rb)
      (show cellWord Y N R' X E (H ⊗ wF) = cellWord Y N R' X E H ++ ([(Rb).dual dW] : List (Fin (Rn).letters)) from
      (cellWord_tensor Y N R' X E H wF).symm)
      (show cellWord Y N R' X E wF = [(Rb).dual dW] from rfl) (realNat Y N R' X E hK hO l hl)) :=
    RecordDatum.leftLinear_ocast _ _ ((Rn).leftLinear_leftExtend (RLaws) _)
  have hg : (Rb).OBimod (lawsb) (twistedLegL Y N R' X E hK hO k l hl) :=
    RecordDatum.obimod_otwist (lawsb) k (RecordDatum.obimod_ocast _ _ (obimod_realNat Y N R' X E hK hO hl hNl))
  refine RecordDatum.RecordVacua.wholeTurnedL_rightLeftComm hB ξ v hH k ?_ hS he₀ hg₁ hg ?_
  · exact RecordDatum.leftLinear_ocast _ _ (RecordDatum.leftLinear_ocomp_of_left (laws := lawsb)
      (RecordDatum.leftLinear_ocomp_of_left (laws := lawsb) (RecordDatum.leftLinear_ocomp_of_left (laws := lawsb) hL _)
        _) _)
  have hb := (heq_realNat_cellSideLU_base Y N R' X E hK hO (cupWire_actual Y) hpiv hpt hct hef).symm
  exact wholeSideL_osquare_realNat Y N R' X E hK hO V hB k v hH
    (RecordDatum.leftLinear_ocast _ _ (RecordDatum.leftLinear_ocomp_of_left (laws := lawsb)
      (RecordDatum.leftLinear_ocomp_of_left (laws := lawsb) (RecordDatum.leftLinear_ocomp_of_left (laws := lawsb) hL _)
        _) _)) hS ((RecordDatum.heq_ocast _ _ _).trans hb) he he₀ hE l hl hlc hNl

/-- **The whole turned right action commutes with the twisted realized left leg of a chart** (Lemmas 15.17 and 15.18):
for a chart `χ` whose left leg commutes with the turned right actions of both blocks (`LegsCrossBlocksL`) and is
natural for the extra words, the whole turned right action of vacua with realized block data commutes with the
twisted realization of the leg. -/
theorem wholeTurnedL_legComm_realNat (hpiv : (Rn).PivotalBends') (V : RecordDatum.RecordVacua (lawsb))
    (B : V.BlockLetterActs dW) (hB : B.Obimod) (k : (Rb).Perms) (v : V.V) (ξ : X.L.K)
    (hH : V.host v = [dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW])
    (hP : ∀ b, B.passDv v b = RecordDatum.otwist (lawsb) k (cellBlockPass Y N R' X E hK hO b false))
    (hF : ∀ b, B.chart v b = RecordDatum.otwist (lawsb) k (cellChartRec Y N R' X E hK hO b))
    (hpt : (Rn).OBimod (RLaws) (cellBlockPass Y N R' X E hK hO true false))
    (hct : (Rn).OBimod (RLaws) (cellChartRec Y N R' X E hK hO true))
    (hef : (Rn).OBimod (RLaws) (cellBlockE Y N R' X E hK hO false))
    {e : HB ⟶ HB} (he : e.hom ∈ (EActY).actual) {e₀ : (Rb).OMap (V.host v) (V.host v)}
    (he₀ : V.e v = RecordDatum.otwist (lawsb) k e₀) (hE : HEq e₀ (realNat Y N R' X E hK hO e he))
    {H : Detectors.Alpha.AWords (LObjY)} (χ : H ⟶ cellW Y ⊗ cellWv Y) (hχc : Y.LegsCrossBlocksL χ)
    (hl : (Y.cellLegLW χ).hom ∈ (EActY).actual) (hNl : CellNatural Y N R' X E (Y.cellLegLW χ)) :
    (α_ (⟨cellWord Y N R' X E H⟩ : RecordDatum.WordCat (lawsb)) ⟨[(Rb).dual dW]⟩ (V.rH v)).hom ≫
        ((⟨cellWord Y N R' X E H⟩ : RecordDatum.WordCat (lawsb)) ◁ V.wholeTurnedL B ξ v hH) ≫
          RecordDatum.wordRd (lawsb) (twistedLegL Y N R' X E hK hO k (Y.cellLegLW χ) hl) =
      (RecordDatum.wordRd (lawsb) (twistedLegL Y N R' X E hK hO k (Y.cellLegLW χ) hl) ▷ V.rH v) ≫
        V.wholeTurnedL B ξ v hH :=
  wholeTurnedL_rightLeftComm_realNat Y N R' X E hK hO hpiv V B hB k v ξ hH hP hF hpt hct hef he he₀ hE
    (Y.cellLegLW χ) hl hχc hNl

end RNatCell

end SymPlGH.Evaluation.Odd.Record
