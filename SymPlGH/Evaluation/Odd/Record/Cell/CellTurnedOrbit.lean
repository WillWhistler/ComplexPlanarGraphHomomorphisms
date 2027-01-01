module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnedSides
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreSupp
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The one-letter turned host actions at the positions of an orbit (Section 15)

Section 15 (the data at a position are the slot twists of the
data at the base).

* `RecordDatum.otwist_rightActD`, `otwist_leftActDv`: the caps of the middle pair are fixed by the slot twists;
* `RecordDatum.RecordVacua.turnedSideRU_eq_otwist`, `turnedSideLU_eq_otwist`: when the passages and the charts of the
  block data at a position are the twists of fixed passages and charts by a slot permutation, the actions of the host
  on `d` and on `dᵛ` at the position are the twists of the composites of the fixed data;
* `RNatCell.heq_realNat_cellSideRU_base`, `heq_realNat_cellSideLU_base`: at the cell these composites, for the
  realized passages `cellBlockPass` and the realized charts `cellChartRec`, are the realizations of `cellSideRU`,
  `cellSideLU`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

namespace RecordDatum

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **The cap of the middle pair on `d dᵛ d` is fixed by the slot twists.** -/
theorem otwist_rightActD (k : R.Perms) (d : Fin R.letters) (hdd : R.dual (R.dual d) = d) :
    otwist laws k (rightActD laws d hdd) = rightActD laws d hdd := by
  unfold rightActD capDual
  rw [otwist_otensor, otwist_oid, otwist_ocast]
  simp only [ocap, otwist_ocomplete]

/-- **The cap of the middle pair on `dᵛ d dᵛ` is fixed by the slot twists.** -/
theorem otwist_leftActDv (k : R.Perms) (d : Fin R.letters) (hdd : R.dual (R.dual d) = d) :
    otwist laws k (leftActDv laws d hdd) = leftActDv laws d hdd := by
  unfold leftActDv capDual
  rw [otwist_otensor, otwist_oid, otwist_ocast]
  simp only [ocap, otwist_ocomplete]

namespace RecordVacua

variable (X : RecordVacua laws) {d : Fin R.letters} (B : X.BlockLetterActs d) (sh : X.V → R.Perms) (v : X.V)
  (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d])

/-- **The left action of the host on `d` at a position is a twist** (Lemma 13.27): when the passages through `d` and
the charts at the position are the twists by `sh v` of passages `P b` and charts `F b`. -/
theorem turnedSideRU_eq_otwist
    (P : Bool → R.OMap ([d, R.dual d, d, R.dual d] ++ [d]) ([d] ++ [d, R.dual d, d, R.dual d]))
    (F : Bool → R.OMap [d, R.dual d, d, R.dual d] [R.dual d, d])
    (hP : ∀ b, B.passD v b = otwist laws (sh v) (P b)) (hF : ∀ b, B.chart v b = otwist laws (sh v) (F b)) :
    X.turnedSideRU B v hH = otwist laws (sh v) (ocast R (by rw [hH]; rfl) rfl
      (ocomp laws (ocomp laws (ocomp laws (rightActD laws d B.hdd) (otensor laws (oid laws [d]) (F true))) (P true))
        (otensor laws (oid laws [d, R.dual d, d, R.dual d])
          (ocomp laws (ocomp laws (rightActD laws d B.hdd) (otensor laws (oid laws [d]) (F false))) (P false))) :
        R.OMap ([d, R.dual d, d, R.dual d] ++ ([d, R.dual d, d, R.dual d] ++ [d])) [d])) := by
  have hR : R.LeftLinear (rightActD laws d B.hdd) := (obimod_rightActD (laws := laws) d B.hdd).1
  unfold turnedSideRU BlockLetterActs.turnD BlockLetterActs.actD
  rw [hP, hP, hF, hF, otwist_ocast, otwist_ocomp laws (sh v) (leftLinear_ocomp (leftLinear_ocomp hR _) _),
    otwist_otensor, otwist_oid, otwist_ocomp laws (sh v) (leftLinear_ocomp hR _),
    otwist_ocomp laws (sh v) (leftLinear_ocomp hR _), otwist_ocomp laws (sh v) hR, otwist_ocomp laws (sh v) hR,
    otwist_otensor, otwist_otensor, otwist_oid, otwist_rightActD]

/-- **The right action of the host on `dᵛ` at a position is a twist** (Lemma 13.27): when the passages through `dᵛ`
and the charts at the position are the twists by `sh v` of passages `P b` and charts `F b`. -/
theorem turnedSideLU_eq_otwist
    (P : Bool → R.OMap ([d, R.dual d, d, R.dual d] ++ [R.dual d]) ([R.dual d] ++ [d, R.dual d, d, R.dual d]))
    (F : Bool → R.OMap [d, R.dual d, d, R.dual d] [R.dual d, d])
    (hP : ∀ b, B.passDv v b = otwist laws (sh v) (P b)) (hF : ∀ b, B.chart v b = otwist laws (sh v) (F b)) :
    X.turnedSideLU B v hH = otwist laws (sh v) (ocast R (by rw [hH]; rfl) rfl
      (ocomp laws (ocomp laws (ocomp laws (leftActDv laws d B.hdd) (otensor laws (F false) (oid laws [R.dual d])))
          (oadj laws (P false)))
        (otensor laws (ocomp laws (ocomp laws (leftActDv laws d B.hdd)
            (otensor laws (F true) (oid laws [R.dual d]))) (oadj laws (P true)))
          (oid laws [d, R.dual d, d, R.dual d])) :
        R.OMap (([R.dual d] ++ [d, R.dual d, d, R.dual d]) ++ [d, R.dual d, d, R.dual d]) [R.dual d])) := by
  have hL : R.LeftLinear (leftActDv laws d B.hdd) := (obimod_leftActDv (laws := laws) d B.hdd).1
  unfold turnedSideLU BlockLetterActs.turnDv BlockLetterActs.actDv
  rw [hP, hP, hF, hF, otwist_ocast, otwist_ocomp laws (sh v) (leftLinear_ocomp (leftLinear_ocomp hL _) _),
    otwist_otensor, otwist_oid, otwist_ocomp laws (sh v) (leftLinear_ocomp hL _),
    otwist_ocomp laws (sh v) (leftLinear_ocomp hL _), otwist_ocomp laws (sh v) hL, otwist_ocomp laws (sh v) hL,
    otwist_otensor, otwist_otensor, otwist_oid, otwist_leftActDv, otwist_oadj, otwist_oadj]

end RecordVacua

end RecordDatum

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RNatCell

open SymPlGH.Even.Record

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

open scoped Notation.Rn Notation.RLaws Notation.Cfc Notation.YB Notation.RngY Notation.ExtCY_2 Notation.WAY
  Notation.LObjY Notation.AlphY Notation.EActY Notation.CTY Notation.CBaseY Notation.EDagY Notation.EWY Notation.cw
  Notation.VacY Notation.ExtY Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.PassY

variable (hcup : cupWire Y ∈ (EActY).actual) (hpiv : (Rn).PivotalBends')

include hcup hpiv in
/-- **The realization of the left action of the host on `d` is the composite of the realized turned actions**
(Lemma 15.17): `A_t r_t ∘ (1 ⊗ A_f r_f)` with `r_b = cellBlockPass b true` and `A_b` the right action through
the realized chart of the block. -/
theorem heq_realNat_cellSideRU_base :
    HEq (realNat Y N R' X E hK hO (cellSideRU Y) (cellSideRU_actual Y hcup))
      (RecordDatum.ocomp (RLaws) (RecordDatum.ocomp (RLaws)
        (RecordDatum.ocomp (RLaws) (RecordDatum.rightActD (RLaws) (cw true) rfl)
            (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) [cw true]) (cellChartRec Y N R' X E hK hO true)))
          (cellBlockPass Y N R' X E hK hO true true))
        (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) [cw true, (Rn).dual (cw true), cw true,
            (Rn).dual (cw true)])
          (RecordDatum.ocomp (RLaws) (RecordDatum.ocomp (RLaws) (RecordDatum.rightActD (RLaws) (cw true) rfl)
            (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) [cw true]) (cellChartRec Y N R' X E hK hO false)))
          (cellBlockPass Y N R' X E hK hO false true)))) := by
  have hAt := cellTurnD_actual Y hcup true
  have hAf := cellTurnD_actual Y hcup false
  have hW : (blockWord Y true ◁ cellTurnD Y false).hom ∈ (EActY).actual := (EActY).whiskerLeft_mem _ hAf
  have hG := (EActY).comp_mem hW hAt
  have s1 := realNat_assoc_comp Y N R' X E hK hO hG (cellSideRU_actual Y hcup)
  have s2 := (ocomp_realNat Y N R' X E hK hO hW hAt).symm
  have h0 : InducedCategory.Hom.hom (𝟙 (blockWord Y true)) ∈ (EActY).actual := (EActY).id_mem _
  have s3 := (realNat_of_eq Y N R' X E hK hO (MonoidalCategory.id_tensorHom _ _).symm hW
    (actual_tensorHom_cell Y h0 hAf)).trans (realNat_tensorHom Y N R' X E hK hO h0 hAf)
  have lAf : (Rn).LeftLinear (realNat Y N R' X E hK hO (cellTurnD Y false) hAf) :=
    (Rn).leftLinear_leftExtend (RLaws) _
  have s5 := RecordDatum.otensor_ocomp_obimod (laws := RLaws) (cellBlockE Y N R' X E hK hO true)
    (RecordDatum.oid (RLaws) (cellWord Y N R' X E (wireListWord Y [true])))
    (RecordDatum.oid (RLaws) (cellWord Y N R' X E (blockWord Y true)))
    (realNat Y N R' X E hK hO (cellTurnD Y false) hAf) (RecordDatum.obimod_oid (RLaws) _)
    (RecordDatum.obimod_oid (RLaws) _)
  rw [RecordDatum.ocomp_oid_right, RecordDatum.ocomp_oid_left (RLaws) _ lAf] at s5
  have s6 := ocomp_realNat_blockE Y N R' X E hK hO hAt
  have key : RecordDatum.ocomp (RLaws) (realNat Y N R' X E hK hO (cellTurnD Y true) hAt)
      (RecordDatum.otensor (RLaws) (cellBlockE Y N R' X E hK hO true)
        (realNat Y N R' X E hK hO (cellTurnD Y false) hAf)) =
      RecordDatum.ocomp (RLaws) (realNat Y N R' X E hK hO (cellTurnD Y true) hAt)
        (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) (cellWord Y N R' X E (blockWord Y true)))
          (realNat Y N R' X E hK hO (cellTurnD Y false) hAf)) :=
    (congrArg (RecordDatum.ocomp (RLaws) (realNat Y N R' X E hK hO (cellTurnD Y true) hAt)) s5.symm).trans
      ((RecordDatum.ocomp_assoc (RLaws) _ _ _).trans
        (congrArg (fun f => RecordDatum.ocomp (RLaws) f (RecordDatum.otensor (RLaws)
          (RecordDatum.oid (RLaws) (cellWord Y N R' X E (blockWord Y true)))
          (realNat Y N R' X E hK hO (cellTurnD Y false) hAf))) s6))
  refine (heq_of_eq s1).trans ((RecordDatum.heq_ocast _ _ _).trans ?_)
  refine (heq_of_eq s2).trans ?_
  refine (RecordDatum.heq_ocomp (cellWord_tensor Y N R' X E _ _).symm (cellWord_tensor Y N R' X E _ _).symm rfl
    HEq.rfl ((heq_of_eq s3).trans (RecordDatum.heq_ocast _ _ _))).trans ?_
  refine (heq_of_eq key).trans ?_
  exact RecordDatum.heq_ocomp rfl rfl rfl (heq_realNat_cellTurnD Y N R' X E hK hO hcup hpiv true)
    (RecordDatum.heq_otensor rfl rfl rfl rfl (RecordDatum.heq_oid rfl)
      (heq_realNat_cellTurnD Y N R' X E hK hO hcup hpiv false))

include hcup hpiv in
/-- **The realization of the right action of the host on `dᵛ` is the composite of the realized turned right
actions** (Lemma 15.17 and Section 15, the opposite action and the right trace): `A_f r_f^* ∘ (A_t r_t^* ⊗ 1)` with
`r_b = cellBlockPass b false` and `A_b` the left action through the realized chart of the block. -/
theorem heq_realNat_cellSideLU_base
    (hpt : (Rn).OBimod (RLaws) (cellBlockPass Y N R' X E hK hO true false))
    (hct : (Rn).OBimod (RLaws) (cellChartRec Y N R' X E hK hO true))
    (hef : (Rn).OBimod (RLaws) (cellBlockE Y N R' X E hK hO false)) :
    HEq (realNat Y N R' X E hK hO (cellSideLU Y) (cellSideLU_actual Y hcup))
      (RecordDatum.ocomp (RLaws) (RecordDatum.ocomp (RLaws)
        (RecordDatum.ocomp (RLaws) (RecordDatum.leftActDv (RLaws) (cw true) rfl)
            (RecordDatum.otensor (RLaws) (cellChartRec Y N R' X E hK hO false) (RecordDatum.oid (RLaws) [cw false])))
          (RecordDatum.oadj (RLaws) (cellBlockPass Y N R' X E hK hO false false)))
        (RecordDatum.otensor (RLaws) (RecordDatum.ocomp (RLaws)
          (RecordDatum.ocomp (RLaws) (RecordDatum.leftActDv (RLaws) (cw true) rfl)
            (RecordDatum.otensor (RLaws) (cellChartRec Y N R' X E hK hO true) (RecordDatum.oid (RLaws) [cw false])))
          (RecordDatum.oadj (RLaws) (cellBlockPass Y N R' X E hK hO true false)))
          (RecordDatum.oid (RLaws) [cw true, (Rn).dual (cw true), cw true, (Rn).dual (cw true)]))) := by
  have hAt := cellTurnDv_actual Y hcup true
  have hAf := cellTurnDv_actual Y hcup false
  have hW : (cellTurnDv Y true ▷ blockWord Y false).hom ∈ (EActY).actual := (EActY).whiskerRight_mem _ hAt
  have hG := (EActY).comp_mem hW hAf
  have s1 := heq_realNat_assocInv_comp Y N R' X E hK hO hG (cellSideLU_actual Y hcup)
  have s2 := (ocomp_realNat Y N R' X E hK hO hW hAf).symm
  have h0 : InducedCategory.Hom.hom (𝟙 (blockWord Y false)) ∈ (EActY).actual := (EActY).id_mem _
  have s3 := (realNat_of_eq Y N R' X E hK hO (MonoidalCategory.tensorHom_id _ _).symm hW
    (actual_tensorHom_cell Y hAt h0)).trans (realNat_tensorHom Y N R' X E hK hO hAt h0)
  have htR := heq_realNat_cellTurnDv Y N R' X E hK hO hcup hpiv true
  have hbt : (Rn).OBimod (RLaws) (RecordDatum.ocomp (RLaws) (RecordDatum.ocomp (RLaws)
      (RecordDatum.leftActDv (RLaws) (cw true) rfl)
      (RecordDatum.otensor (RLaws) (cellChartRec Y N R' X E hK hO true) (RecordDatum.oid (RLaws) [cw false])))
      (RecordDatum.oadj (RLaws) (cellBlockPass Y N R' X E hK hO true false))) :=
    RecordDatum.obimod_ocomp (RecordDatum.obimod_ocomp (RecordDatum.obimod_leftActDv _ rfl)
      (RecordDatum.obimod_otensor hct (RecordDatum.obimod_oid (RLaws) _))) (RecordDatum.obimod_oadj (RLaws) hpt)
  have hbt' : (Rn).OBimod (RLaws) (realNat Y N R' X E hK hO (cellTurnDv Y true) hAt) := by
    rw [eq_of_heq htR]
    exact hbt
  have lAt : (Rn).LeftLinear (realNat Y N R' X E hK hO (cellTurnDv Y true) hAt) :=
    (Rn).leftLinear_leftExtend (RLaws) _
  have s5 := RecordDatum.otensor_ocomp_obimod (laws := RLaws)
    (RecordDatum.oid (RLaws) (cellWord Y N R' X E (wireListWord Y [false]))) (cellBlockE Y N R' X E hK hO false)
    (realNat Y N R' X E hK hO (cellTurnDv Y true) hAt)
    (RecordDatum.oid (RLaws) (cellWord Y N R' X E (blockWord Y false))) hbt' hef
  rw [RecordDatum.ocomp_oid_right, RecordDatum.ocomp_oid_left (RLaws) _ lAt] at s5
  have s6 := ocomp_realNat_wireBlockE Y N R' X E hK hO hAf
  have key : RecordDatum.ocomp (RLaws) (realNat Y N R' X E hK hO (cellTurnDv Y false) hAf)
      (RecordDatum.otensor (RLaws) (realNat Y N R' X E hK hO (cellTurnDv Y true) hAt)
        (cellBlockE Y N R' X E hK hO false)) =
      RecordDatum.ocomp (RLaws) (realNat Y N R' X E hK hO (cellTurnDv Y false) hAf)
        (RecordDatum.otensor (RLaws) (realNat Y N R' X E hK hO (cellTurnDv Y true) hAt)
          (RecordDatum.oid (RLaws) (cellWord Y N R' X E (blockWord Y false)))) :=
    (congrArg (RecordDatum.ocomp (RLaws) (realNat Y N R' X E hK hO (cellTurnDv Y false) hAf)) s5.symm).trans
      ((RecordDatum.ocomp_assoc (RLaws) _ _ _).trans
        (congrArg (fun f => RecordDatum.ocomp (RLaws) f (RecordDatum.otensor (RLaws)
          (realNat Y N R' X E hK hO (cellTurnDv Y true) hAt)
          (RecordDatum.oid (RLaws) (cellWord Y N R' X E (blockWord Y false))))) s6))
  refine s1.trans ?_
  refine (heq_of_eq s2).trans ?_
  refine (RecordDatum.heq_ocomp (cellWord_tensor Y N R' X E _ _).symm (cellWord_tensor Y N R' X E _ _).symm rfl
    HEq.rfl ((heq_of_eq s3).trans (RecordDatum.heq_ocast _ _ _))).trans ?_
  refine (heq_of_eq key).trans ?_
  exact RecordDatum.heq_ocomp rfl rfl rfl (heq_realNat_cellTurnDv Y N R' X E hK hO hcup hpiv false)
    (RecordDatum.heq_otensor rfl rfl rfl rfl (heq_realNat_cellTurnDv Y N R' X E hK hO hcup hpiv true)
      (RecordDatum.heq_oid rfl))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
