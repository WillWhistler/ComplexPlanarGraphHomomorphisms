module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnedSwap
public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnedOrbit
public import SymPlGH.Evaluation.Odd.Record.Cell.CellRecordSquares
public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnedHrec
public import SymPlGH.Evaluation.Odd.Record.LetterCableBends
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The left action of the host on `d` with the blocks exchanged is the twisted action, realized at every vacuum
(Lemmas 15.16 and 15.17 and Section 15)

Lemmas 15.16 and 15.17 and Section 15 (the data at a position
are the slot twists of the data at the base).

* `RecordDatum.RecordVacua.turnedSwap_eq_otwist`: when the passages through `d` and the charts of block data at a
  position are the twists by `sh v` of fixed passages and charts, the left action of the host on `d` with the blocks
  exchanged (the first block acts first) is the twist of the composite of the fixed data;
* `RNatCell.heq_realNat_cellSideRUSwap_base`: at the cell that composite, for the realized passages `cellBlockPass`
  and the realized charts `cellChartRec`, is the realization of `cellSideRUSwap`;
* `RNatCell.heq_realNat_cellSideRUSwap_twist`: the realization of `cellSideRUSwap` is the realization of `cellSideRU`
  after the realized native twist beside `d` (`cellSideRUSwap_eq`);
* `RNatCell.turnedSwap_eq_twist_realNat`: **for block data at a vacuum `v` whose passages through `d` and charts are
  the twists by `sh v` of the realized block passages and charts, the left action of the host on `d` with the blocks
  exchanged is the left action `turnedSideRU` after the twist by `sh v` of the realized native twist beside `d`**, for
  any cast `Θ` of the realized native twist to the record word of the host;
* `RNatCell.wordRd_turnedSwap_eq_twist`: the same identity read as maps of opened words, `θ ▷ d` followed by the
  reading of `turnedSideRU`, `θ` the reading of the twisted `Θ`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

namespace RecordDatum

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace RecordVacua

variable (X : RecordVacua laws) {d : Fin R.letters} (B : X.BlockLetterActs d) (sh : X.V → R.Perms) (v : X.V)
  (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d])

/-- **The left action of the host on `d` with the blocks exchanged at a position is a twist** (Lemma 13.27): when the
passages through `d` and the charts at the position are the twists by `sh v` of passages `P b` and charts `F b`. -/
theorem turnedSwap_eq_otwist
    (P : Bool → R.OMap ([d, R.dual d, d, R.dual d] ++ [d]) ([d] ++ [d, R.dual d, d, R.dual d]))
    (F : Bool → R.OMap [d, R.dual d, d, R.dual d] [R.dual d, d])
    (hP : ∀ b, B.passD v b = otwist laws (sh v) (P b)) (hF : ∀ b, B.chart v b = otwist laws (sh v) (F b)) :
    (ocast R (by rw [hH]; rfl) rfl
      (ocomp laws (B.turnD v false) (otensor laws (oid laws [d, R.dual d, d, R.dual d]) (B.turnD v true)) :
        R.OMap ([d, R.dual d, d, R.dual d] ++ ([d, R.dual d, d, R.dual d] ++ [d])) [d]) :
        R.OMap (X.host v ++ [d]) [d]) =
      otwist laws (sh v) (ocast R (by rw [hH]; rfl) rfl
      (ocomp laws (ocomp laws (ocomp laws (rightActD laws d B.hdd) (otensor laws (oid laws [d]) (F false))) (P false))
        (otensor laws (oid laws [d, R.dual d, d, R.dual d])
          (ocomp laws (ocomp laws (rightActD laws d B.hdd) (otensor laws (oid laws [d]) (F true))) (P true))) :
        R.OMap ([d, R.dual d, d, R.dual d] ++ ([d, R.dual d, d, R.dual d] ++ [d])) [d])) := by
  have hR : R.LeftLinear (rightActD laws d B.hdd) := (obimod_rightActD (laws := laws) d B.hdd).1
  unfold BlockLetterActs.turnD BlockLetterActs.actD
  rw [hP, hP, hF, hF, otwist_ocast, otwist_ocomp laws (sh v) (leftLinear_ocomp (leftLinear_ocomp hR _) _),
    otwist_otensor, otwist_oid, otwist_ocomp laws (sh v) (leftLinear_ocomp hR _),
    otwist_ocomp laws (sh v) (leftLinear_ocomp hR _), otwist_ocomp laws (sh v) hR, otwist_ocomp laws (sh v) hR,
    otwist_otensor, otwist_otensor, otwist_oid, otwist_rightActD]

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
  Notation.κY Notation.RN

/-- **The native twist of the two vacua is actual.** -/
theorem nativeTwist_actual : (κY).hom ∈ (EActY).actual :=
  Detectors.Alpha.liftVacPassages_actual (D := ExtY) (S := (ExtY).side) (side := id)
    (fun k => ((URealY) k).toReal) (fun k => ((URealY) k).retract) (LiftsY) (fun k => ((URealY) k).unit_retract)
    (FixY) (HutY) Y.vacLaw (VacY) false (blockWord Y true)

variable (hcup : cupWire Y ∈ (EActY).actual)

include hcup in
/-- The swapped right side action is actual. -/
theorem cellSideRUSwap_actual : (cellSideRUSwap Y).hom ∈ (EActY).actual :=
  (EActY).comp_mem ((EActY).associator_mem _ _ _) ((EActY).comp_mem
    ((EActY).whiskerLeft_mem _ (cellTurnD_actual Y hcup true)) (cellTurnD_actual Y hcup false))

variable (hpiv : (Rn).PivotalBends')

set_option maxHeartbeats 1600000 in
include hcup hpiv in
/-- **The realization of the left action of the host on `d` with the blocks exchanged is the composite of the
realized turned actions**: `A_f r_f ∘ (1 ⊗ A_t r_t)`. -/
theorem heq_realNat_cellSideRUSwap_base :
    HEq (RN (cellSideRUSwap Y) (cellSideRUSwap_actual Y hcup))
      (RecordDatum.ocomp (RLaws) (RecordDatum.ocomp (RLaws)
        (RecordDatum.ocomp (RLaws) (RecordDatum.rightActD (RLaws) (cw true) rfl)
            (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) [cw true])
              (cellChartRec Y N R' X E hK hO false)))
          (cellBlockPass Y N R' X E hK hO false true))
        (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) [cw true, (Rn).dual (cw true), cw true,
            (Rn).dual (cw true)])
          (RecordDatum.ocomp (RLaws) (RecordDatum.ocomp (RLaws) (RecordDatum.rightActD (RLaws) (cw true) rfl)
            (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) [cw true]) (cellChartRec Y N R' X E hK hO true)))
          (cellBlockPass Y N R' X E hK hO true true)))) := by
  have hAt := cellTurnD_actual Y hcup false
  have hAf := cellTurnD_actual Y hcup true
  have hW : (blockWord Y false ◁ cellTurnD Y true).hom ∈ (EActY).actual := (EActY).whiskerLeft_mem _ hAf
  have hG := (EActY).comp_mem hW hAt
  have s1 := realNat_assoc_comp Y N R' X E hK hO hG (cellSideRUSwap_actual Y hcup)
  have s2 := (ocomp_realNat Y N R' X E hK hO hW hAt).symm
  have h0 : InducedCategory.Hom.hom (𝟙 (blockWord Y false)) ∈ (EActY).actual := (EActY).id_mem _
  have s3 := (realNat_of_eq Y N R' X E hK hO (MonoidalCategory.id_tensorHom _ _).symm hW
    (actual_tensorHom_cell Y h0 hAf)).trans (realNat_tensorHom Y N R' X E hK hO h0 hAf)
  have lAf : (Rn).LeftLinear (RN (cellTurnD Y true) hAf) := (Rn).leftLinear_leftExtend (RLaws) _
  have s5 := RecordDatum.otensor_ocomp_obimod (laws := RLaws) (cellBlockE Y N R' X E hK hO false)
    (RecordDatum.oid (RLaws) (cellWord Y N R' X E (wireListWord Y [true])))
    (RecordDatum.oid (RLaws) (cellWord Y N R' X E (blockWord Y false)))
    (RN (cellTurnD Y true) hAf) (RecordDatum.obimod_oid (RLaws) _) (RecordDatum.obimod_oid (RLaws) _)
  rw [RecordDatum.ocomp_oid_right, RecordDatum.ocomp_oid_left (RLaws) _ lAf] at s5
  have s6 := ocomp_realNat_blockE Y N R' X E hK hO hAt
  have key : RecordDatum.ocomp (RLaws) (RN (cellTurnD Y false) hAt)
      (RecordDatum.otensor (RLaws) (cellBlockE Y N R' X E hK hO false) (RN (cellTurnD Y true) hAf)) =
      RecordDatum.ocomp (RLaws) (RN (cellTurnD Y false) hAt)
        (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) (cellWord Y N R' X E (blockWord Y false)))
          (RN (cellTurnD Y true) hAf)) :=
    (congrArg (RecordDatum.ocomp (RLaws) (RN (cellTurnD Y false) hAt)) s5.symm).trans
      ((RecordDatum.ocomp_assoc (RLaws) _ _ _).trans
        (congrArg (fun f => RecordDatum.ocomp (RLaws) f (RecordDatum.otensor (RLaws)
          (RecordDatum.oid (RLaws) (cellWord Y N R' X E (blockWord Y false)))
          (RN (cellTurnD Y true) hAf))) s6))
  refine (heq_of_eq s1).trans ((RecordDatum.heq_ocast _ _ _).trans ?_)
  refine (heq_of_eq s2).trans ?_
  refine (RecordDatum.heq_ocomp (cellWord_tensor Y N R' X E _ _).symm (cellWord_tensor Y N R' X E _ _).symm rfl
    HEq.rfl ((heq_of_eq s3).trans (RecordDatum.heq_ocast _ _ _))).trans ?_
  refine (heq_of_eq key).trans ?_
  exact RecordDatum.heq_ocomp rfl rfl rfl (heq_realNat_cellTurnD Y N R' X E hK hO hcup hpiv false)
    (RecordDatum.heq_otensor rfl rfl rfl rfl (RecordDatum.heq_oid rfl)
      (heq_realNat_cellTurnD Y N R' X E hK hO hcup hpiv true))

set_option maxHeartbeats 1600000 in
include hcup in
/-- **The realization of the left action of the host on `d` with the blocks exchanged is the realization of
`cellSideRU` after the realized native twist beside `d`** (Lemmas 15.16 and 15.17). -/
theorem heq_realNat_cellSideRUSwap_twist :
    HEq (RN (cellSideRUSwap Y) (cellSideRUSwap_actual Y hcup))
      (RecordDatum.ocomp (RLaws) (RN (cellSideRU Y) (cellSideRU_actual Y hcup))
        (RecordDatum.ocast (Rn)
          (cellWord_tensor Y N R' X E (blockWord Y false ⊗ blockWord Y true) (wireListWord Y [true]))
          (cellWord_tensor Y N R' X E (blockWord Y true ⊗ blockWord Y false) (wireListWord Y [true]))
          (RecordDatum.otensor (RLaws) (RN (κY) (nativeTwist_actual Y))
            (RecordDatum.oid (RLaws) (cellWord Y N R' X E (wireListWord Y [true])))))) := by
  have hκ := nativeTwist_actual Y
  have hκW : ((κY) ▷ wireListWord Y [true]).hom ∈ (EActY).actual := (EActY).whiskerRight_mem _ hκ
  have e1 := realNat_of_eq Y N R' X E hK hO (cellSideRUSwap_eq Y hcup).symm (cellSideRUSwap_actual Y hcup)
    ((EActY).comp_mem hκW (cellSideRU_actual Y hcup))
  have e2 := (ocomp_realNat Y N R' X E hK hO hκW (cellSideRU_actual Y hcup)).symm
  refine (heq_of_eq (e1.trans e2)).trans ?_
  refine RecordDatum.heq_ocomp rfl rfl rfl HEq.rfl ?_
  have w := heq_realNat_whiskerRight' Y N R' X E hK hO hκ (wireListWord Y [true]) hκW
  have hid := realNat_id_wireSingle Y N R' X E hK hO true
  exact (w.trans (heq_of_eq (congrArg (RecordDatum.otensor (RLaws) (RN (κY) hκ)) hid))).trans
    (RecordDatum.heq_ocast _ _ _).symm

end RNatCell

end SymPlGH.Evaluation.Odd.Record
