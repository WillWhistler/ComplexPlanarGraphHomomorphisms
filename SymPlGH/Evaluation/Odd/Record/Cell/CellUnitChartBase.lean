module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellPhiHostChart
public import SymPlGH.Evaluation.Odd.Record.Cell.CellChartConjLift
public import SymPlGH.Evaluation.Odd.Record.Cell.CellChartCounitKills
public import SymPlGH.Evaluation.Odd.Record.Cell.CellVacPassNat
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostUnitWhole
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostLaws
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftVacuaUnitPass
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The chart of the two blocks carries the unit of the host to the cut cup (Section 15)

Lemma 15.17 (the chart of the two blocks), Lemma 15.16 (the chart carries
the unit `η ⊗ η` of the fine host to the unit of the pad algebra), Section 15 (the realized
units cut by the position), Section 15 (the product of the middle pair).

Let `Φ` be the chart of the two blocks through the passage (`cellPhi`), `u₀` the unscaled unit of the host and `F_b`
the chart of the block `b`.

* `RNatCell.unitWords_strandPass`: the strand of the first lift passes the unit of the second vacuum, so
  `u₀ ≫ c = λ⁻¹ ≫ (u_false ⊗ u_true)` for the passage `c` of the strand through the second block;
* `RNatCell.unit_cellPhi`: **`u₀ ≫ Φ = c_S² · (e ≫ cup_W)`**: each block chart carries its unit to the unit of the host
  followed by the chart of the host letters (the anchor), the chart is multiplicative and the twisted unit is a unit,
  and the anchor is `c_S` times the coevaluation cut by the position `e` of the cell;
* `RNatCell.realNat_unit_cellPhi`: **its realization**: with the realized position the cut of the empty identity by a
  central `x`, the opened chart `Φ₀` at the realized unit of the host is the opened cup of `W` after the right
  multiplication by `b c x`, `c` the value `c_S²` in the field of the record.
-/

@[expose] public section


noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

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
  Notation.StrandY_2 Notation.BWL_MPL

open scoped Notation.cSY Notation.CrossEY Notation.MuCY Notation.RN Notation.Unit₀Y_2 Notation.AWY Notation.PosEY
  Notation.FamY

set_option hygiene false in
local notation "JHA" => cellJHost Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos

set_option hygiene false in
local notation "U₂Y" => ((λ_ (𝟙_ (Detectors.Alpha.AWords (LObjY)))).inv ≫
  (cellUnitWord Y true ⊗ₘ cellUnitWord Y false) : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶
    blockWord Y true ⊗ blockWord Y false)

/-- **The strand of the first lift passes the unit of the second vacuum** (Lemma 15.16): the product of
the unscaled units of the two vacua followed by the passage of the strand of the first lift through the second block
is the product with its factors exchanged. -/
theorem unitWords_strandPass :
    U₂Y ≫ (StrandY true).pass (blockWord Y false) =
      (λ_ _).inv ≫ (cellUnitWord Y false ⊗ₘ cellUnitWord Y true) :=
  (Category.assoc _ _ _).trans (Detectors.Alpha.LiftVacuum.unitPair_strandPass (fun k => ((URealY) k).toReal)
    (fun k => ((URealY) k).retract) (fun k => ((URealY) k).unit_retract) (FixY) (HutY) Y.vacLaw ((VacY) true)
    ((VacY) false))

set_option maxHeartbeats 3700000

/-- **The twisted unit of the host on the two probe letters is a unit for the scaled product**:
`λ⁻¹ ≫ (η ⊗ η) ≫ μ = c_S η`. -/
theorem hostLetterUnit_mul :
    (λ_ _).inv ≫ (hostLetterUnit (Y := Y) ⊗ₘ hostLetterUnit (Y := Y)) ≫ Y.jHostMulL =
      (cSY) • hostLetterUnit (Y := Y) := by
  rw [jHostMulL_eq Y, Linear.comp_smul, Linear.comp_smul]
  refine congrArg ((cSY) • ·) ?_
  apply InducedCategory.hom_ext
  simp only [InducedCategory.comp_hom, Detectors.Alpha.AWords.tensorHom_hom,
    Detectors.Alpha.AWords.leftUnitor_inv_hom]
  exact (Category.assoc _ _ _).symm.trans (Detectors.unit_tensor_unit_mul _ _ (JHA).unit_mul)

set_option maxHeartbeats 200000

/-- **The anchor of the chart of the host letters** (Section 15): the twisted unit followed by the chart
of the host letters is `c_S` times the position of the cell followed by the adjoint of the cap of `W`. -/
theorem hostLetterUnit_jHostChartL_eq :
    hostLetterUnit (Y := Y) ≫ Y.jHostChartL = (cSY) • (cellPosAW Y ≫ (AWY).adjoint (cellCapW Y)) := by
  apply InducedCategory.hom_ext
  have hcut := state_cut_twoSided (Z := (ExtCY).letter false ⊗ (ExtCY).letter true)
    ((EDagY).adjoint (ExtCY).cap) (PosEY) (posE_idem Y)
  rw [Detectors.Alpha.AWords.smul_hom]
  exact (hostAnchor_ext Y).trans (congrArg ((cSY) • ·) hcut)

set_option maxHeartbeats 3300000

/-- **The chart of the two blocks carries the product of the unscaled units of the vacua to the cut
cup** (Lemma 15.17): `(u_true ⊗ u_false) ≫ Φ = c_S² · (e ≫ cap^† ≫ ρ⁻¹ ⊗ ρ⁻¹)`. -/
theorem unit_cellPhi :
    U₂Y ≫ cellPhi Y =
      ((cSY) * (cSY)) • (cellPosAW Y ≫ (AWY).adjoint (cellCapW Y) ≫ cellPadUnitors Y) := by
  have h1 := unitWords_strandPass Y
  have hm := cellHostChartPad_mul Y
  have hu := hostLetterUnit_mul Y
  have ha := hostLetterUnit_jHostChartL_eq Y
  have hcf := cellChart_anchor Y false
  have hct := cellChart_anchor Y true
  have e1 : U₂Y ≫ cellPhi Y = ((U₂Y ≫ (StrandY true).pass (blockWord Y false)) ≫
      (cellChart Y false ⊗ₘ cellChart Y true)) ≫ cellPairMid Y := by
    delta cellPhi
    simp only [Category.assoc]
  have e2 : (U₂Y ≫ (StrandY true).pass (blockWord Y false)) ≫ (cellChart Y false ⊗ₘ cellChart Y true) =
      (λ_ _).inv ≫ (hostLetterUnit (Y := Y) ⊗ₘ hostLetterUnit (Y := Y)) ≫
        ((Y.jHostChartL ≫ cellPadUnitors Y) ⊗ₘ (Y.jHostChartL ≫ cellPadUnitors Y)) := by
    refine (congrArg (· ≫ (cellChart Y false ⊗ₘ cellChart Y true)) h1).trans ?_
    rw [Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom, hcf, hct]
    simp only [MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc]
  refine e1.trans ((congrArg (· ≫ cellPairMid Y) e2).trans ?_)
  calc ((λ_ _).inv ≫ (hostLetterUnit (Y := Y) ⊗ₘ hostLetterUnit (Y := Y)) ≫
        ((Y.jHostChartL ≫ cellPadUnitors Y) ⊗ₘ (Y.jHostChartL ≫ cellPadUnitors Y))) ≫ cellPairMid Y
      = (λ_ _).inv ≫ (hostLetterUnit (Y := Y) ⊗ₘ hostLetterUnit (Y := Y)) ≫
        (((Y.jHostChartL ≫ cellPadUnitors Y) ⊗ₘ (Y.jHostChartL ≫ cellPadUnitors Y)) ≫ cellPairMid Y) := by
        simp only [Category.assoc]
    _ = (λ_ _).inv ≫ (hostLetterUnit (Y := Y) ⊗ₘ hostLetterUnit (Y := Y)) ≫
        (Y.jHostMulL ≫ Y.jHostChartL ≫ cellPadUnitors Y) :=
        congrArg (fun t => (λ_ _).inv ≫ (hostLetterUnit (Y := Y) ⊗ₘ hostLetterUnit (Y := Y)) ≫ t) hm
    _ = ((λ_ _).inv ≫ (hostLetterUnit (Y := Y) ⊗ₘ hostLetterUnit (Y := Y)) ≫ Y.jHostMulL) ≫
        (Y.jHostChartL ≫ cellPadUnitors Y) := by
        simp only [Category.assoc]
    _ = ((cSY) • hostLetterUnit (Y := Y)) ≫ (Y.jHostChartL ≫ cellPadUnitors Y) :=
        congrArg (· ≫ (Y.jHostChartL ≫ cellPadUnitors Y)) hu
    _ = (cSY) • ((hostLetterUnit (Y := Y) ≫ Y.jHostChartL) ≫ cellPadUnitors Y) :=
        (Linear.smul_comp _ _ _ _ _ _).trans (congrArg ((cSY) • ·) (Category.assoc _ _ _).symm)
    _ = (cSY) • (((cSY) • (cellPosAW Y ≫ (AWY).adjoint (cellCapW Y))) ≫ cellPadUnitors Y) :=
        congrArg (fun t => (cSY) • (t ≫ cellPadUnitors Y)) ha
    _ = ((cSY) * (cSY)) • (cellPosAW Y ≫ (AWY).adjoint (cellCapW Y) ≫ cellPadUnitors Y) :=
        (congrArg ((cSY) • ·) ((Linear.smul_comp _ _ _ _ _ _).trans
          (congrArg ((cSY) • ·) (Category.assoc _ _ _)))).trans (smul_smul _ _ _)

set_option maxHeartbeats 200000

variable (hcup : cupWire Y ∈ (EActY).actual) (hpiv : (Rn).PivotalBends')

/-- The cup of the wire read on the one-letter words is realized as the opened cup of `W`. -/
theorem realNat_capAdj_pad (hcapA : capAdjWire Y ∈ (EActY).actual) :
    RN ((AWY).adjoint (cellCapW Y) ≫ cellPadUnitors Y)
        ((EActY).comp_mem ((EActY).adjoint_mem (ExtCY).cap_actual) (cellPadUnitors_actual Y)) =
      RecordDatum.ocup (RLaws) (cw false) := by
  have hr : (AlphY).realize ((AWY).adjoint (cellCapW Y) ≫ cellPadUnitors Y).hom =
      eqToHom (congrArg (ExtCY).wordObj (rfl : (AlphY).rword (𝟙_ (Detectors.Alpha.AWords (LObjY))) = [])) ≫
        capAdjWire Y ≫ eqToHom (congrArg (ExtCY).wordObj (rfl : (AlphY).rword
          (wireListWord Y [false] ⊗ wireListWord Y [true]) = [false, true])).symm := by
    simp only [eqToHom_refl, Category.id_comp]
    exact ((realize_comp_cellPadUnitors Y _).trans (realize_cellCapW_adj Y)).trans (Category.comp_id _).symm
  have e := ocast_realNat_eq_realWire Y N R' X E hK hO ((AWY).adjoint (cellCapW Y) ≫ cellPadUnitors Y)
    ((EActY).comp_mem ((EActY).adjoint_mem (ExtCY).cap_actual) (cellPadUnitors_actual Y)) rfl rfl
    (capAdjWire Y) hcapA hr
  exact eq_of_heq ((RecordDatum.heq_ocast _ _ _).symm.trans
    (heq_of_eq (e.trans (realWire_capAdj Y N R' X E hK hO hcapA))))

set_option maxHeartbeats 8600000

include hcup hpiv in
/-- **The opened chart of the two blocks at the realized unit of the host is the cut cup**
(Section 15): when the realized position of the cell is the cut of the empty identity by a central `x`, the opened chart
`Φ₀ = (dᵛ ◁ rightActD) ∘ (F_false ⊗ F_true) ∘ c` at the realized unit of the host is the opened cup of `W` after the
right multiplication by `b c x`, with `b` the scale of the unit and `c` the value `c_S²` in the field of the record. -/
theorem realNat_unit_cellPhi (hcapA : capAdjWire Y ∈ (EActY).actual) {x : (Rn).Reg → X.L.K} (hxc : (Rn).IsCentral x)
    (hpx : RN (cellPosAW Y) (cellPosAW_actual Y) =
      RecordDatum.ocut (Rn) x (RecordDatum.oid (RLaws) (cellWord Y N R' X E (𝟙_ _)))) :
    ∃ c : X.L.K, X.L.complexEmbedding c = (cSY) * (cSY) ∧
      RecordDatum.ocomp (RLaws)
          (RecordDatum.ocomp (RLaws)
            (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) [cw false])
              (RecordDatum.rightActD (RLaws) (cw true) rfl))
            (RecordDatum.ocomp (RLaws) (u := BWL ++ BWL) (v := BWL ++ BWL) (w := MPL ++ MPL)
              (RecordDatum.otensor (RLaws) (cellChartRec Y N R' X E hK hO false)
                (cellChartRec Y N R' X E hK hO true))
              (realNat Y N R' X E hK hO ((StrandY true).pass (blockWord Y false)) (cellStrand_pass_actual Y true _) :
                (Rn).OMap (BWL ++ BWL) (BWL ++ BWL))))
          (cellHostUnit Y N R' X E hK hO (wholeHostCode Y)) =
        RecordDatum.ocomp (RLaws) (RecordDatum.ocup (RLaws) (cw false))
          (RecordDatum.rmulO (RLaws) ((X.ι (wholeHostCode Y).b_field.choose * c) • x)) := by
  obtain ⟨t, _, ht⟩ := chartScale_inv_field Y
  have hc : X.L.complexEmbedding (X.ι (t⁻¹ * t⁻¹)) = (cSY) * (cSY) := by
    rw [X.hι, map_mul, map_inv₀, ht, inv_inv]
  refine ⟨X.ι (t⁻¹ * t⁻¹), hc, ?_⟩
  have hU := CellWordCode.hu (wholeHostCode Y)
  have hUU : Unit₀Y = U₂Y := by
    apply InducedCategory.hom_ext
    simp only [InducedCategory.comp_hom, Detectors.Alpha.AWords.tensorHom_hom,
      Detectors.Alpha.AWords.leftUnitor_inv_hom]
    rfl
  have hU2 : (U₂Y).hom ∈ (EActY).actual := (congrArg (fun f => f.hom ∈ (EActY).actual) hUU).mp hU
  have hRU : RN (Unit₀Y) hU = RN (U₂Y) hU2 := realNat_of_eq Y N R' X E hK hO hUU hU hU2
  have hΦa := cellPhi_actual Y hcup
  have hpos := cellPosAW_actual Y
  have hC : ((AWY).adjoint (cellCapW Y) ≫ cellPadUnitors Y).hom ∈ (EActY).actual :=
    (EActY).comp_mem ((EActY).adjoint_mem (ExtCY).cap_actual) (cellPadUnitors_actual Y)
  have hG := (EActY).comp_mem hpos hC
  have hUP := (EActY).comp_mem hU2 hΦa
  have hS : (((cSY) * (cSY)) • (cellPosAW Y ≫ (AWY).adjoint (cellCapW Y) ≫ cellPadUnitors Y)).hom ∈
      (EActY).actual := (congrArg (fun f => f.hom ∈ (EActY).actual) (unit_cellPhi Y)).mp hUP
  have e1 := ocomp_realNat Y N R' X E hK hO hU2 hΦa
  have b1 := realNat_cellPhi Y N R' X E hK hO hcup hpiv
  have e2 := realNat_of_eq Y N R' X E hK hO (unit_cellPhi Y) hUP hS
  have e3 : RN (((cSY) * (cSY)) • (cellPosAW Y ≫ (AWY).adjoint (cellCapW Y) ≫ cellPadUnitors Y)) hS =
      X.ι (t⁻¹ * t⁻¹) • RN (cellPosAW Y ≫ (AWY).adjoint (cellCapW Y) ≫ cellPadUnitors Y) hG := by
    have hT1 := cellTransport_smul Y ((cSY) * (cSY))
      (cellPosAW Y ≫ (AWY).adjoint (cellCapW Y) ≫ cellPadUnitors Y)
    have hT : (CTY) (((cSY) * (cSY)) • (cellPosAW Y ≫ (AWY).adjoint (cellCapW Y) ≫ cellPadUnitors Y)) =
        X.L.complexEmbedding (X.ι (t⁻¹ * t⁻¹)) •
          (CTY) (cellPosAW Y ≫ (AWY).adjoint (cellCapW Y) ≫ cellPadUnitors Y) :=
      hT1.trans (congrArg (· • (CTY) (cellPosAW Y ≫ (AWY).adjoint (cellCapW Y) ≫ cellPadUnitors Y)) hc.symm)
    exact realNatAt_smul_of Y N R' X E hK hO (g := cellPosAW Y ≫ (AWY).adjoint (cellCapW Y) ≫ cellPadUnitors Y)
      (g' := ((cSY) * (cSY)) • (cellPosAW Y ≫ (AWY).adjoint (cellCapW Y) ≫ cellPadUnitors Y)) hG hS
      (X.ι (t⁻¹ * t⁻¹)) hT (cellWordEquiv Y N R' X E _) (cellWordEquiv Y N R' X E _)
  have e4 := ocomp_realNat Y N R' X E hK hO hpos hC
  have e5 := realNat_capAdj_pad Y N R' X E hK hO hcapA
  have hr : RecordDatum.rmulO (RLaws) x =
      RecordDatum.ocut (Rn) x (RecordDatum.oid (RLaws) (cellWord Y N R' X E (𝟙_ _))) :=
    RecordDatum.rmulO_eq_ocut hxc
  have hu : cellHostUnit Y N R' X E hK hO (wholeHostCode Y) =
      X.ι (wholeHostCode Y).b_field.choose • RN (Unit₀Y) hU := cellHostUnit_wholeHostCode Y N R' X E hK hO
  have f1 := congrArg (RecordDatum.ocomp (RLaws)
      (RecordDatum.ocomp (RLaws)
        (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) [cw false])
          (RecordDatum.rightActD (RLaws) (cw true) rfl))
        (RecordDatum.ocomp (RLaws) (u := BWL ++ BWL) (v := BWL ++ BWL) (w := MPL ++ MPL)
          (RecordDatum.otensor (RLaws) (cellChartRec Y N R' X E hK hO false) (cellChartRec Y N R' X E hK hO true))
          (realNat Y N R' X E hK hO ((StrandY true).pass (blockWord Y false)) (cellStrand_pass_actual Y true _) :
            (Rn).OMap (BWL ++ BWL) (BWL ++ BWL))))) (hu.trans (congrArg (X.ι (wholeHostCode Y).b_field.choose • ·) hRU))
  refine f1.trans ((ocomp_smul_right _ _ _).trans ?_)
  refine (congrArg (fun F => X.ι (wholeHostCode Y).b_field.choose • RecordDatum.ocomp (RLaws) F (RN (U₂Y) hU2))
    b1.symm).trans ?_
  refine (congrArg (X.ι (wholeHostCode Y).b_field.choose • ·) (e1.trans (e2.trans e3))).trans ?_
  refine (congrArg (fun F => X.ι (wholeHostCode Y).b_field.choose • (X.ι (t⁻¹ * t⁻¹) • F)) e4.symm).trans ?_
  refine (congrArg (fun F => X.ι (wholeHostCode Y).b_field.choose • (X.ι (t⁻¹ * t⁻¹) •
    RecordDatum.ocomp (RLaws) F (RN (cellPosAW Y) hpos))) e5).trans ?_
  refine (congrArg (fun F => X.ι (wholeHostCode Y).b_field.choose • (X.ι (t⁻¹ * t⁻¹) •
    RecordDatum.ocomp (RLaws) (RecordDatum.ocup (RLaws) (cw false)) F)) (hpx.trans hr.symm)).trans ?_
  exact (smul_smul _ _ _).trans ((ocomp_smul_right _ _ _).symm.trans
    (congrArg (RecordDatum.ocomp (RLaws) (RecordDatum.ocup (RLaws) (cw false))) (RecordDatum.rmulO_smul _ _).symm))

set_option maxHeartbeats 200000

end RNatCell

end SymPlGH.Evaluation.Odd.Record
