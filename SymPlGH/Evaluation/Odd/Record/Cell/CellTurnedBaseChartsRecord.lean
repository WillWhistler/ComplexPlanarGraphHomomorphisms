module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnedBaseCharts
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostLaws
public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedChartLaws
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWordRead
public import SymPlGH.Evaluation.Odd.Record.LetterCableBends
public import SymPlGH.Evaluation.Odd.Record.VerificationInvariants
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The chart laws of the turned actions at the base of the cell, realized and read (Lemma 15.17)

Lemma 15.17 (the opposite action and the right trace), Section 15.

* `RNatCell.cellHostPadScale_field`: the scale `c` of the pad algebra is the value of a field element, `ξ c² = a`;
* `RNatCell.realNat_cellMidMul`, `RNatCell.wordRd_realNat_cellMidMul`: the product of the middle pair is realized as
  `[dᵛ]` beside the record right action, read as the product of the record middle pair;
* `RNatCell.cellTurned_chartMul`, `RNatCell.cellTurned_chartTwist`, `RNatCell.cellTurned_chartTwistBack`: **the chart
  laws `hF_b`, `hμ`, `hcμ`** of the turned actions at the base of the cell, read from the chart laws on the words.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record.RecordDatum

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Chains
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **The product of the middle pair `[dᵛ, d]` as an opened map**: `[dᵛ]` beside the right action of the pair on `d`.
-/
def midMulO (d : Fin R.letters) (hdd : R.dual (R.dual d) = d) :
    R.OMap ([R.dual d, d] ++ [R.dual d, d]) [R.dual d, d] :=
  otensor laws (oid laws [R.dual d]) (rightActD laws d hdd)

/-- The middle multiplication is a bimodule map. -/
theorem obimod_midMulO (d : Fin R.letters) (hdd : R.dual (R.dual d) = d) : R.OBimod laws (midMulO (laws := laws) d
  hdd) :=
  obimod_otensor (obimod_oid laws _) (obimod_rightActD d hdd)

/-- **The product of two opened charts in the middle pair, read** (Section 15): the reading of `(F₁ ⊗ F₂)` followed by
the product of the middle pair is the product of the record middle pair on the readings. -/
theorem wordRd_chartPair_midEnd {u₁ u₂ : List (Fin R.letters)} (d : Fin R.letters) (hdd : R.dual (R.dual d) = d)
    {F₁ : R.OMap u₁ [R.dual d, d]} {F₂ : R.OMap u₂ [R.dual d, d]} (h₁ : R.OBimod laws F₁) (h₂ : R.OBimod laws F₂) :
    wordRd laws (ocomp laws (midMulO (laws := laws) d hdd) (otensor laws F₁ F₂)) =
      (wordRd laws F₁ ⊗ₘ wordRd laws F₂) ≫ (midEnd laws d hdd).mul := by
  rw [wordRd_ocomp laws (obimod_otensor h₁ h₂) (obimod_midMulO d hdd), wordRd_otensor laws h₁ h₂]
  unfold midMulO
  rw [wordRd_otensor_oid_left laws [R.dual d] (obimod_rightActD d hdd), wordRd_rightActD,
    EndAlgebra.mul_eq_whiskerLeft_rightAct]
  exact congrArg (_ ≫ ·) (Category.id_comp _).symm

end SymPlGH.Evaluation.Odd.Record.RecordDatum

namespace SymPlGH.Evaluation.Odd.Record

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


open scoped Notation.Rn Notation.RLaws Notation.LObjY Notation.AlphY Notation.EActY Notation.EDagY Notation.ExtCY_2
  Notation.cw Notation.VacY Notation.ExtY Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2
  Notation.PassY Notation.CrossEY Notation.MuCY Notation.padIncl Notation.WCY Notation.BraidedY Notation.Ut_Uf
  Notation.κY Notation.mulY Notation.CTY Notation.StrandY_2 Notation.RN Notation.Rb_3 Notation.lawsb_3 Notation.dW_2
  Notation.BW_MW


/-- **The scale of the pad algebra is the value of an element of the field of the record**, and the turned scale times
its square is the scale `a` of the host (Lemma 15.17). -/
theorem cellHostPadScale_field : ∃ c : X.L.K, X.L.complexEmbedding c = cellHostPadScale pair ∧
    cellTurnedScale Y X * (c * c) = X.ι (wholeHostCode Y).a_field.choose := by
  have r1 : ∃ r : D.presentation.field.K, D.presentation.field.complexEmbedding r = balancedCopyScale q :=
    Y.roots q le_rfl
  have r2 : ∃ r : D.presentation.field.K, D.presentation.field.complexEmbedding r =
      balancedCopyScale (q / pair.rightSupport.card) := Y.roots _ (Nat.div_le_self _ _)
  have r3 : ∃ r : D.presentation.field.K, D.presentation.field.complexEmbedding r =
      balancedCopyScale (q / pair.leftSupport.card) := Y.roots _ (Nat.div_le_self _ _)
  obtain ⟨rq, hrq⟩ := r1
  obtain ⟨rn, hrn⟩ := r2
  obtain ⟨rm, hrm⟩ := r3
  have e1 : D.presentation.field.complexEmbedding (rq * (rn * rm)⁻¹) = cellHostPadScale pair := by
    rw [map_mul, map_inv₀, map_mul, hrq, hrn, hrm, cellHostPadScale_eq_sqrt]
  have e : X.L.complexEmbedding (X.ι (rq * (rn * rm)⁻¹)) = cellHostPadScale pair := (X.hι _).trans e1
  refine ⟨X.ι (rq * (rn * rm)⁻¹), e, X.L.complexEmbedding.injective ?_⟩
  have ha := cellHost_a_emb (Y := Y) (X := X) (K := wholeHostCode Y)
  have hs := cellTurnedScale_emb (Y := Y) (X := X)
  have hsq := cellHostPadScale_sq (pair := pair)
  have hn : ((turnedClassCount pair : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr turnedClassCount_ne
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Y.positive.ne'
  calc X.L.complexEmbedding (cellTurnedScale Y X * (X.ι (rq * (rn * rm)⁻¹) * X.ι (rq * (rn * rm)⁻¹)))
      = X.L.complexEmbedding (cellTurnedScale Y X) * (X.L.complexEmbedding (X.ι (rq * (rn * rm)⁻¹)) *
          X.L.complexEmbedding (X.ι (rq * (rn * rm)⁻¹))) := by rw [map_mul, map_mul]
    _ = hostScaleA Y * ((turnedClassCount pair : ℕ) : ℂ) / (q : ℂ) *
          ((q : ℂ) / ((turnedClassCount pair : ℕ) : ℂ)) := by rw [hs, e, hsq]
    _ = hostScaleA Y := by field_simp
    _ = _ := ha.symm


/-! ### The chart laws of the turned actions at the base of the cell, realized and read -/

set_option hygiene false in
local notation "MWn" => RecordDatum.midEnd (RLaws) (cw true) rfl

variable (hcup : cupWire Y ∈ (EActY).actual) (hpiv : (Rn).PivotalBends')

include hcup in
/-- The middle multiplication of the cell is actual. -/
theorem cellMidMul_actual : (cellMidMul Y).hom ∈ (EActY).actual :=
  (EActY).comp_mem ((EActY).associator_mem _ _ _) ((EActY).whiskerLeft_mem _ (cellRightActD_actual Y hcup))

include hcup hpiv in
/-- **The product of the middle pair is realized as `[dᵛ]` beside the record right action of the pair on `d`.** -/
theorem realNat_cellMidMul :
    RN (cellMidMul Y) (cellMidMul_actual Y hcup) =
      RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) [cw false]) (RecordDatum.rightActD (RLaws) (cw true) rfl)
        := by
  have hW : (wireListWord Y [false] ◁ cellRightActD Y).hom ∈ (EActY).actual :=
    (EActY).whiskerLeft_mem _ (cellRightActD_actual Y hcup)
  have m1 := (heq_of_eq (realNat_assoc_comp Y N R' X E hK hO hW (cellMidMul_actual Y hcup))).trans
    (RecordDatum.heq_ocast _ _ _)
  have m2 := (heq_of_eq ((realNat_of_eq Y N R' X E hK hO
    (MonoidalCategory.id_tensorHom (wireListWord Y [false]) (cellRightActD Y)).symm hW
    (actual_tensorHom_cell Y ((EActY).id_mem _) (cellRightActD_actual Y hcup))).trans
      (realNat_tensorHom Y N R' X E hK hO ((EActY).id_mem _) (cellRightActD_actual Y hcup)))).trans
    (RecordDatum.heq_ocast _ _ _)
  exact eq_of_heq (m1.trans (m2.trans (RecordDatum.heq_otensor rfl rfl rfl rfl
    (heq_of_eq (realNat_id_wireSingle Y N R' X E hK hO false)) (heq_realNat_cellRightActD Y N R' X E hK hO hcup hpiv))))

include hcup hpiv in
/-- The realized product of the middle pair as the opened product of the middle pair. -/
theorem realNat_cellMidMulO :
    RN (cellMidMul Y) (cellMidMul_actual Y hcup) = RecordDatum.midMulO (laws := RLaws) (cw true) rfl :=
  realNat_cellMidMul Y N R' X E hK hO hcup hpiv

include hcup hpiv in
/-- The realization of the middle multiplication is a bimodule map. -/
theorem obimod_realNat_cellMidMul : (Rn).OBimod (RLaws) (RN (cellMidMul Y) (cellMidMul_actual Y hcup)) := by
  rw [realNat_cellMidMul Y N R' X E hK hO hcup hpiv]
  exact RecordDatum.obimod_otensor (RecordDatum.obimod_oid _ _) (RecordDatum.obimod_rightActD _ _)

/-- The realization of two charts side by side is the tensor product of the realized charts. -/
theorem realNat_chartTensor (a b : Bool) :
    RN (cellChart Y a ⊗ₘ cellChart Y b) (actual_tensorHom_cell Y (cellChart_actual Y a) (cellChart_actual Y b)) =
      RecordDatum.otensor (RLaws) (cellChartRec Y N R' X E hK hO a) (cellChartRec Y N R' X E hK hO b) :=
  eq_of_heq ((heq_of_eq (realNat_tensorHom Y N R' X E hK hO (cellChart_actual Y a) (cellChart_actual Y b))).trans
    (RecordDatum.heq_ocast _ _ _))

include hcup hpiv in
/-- The realized product of two charts in the middle pair is a bimodule map. -/
theorem obimod_realNat_chartPair (a b : Bool) (hNC : ∀ b, CellNatural Y N R' X E (cellChart Y b))
    (h : ((cellChart Y a ⊗ₘ cellChart Y b) ≫ cellMidMul Y).hom ∈ (EActY).actual) :
    (Rn).OBimod (RLaws) (RN ((cellChart Y a ⊗ₘ cellChart Y b) ≫ cellMidMul Y) h) := by
  have hT := actual_tensorHom_cell Y (cellChart_actual Y a) (cellChart_actual Y b)
  have hTo : (Rn).OBimod (RLaws) (RN (cellChart Y a ⊗ₘ cellChart Y b) hT) :=
    (congrArg (fun t => (Rn).OBimod (RLaws) t) (realNat_chartTensor Y N R' X E hK hO a b)).mpr
      (RecordDatum.obimod_otensor (obimod_realNat Y N R' X E hK hO (cellChart_actual Y a) (hNC a))
        (obimod_realNat Y N R' X E hK hO (cellChart_actual Y b) (hNC b)))
  have e0 := (ocomp_realNat Y N R' X E hK hO hT (cellMidMul_actual Y hcup)).symm
  have o := RecordDatum.obimod_ocomp (obimod_realNat_cellMidMul Y N R' X E hK hO hcup hpiv) hTo
  exact (congrArg (fun t => (Rn).OBimod (RLaws) t) e0).mpr o

set_option maxHeartbeats 3000000 in
include hcup hpiv in
/-- The word reading of the realized chart pair at `true, true`. -/
theorem wordRd_realNat_chartPair_tt (hNC : ∀ b, CellNatural Y N R' X E (cellChart Y b))
    (h : ((cellChart Y true ⊗ₘ cellChart Y true) ≫ cellMidMul Y).hom ∈ (EActY).actual) :
    RecordDatum.wordRd (RLaws) (RN ((cellChart Y true ⊗ₘ cellChart Y true) ≫ cellMidMul Y) h) =
      (RecordDatum.wordRd (RLaws) (cellChartRec Y N R' X E hK hO true) ⊗ₘ
        RecordDatum.wordRd (RLaws) (cellChartRec Y N R' X E hK hO true)) ≫ (MWn).mul := by
  have hT := actual_tensorHom_cell Y (cellChart_actual Y true) (cellChart_actual Y true)
  have e0 : RN ((cellChart Y true ⊗ₘ cellChart Y true) ≫ cellMidMul Y) h =
      RecordDatum.ocomp (RLaws) (RecordDatum.midMulO (laws := RLaws) (cw true) rfl)
        (RecordDatum.otensor (RLaws) (cellChartRec Y N R' X E hK hO true) (cellChartRec Y N R' X E hK hO true)) :=
    (ocomp_realNat Y N R' X E hK hO hT (cellMidMul_actual Y hcup)).symm.trans
      ((congrArg (fun t => RecordDatum.ocomp (RLaws) t (RN (cellChart Y true ⊗ₘ cellChart Y true) hT))
        (realNat_cellMidMulO Y N R' X E hK hO hcup hpiv)).trans
        (congrArg (RecordDatum.ocomp (RLaws) (RecordDatum.midMulO (laws := RLaws) (cw true) rfl))
          (realNat_chartTensor Y N R' X E hK hO true true)))
  have g := RecordDatum.wordRd_chartPair_midEnd (laws := RLaws) (cw true) rfl
    (obimod_realNat Y N R' X E hK hO (cellChart_actual Y true) (hNC true))
    (obimod_realNat Y N R' X E hK hO (cellChart_actual Y true) (hNC true))
  exact (congrArg (RecordDatum.wordRd (RLaws)) e0).trans g

set_option maxHeartbeats 3000000 in
include hcup hpiv in
/-- The word reading of the realized chart pair at `true, false`. -/
theorem wordRd_realNat_chartPair_tf (hNC : ∀ b, CellNatural Y N R' X E (cellChart Y b))
    (h : ((cellChart Y true ⊗ₘ cellChart Y false) ≫ cellMidMul Y).hom ∈ (EActY).actual) :
    RecordDatum.wordRd (RLaws) (RN ((cellChart Y true ⊗ₘ cellChart Y false) ≫ cellMidMul Y) h) =
      (RecordDatum.wordRd (RLaws) (cellChartRec Y N R' X E hK hO true) ⊗ₘ
        RecordDatum.wordRd (RLaws) (cellChartRec Y N R' X E hK hO false)) ≫ (MWn).mul := by
  have hT := actual_tensorHom_cell Y (cellChart_actual Y true) (cellChart_actual Y false)
  have e0 : RN ((cellChart Y true ⊗ₘ cellChart Y false) ≫ cellMidMul Y) h =
      RecordDatum.ocomp (RLaws) (RecordDatum.midMulO (laws := RLaws) (cw true) rfl)
        (RecordDatum.otensor (RLaws) (cellChartRec Y N R' X E hK hO true) (cellChartRec Y N R' X E hK hO false)) :=
    (ocomp_realNat Y N R' X E hK hO hT (cellMidMul_actual Y hcup)).symm.trans
      ((congrArg (fun t => RecordDatum.ocomp (RLaws) t (RN (cellChart Y true ⊗ₘ cellChart Y false) hT))
        (realNat_cellMidMulO Y N R' X E hK hO hcup hpiv)).trans
        (congrArg (RecordDatum.ocomp (RLaws) (RecordDatum.midMulO (laws := RLaws) (cw true) rfl))
          (realNat_chartTensor Y N R' X E hK hO true false)))
  have g := RecordDatum.wordRd_chartPair_midEnd (laws := RLaws) (cw true) rfl
    (obimod_realNat Y N R' X E hK hO (cellChart_actual Y true) (hNC true))
    (obimod_realNat Y N R' X E hK hO (cellChart_actual Y false) (hNC false))
  exact (congrArg (RecordDatum.wordRd (RLaws)) e0).trans g

set_option maxHeartbeats 3000000 in
include hcup hpiv in
/-- The word reading of the realized chart pair at `false, true`. -/
theorem wordRd_realNat_chartPair_ft (hNC : ∀ b, CellNatural Y N R' X E (cellChart Y b))
    (h : ((cellChart Y false ⊗ₘ cellChart Y true) ≫ cellMidMul Y).hom ∈ (EActY).actual) :
    RecordDatum.wordRd (RLaws) (RN ((cellChart Y false ⊗ₘ cellChart Y true) ≫ cellMidMul Y) h) =
      (RecordDatum.wordRd (RLaws) (cellChartRec Y N R' X E hK hO false) ⊗ₘ
        RecordDatum.wordRd (RLaws) (cellChartRec Y N R' X E hK hO true)) ≫ (MWn).mul := by
  have hT := actual_tensorHom_cell Y (cellChart_actual Y false) (cellChart_actual Y true)
  have e0 : RN ((cellChart Y false ⊗ₘ cellChart Y true) ≫ cellMidMul Y) h =
      RecordDatum.ocomp (RLaws) (RecordDatum.midMulO (laws := RLaws) (cw true) rfl)
        (RecordDatum.otensor (RLaws) (cellChartRec Y N R' X E hK hO false) (cellChartRec Y N R' X E hK hO true)) :=
    (ocomp_realNat Y N R' X E hK hO hT (cellMidMul_actual Y hcup)).symm.trans
      ((congrArg (fun t => RecordDatum.ocomp (RLaws) t (RN (cellChart Y false ⊗ₘ cellChart Y true) hT))
        (realNat_cellMidMulO Y N R' X E hK hO hcup hpiv)).trans
        (congrArg (RecordDatum.ocomp (RLaws) (RecordDatum.midMulO (laws := RLaws) (cw true) rfl))
          (realNat_chartTensor Y N R' X E hK hO false true)))
  have g := RecordDatum.wordRd_chartPair_midEnd (laws := RLaws) (cw true) rfl
    (obimod_realNat Y N R' X E hK hO (cellChart_actual Y false) (hNC false))
    (obimod_realNat Y N R' X E hK hO (cellChart_actual Y true) (hNC true))
  exact (congrArg (RecordDatum.wordRd (RLaws)) e0).trans g

set_option maxHeartbeats 3000000 in
include hcup hpiv in
/-- The word reading of the realized chart pair at `false, false`. -/
theorem wordRd_realNat_chartPair_ff (hNC : ∀ b, CellNatural Y N R' X E (cellChart Y b))
    (h : ((cellChart Y false ⊗ₘ cellChart Y false) ≫ cellMidMul Y).hom ∈ (EActY).actual) :
    RecordDatum.wordRd (RLaws) (RN ((cellChart Y false ⊗ₘ cellChart Y false) ≫ cellMidMul Y) h) =
      (RecordDatum.wordRd (RLaws) (cellChartRec Y N R' X E hK hO false) ⊗ₘ
        RecordDatum.wordRd (RLaws) (cellChartRec Y N R' X E hK hO false)) ≫ (MWn).mul := by
  have hT := actual_tensorHom_cell Y (cellChart_actual Y false) (cellChart_actual Y false)
  have e0 : RN ((cellChart Y false ⊗ₘ cellChart Y false) ≫ cellMidMul Y) h =
      RecordDatum.ocomp (RLaws) (RecordDatum.midMulO (laws := RLaws) (cw true) rfl)
        (RecordDatum.otensor (RLaws) (cellChartRec Y N R' X E hK hO false) (cellChartRec Y N R' X E hK hO false)) :=
    (ocomp_realNat Y N R' X E hK hO hT (cellMidMul_actual Y hcup)).symm.trans
      ((congrArg (fun t => RecordDatum.ocomp (RLaws) t (RN (cellChart Y false ⊗ₘ cellChart Y false) hT))
        (realNat_cellMidMulO Y N R' X E hK hO hcup hpiv)).trans
        (congrArg (RecordDatum.ocomp (RLaws) (RecordDatum.midMulO (laws := RLaws) (cw true) rfl))
          (realNat_chartTensor Y N R' X E hK hO false false)))
  have g := RecordDatum.wordRd_chartPair_midEnd (laws := RLaws) (cw true) rfl
    (obimod_realNat Y N R' X E hK hO (cellChart_actual Y false) (hNC false))
    (obimod_realNat Y N R' X E hK hO (cellChart_actual Y false) (hNC false))
  exact (congrArg (RecordDatum.wordRd (RLaws)) e0).trans g

include hcup hpiv in
/-- **The product of two realized charts in the middle pair, read**: the reading of the realization of
`(F_a ⊗ F_b) ≫ μ` is `(F_a ⊗ F_b) ≫ μ` of the readings. -/
theorem wordRd_realNat_chartPair (a b : Bool) (hNC : ∀ b, CellNatural Y N R' X E (cellChart Y b))
    (h : ((cellChart Y a ⊗ₘ cellChart Y b) ≫ cellMidMul Y).hom ∈ (EActY).actual) :
    RecordDatum.wordRd (RLaws) (RN ((cellChart Y a ⊗ₘ cellChart Y b) ≫ cellMidMul Y) h) =
      (RecordDatum.wordRd (RLaws) (cellChartRec Y N R' X E hK hO a) ⊗ₘ
        RecordDatum.wordRd (RLaws) (cellChartRec Y N R' X E hK hO b)) ≫ (MWn).mul := by
  cases a <;> cases b
  · exact wordRd_realNat_chartPair_ff Y N R' X E hK hO hcup hpiv hNC h
  · exact wordRd_realNat_chartPair_ft Y N R' X E hK hO hcup hpiv hNC h
  · exact wordRd_realNat_chartPair_tf Y N R' X E hK hO hcup hpiv hNC h
  · exact wordRd_realNat_chartPair_tt Y N R' X E hK hO hcup hpiv hNC h

set_option maxHeartbeats 1500000 in
include hcup hpiv in
/-- The chart law of the turned action at `true`. -/
theorem cellTurned_chartMul_t (hNC : ∀ x, CellNatural Y N R' X E (cellChart Y x))
    (hm : (mulY true).hom ∈ (EActY).actual) (hNm : CellNatural Y N R' X E (mulY true)) (c : X.L.K)
    (hc : X.L.complexEmbedding c = cellHostPadScale pair) :
    (X.L.complexEmbedding c • RecordDatum.wordRd (RLaws) (RN (mulY true) hm)) ≫
        RecordDatum.wordRd (RLaws) (cellChartRec Y N R' X E hK hO true) =
      (RecordDatum.wordRd (RLaws) (cellChartRec Y N R' X E hK hO true) ⊗ₘ
        RecordDatum.wordRd (RLaws) (cellChartRec Y N R' X E hK hO true)) ≫ (MWn).mul := by
  have hg := (EActY).comp_mem hm (cellChart_actual Y true)
  have hg' := (EActY).comp_mem (actual_tensorHom_cell Y (cellChart_actual Y true) (cellChart_actual Y true))
    (cellMidMul_actual Y hcup)
  have hT : (CTY) ((cellChart Y true ⊗ₘ cellChart Y true) ≫ cellMidMul Y) =
      X.L.complexEmbedding c • (CTY) ((mulY true) ≫ cellChart Y true) := (congrArg (CTY) (cellChart_mul Y true)).trans
        ((cellTransport_smul Y _ _).trans
      (congrArg (· • (CTY) ((mulY true) ≫ cellChart Y true)) hc.symm))
  have es : RN ((cellChart Y true ⊗ₘ cellChart Y true) ≫ cellMidMul Y) hg' = c • RN ((mulY true) ≫ cellChart Y true)
    hg :=
    realNatAt_smul_of Y N R' X E hK hO hg hg' c hT (cellWordEquiv Y N R' X E _) (cellWordEquiv Y N R' X E _)
  have hF := obimod_realNat Y N R' X E hK hO (cellChart_actual Y true) (hNC true)
  have hM := obimod_realNat Y N R' X E hK hO hm hNm
  have e0 : RN ((mulY true) ≫ cellChart Y true) hg =
      RecordDatum.ocomp (RLaws) (cellChartRec Y N R' X E hK hO true) (RN (mulY true) hm) :=
    (ocomp_realNat Y N R' X E hK hO hm (cellChart_actual Y true)).symm
  have hO' := RecordDatum.obimod_ocomp hF hM
  have w := wordRd_realNat_chartPair_tt Y N R' X E hK hO hcup hpiv hNC hg'
  have e3 : RecordDatum.wordRd (RLaws) (RN ((cellChart Y true ⊗ₘ cellChart Y true) ≫ cellMidMul Y) hg') =
      X.L.complexEmbedding c • (RecordDatum.wordRd (RLaws) (RN (mulY true) hm) ≫
        RecordDatum.wordRd (RLaws) (cellChartRec Y N R' X E hK hO true)) :=
    (congrArg (RecordDatum.wordRd (RLaws)) (es.trans (congrArg (c • ·) e0))).trans
      ((RecordDatum.wordRd_smul (RLaws) c hO' (obimod_smul c hO')).trans
        (congrArg (X.L.complexEmbedding c • ·) (RecordDatum.wordRd_ocomp (RLaws) hM hF)))
  rw [Linear.smul_comp]
  exact e3.symm.trans w

set_option maxHeartbeats 1500000 in
include hcup hpiv in
/-- The chart law of the turned action at `false`. -/
theorem cellTurned_chartMul_f (hNC : ∀ x, CellNatural Y N R' X E (cellChart Y x))
    (hm : (mulY false).hom ∈ (EActY).actual) (hNm : CellNatural Y N R' X E (mulY false)) (c : X.L.K)
    (hc : X.L.complexEmbedding c = cellHostPadScale pair) :
    (X.L.complexEmbedding c • RecordDatum.wordRd (RLaws) (RN (mulY false) hm)) ≫
        RecordDatum.wordRd (RLaws) (cellChartRec Y N R' X E hK hO false) =
      (RecordDatum.wordRd (RLaws) (cellChartRec Y N R' X E hK hO false) ⊗ₘ
        RecordDatum.wordRd (RLaws) (cellChartRec Y N R' X E hK hO false)) ≫ (MWn).mul := by
  have hg := (EActY).comp_mem hm (cellChart_actual Y false)
  have hg' := (EActY).comp_mem (actual_tensorHom_cell Y (cellChart_actual Y false) (cellChart_actual Y false))
    (cellMidMul_actual Y hcup)
  have hT : (CTY) ((cellChart Y false ⊗ₘ cellChart Y false) ≫ cellMidMul Y) =
      X.L.complexEmbedding c • (CTY) ((mulY false) ≫ cellChart Y false) := (congrArg (CTY) (cellChart_mul Y
        false)).trans
        ((cellTransport_smul Y _ _).trans
      (congrArg (· • (CTY) ((mulY false) ≫ cellChart Y false)) hc.symm))
  have es : RN ((cellChart Y false ⊗ₘ cellChart Y false) ≫ cellMidMul Y) hg' = c • RN ((mulY false) ≫ cellChart Y
    false) hg :=
    realNatAt_smul_of Y N R' X E hK hO hg hg' c hT (cellWordEquiv Y N R' X E _) (cellWordEquiv Y N R' X E _)
  have hF := obimod_realNat Y N R' X E hK hO (cellChart_actual Y false) (hNC false)
  have hM := obimod_realNat Y N R' X E hK hO hm hNm
  have e0 : RN ((mulY false) ≫ cellChart Y false) hg =
      RecordDatum.ocomp (RLaws) (cellChartRec Y N R' X E hK hO false) (RN (mulY false) hm) :=
    (ocomp_realNat Y N R' X E hK hO hm (cellChart_actual Y false)).symm
  have hO' := RecordDatum.obimod_ocomp hF hM
  have w := wordRd_realNat_chartPair_ff Y N R' X E hK hO hcup hpiv hNC hg'
  have e3 : RecordDatum.wordRd (RLaws) (RN ((cellChart Y false ⊗ₘ cellChart Y false) ≫ cellMidMul Y) hg') =
      X.L.complexEmbedding c • (RecordDatum.wordRd (RLaws) (RN (mulY false) hm) ≫
        RecordDatum.wordRd (RLaws) (cellChartRec Y N R' X E hK hO false)) :=
    (congrArg (RecordDatum.wordRd (RLaws)) (es.trans (congrArg (c • ·) e0))).trans
      ((RecordDatum.wordRd_smul (RLaws) c hO' (obimod_smul c hO')).trans
        (congrArg (X.L.complexEmbedding c • ·) (RecordDatum.wordRd_ocomp (RLaws) hM hF)))
  rw [Linear.smul_comp]
  exact e3.symm.trans w

include hcup hpiv in
/-- **The chart law `hF_b` of the turned actions at the base of the cell** (Lemma 15.17): the
reading of the realized unscaled product of the vacuum `b`, at the scale `c` of the pad algebra, followed by the
reading of the realized chart of `b`, is the product of the middle pair on two readings of the chart. -/
theorem cellTurned_chartMul (b : Bool) (hNC : ∀ b, CellNatural Y N R' X E (cellChart Y b))
    (hm : (mulY b).hom ∈ (EActY).actual) (hNm : CellNatural Y N R' X E (mulY b)) (c : X.L.K)
    (hc : X.L.complexEmbedding c = cellHostPadScale pair) :
    (X.L.complexEmbedding c • RecordDatum.wordRd (RLaws) (RN (mulY b) hm)) ≫
        RecordDatum.wordRd (RLaws) (cellChartRec Y N R' X E hK hO b) =
      (RecordDatum.wordRd (RLaws) (cellChartRec Y N R' X E hK hO b) ⊗ₘ
        RecordDatum.wordRd (RLaws) (cellChartRec Y N R' X E hK hO b)) ≫ (MWn).mul := by
  cases b
  · exact cellTurned_chartMul_f Y N R' X E hK hO hcup hpiv hNC hm hNm c hc
  · exact cellTurned_chartMul_t Y N R' X E hK hO hcup hpiv hNC hm hNm c hc

include hcup hpiv in
/-- **A realized map before two charts in the middle pair, read** (Lemma 15.17). -/
theorem wordRd_realNat_chartPair_pre (a b a' b' : Bool) (hNC : ∀ b, CellNatural Y N R' X E (cellChart Y b))
    {g : blockWord Y a' ⊗ blockWord Y b' ⟶ blockWord Y a ⊗ blockWord Y b} (hg : g.hom ∈ (EActY).actual)
    (hNg : CellNatural Y N R' X E g)
    (e : g ≫ (cellChart Y a ⊗ₘ cellChart Y b) ≫ cellMidMul Y = (cellChart Y a' ⊗ₘ cellChart Y b') ≫ cellMidMul Y) :
    RecordDatum.wordRd (RLaws) (RN g hg) ≫ (RecordDatum.wordRd (RLaws) (cellChartRec Y N R' X E hK hO a) ⊗ₘ
        RecordDatum.wordRd (RLaws) (cellChartRec Y N R' X E hK hO b)) ≫ (MWn).mul =
      (RecordDatum.wordRd (RLaws) (cellChartRec Y N R' X E hK hO a') ⊗ₘ
        RecordDatum.wordRd (RLaws) (cellChartRec Y N R' X E hK hO b')) ≫ (MWn).mul := by
  have h1 := (EActY).comp_mem (actual_tensorHom_cell Y (cellChart_actual Y a) (cellChart_actual Y b))
    (cellMidMul_actual Y hcup)
  have h2 := (EActY).comp_mem (actual_tensorHom_cell Y (cellChart_actual Y a') (cellChart_actual Y b'))
    (cellMidMul_actual Y hcup)
  have e1 := realNat_of_eq Y N R' X E hK hO e ((EActY).comp_mem hg h1) h2
  have e0 := (ocomp_realNat Y N R' X E hK hO hg h1).trans e1
  have w1 := wordRd_realNat_chartPair Y N R' X E hK hO hcup hpiv a b hNC h1
  have w2 := wordRd_realNat_chartPair Y N R' X E hK hO hcup hpiv a' b' hNC h2
  have w0 := RecordDatum.wordRd_ocomp (RLaws) (obimod_realNat Y N R' X E hK hO hg hNg)
    (obimod_realNat_chartPair Y N R' X E hK hO hcup hpiv a b hNC h1)
  exact (congrArg (RecordDatum.wordRd (RLaws) (RN g hg) ≫ ·) w1.symm).trans
    (w0.symm.trans ((congrArg (RecordDatum.wordRd (RLaws)) e0).trans w2))

include hcup hpiv in
/-- **The chart law `hμ` of the turned actions at the base of the cell** (Lemmas 15.16 and 15.17). -/
theorem cellTurned_chartTwist (hNC : ∀ b, CellNatural Y N R' X E (cellChart Y b))
    (hκ : (κY).hom ∈ (EActY).actual) (hNκ : CellNatural Y N R' X E (κY)) :
    RecordDatum.wordRd (RLaws) (RN (κY) hκ) ≫ (RecordDatum.wordRd (RLaws) (cellChartRec Y N R' X E hK hO true) ⊗ₘ
        RecordDatum.wordRd (RLaws) (cellChartRec Y N R' X E hK hO false)) ≫ (MWn).mul =
      (RecordDatum.wordRd (RLaws) (cellChartRec Y N R' X E hK hO false) ⊗ₘ
        RecordDatum.wordRd (RLaws) (cellChartRec Y N R' X E hK hO true)) ≫ (MWn).mul :=
  wordRd_realNat_chartPair_pre Y N R' X E hK hO hcup hpiv true false false true hNC hκ hNκ (cellChart_twist_mul Y)

include hcup hpiv in
/-- **The chart law `hcμ` of the turned actions at the base of the cell** (Lemma 15.17, the opposite action and the
right trace). -/
theorem cellTurned_chartTwistBack (hNC : ∀ b, CellNatural Y N R' X E (cellChart Y b))
    (hc : ((StrandY true).pass (blockWord Y false)).hom ∈ (EActY).actual)
    (hNc : CellNatural Y N R' X E ((StrandY true).pass (blockWord Y false))) :
    RecordDatum.wordRd (RLaws) (RN ((StrandY true).pass (blockWord Y false)) hc) ≫
        (RecordDatum.wordRd (RLaws) (cellChartRec Y N R' X E hK hO false) ⊗ₘ
          RecordDatum.wordRd (RLaws) (cellChartRec Y N R' X E hK hO true)) ≫ (MWn).mul =
      (RecordDatum.wordRd (RLaws) (cellChartRec Y N R' X E hK hO true) ⊗ₘ
        RecordDatum.wordRd (RLaws) (cellChartRec Y N R' X E hK hO false)) ≫ (MWn).mul :=
  wordRd_realNat_chartPair_pre Y N R' X E hK hO hcup hpiv false true true false hNC hc hNc
    (cellChart_twistBack_mul Y)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
