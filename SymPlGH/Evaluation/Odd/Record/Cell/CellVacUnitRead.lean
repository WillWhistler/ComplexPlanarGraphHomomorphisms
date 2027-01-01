module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellChartHchart
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostMulScale
public import SymPlGH.Evaluation.Odd.Record.Cell.CellProbeCut
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The realized unit and product of a vacuum of the cell at the record (Lemma 15.16)

Section 15 (the probe realized in `Wᵛ W Wᵛ W`: its unit goes to a multiple of the nested cup
cut by the position, its product is read by the middle caps), Lemma 15.16.

* `Detectors.Alpha.realize_liftUnit₀`: the realized unscaled unit of a vacuum is the uncut power of the realized unit
  followed by the cut of its letters `W`; `Detectors.Alpha.powIncl_powCut`, `liftRealProj_powCut`: the realized vacuum
  projection lies in the cut of its letters when the realization of the probe does;
* `RNatCell.realNat_cellUnitWord`: **the realized unscaled unit of the vacuum `b`** is `c` times the nested cup of the
  record cut by the realized position, `c` of value the scale of the realized unit of its probe;
* `RNatCell.realNat_vacMul₀`: **the realized unscaled product of the vacuum `b`** is the opened block product
  `cellBlockMulRec`, `m` of value `|q|^(-1/2)`;
* `RNatCell.cellVacRec_cut`: the realized vacuum projection is fixed by the realized cut of its letters `W`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}
  {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S]
  (U : ∀ b, D.UnitRealization (S b))

/-- **The realized power of a probe lies in the cut of its letters** when the realization of the probe does. -/
theorem powIncl_powCut (b : Pk) (h : (U b).incl ≫ D.cutPair (U b).pos = (U b).incl) :
    ∀ n, powIncl (fun k => (U k).toReal) b n ≫ powCut U b n = powIncl (fun k => (U k).toReal) b n
  | 0 => Category.comp_id _
  | n + 1 => by
    change (((U b).incl ⊗ₘ powIncl (fun k => (U k).toReal) b n) ≫ (D.appendIso _ _).inv) ≫
      ((D.appendIso _ _).hom ≫ (D.cutPair (U b).pos ⊗ₘ powCut U b n) ≫ (D.appendIso _ _).inv) =
      ((U b).incl ⊗ₘ powIncl (fun k => (U k).toReal) b n) ≫ (D.appendIso _ _).inv
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Category.assoc (_ ⊗ₘ _), tensorHom_comp_tensorHom, h, powIncl_powCut b h n]

variable (ru : ∀ b, (S b).probe.obj ⟶ 𝟙_ C) {side : Bool → Pk} (X : ∀ x, TotalZeroLift (S (side x)))
  (hru : ∀ b, (S b).probe.unit ≫ ru b = 𝟙 _)
  (fix : ∀ x, (S (side x)).unitPow (X x).n ≫ (X x).proj = (S (side x)).unitPow (X x).n)

/-- **The realized vacuum projection lies in the cut of its letters** when the realization of the probe does. -/
theorem liftRealProj_powCut (x : Bool)
    (h : (U (side x)).incl ≫ D.cutPair (U (side x)).pos = (U (side x)).incl) :
    liftRealProj (fun k => (U k).toReal) X x ≫ powCut U (side x) (X x).n =
      liftRealProj (fun k => (U k).toReal) X x := by
  change (d.adjoint ((X x).incl ≫ powIncl (fun k => (U k).toReal) (side x) (X x).n) ≫
    (X x).incl ≫ powIncl (fun k => (U k).toReal) (side x) (X x).n) ≫ powCut U (side x) (X x).n =
    d.adjoint ((X x).incl ≫ powIncl (fun k => (U k).toReal) (side x) (X x).n) ≫
      (X x).incl ≫ powIncl (fun k => (U k).toReal) (side x) (X x).n
  simp only [Category.assoc]
  rw [powIncl_powCut U (side x) h]

include fix in
/-- **The realized unscaled unit of a vacuum** is the uncut power of the realized unit followed by the cut of its
letters `W` (Section 15). -/
theorem realize_liftUnit₀ (V : ∀ x, LiftVacuum X x) (x : Bool) :
    (liftAlphabet (fun k => (U k).toReal) ru X hru fix).realize (U := 𝟙_ _) (V := .of (.inr (.inr x)))
        ((S (side x)).probe.unit ≫ d.adjoint (V x).ι) =
      unitPowCut U (side x) (X x).n ≫ powCut U (side x) (X x).n := by
  change d.adjoint (𝟙 (𝟙_ C)) ≫ ((S (side x)).probe.unit ≫ d.adjoint (V x).ι) ≫
    lincl (fun k => (U k).toReal) X (.inr (.inr x)) = _
  rw [(V x).unit, d.adjoint_id, Category.id_comp]
  exact (lstate_lincl_lift U X fix x).trans (unitPow_powIncl U _ _)

end SymPlGH.Evaluation.Odd.Detectors.Alpha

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

open scoped Notation.Rn Notation.RLaws Notation.Cfc Notation.YB Notation.RngY Notation.ExtCY_2 Notation.WAY
  Notation.LObjY Notation.AlphY Notation.EActY Notation.EDagY Notation.cw Notation.WY Notation.padIncl_2 Notation.posY
  Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.VacY Notation.Mul₀Y_2 Notation.Unit₀Y_2
  Notation.sY Notation.dB Notation.AWY Notation.Rb_3 Notation.lawsb_3 Notation.Wl Notation.UReal

/-- The realized inclusion of the probe of each side lies in the cut of its word by its position. -/
theorem probeIncl_cutPair (b : Bool) : ((UReal) b).incl ≫ (ExtCY).cutPair ((UReal) b).pos = ((UReal) b).incl := by
  cases b
  · exact probeIncl_cutPair_false Y
  · exact probeIncl_cutPair_true Y

set_option maxHeartbeats 1000000 in
/-- **The realized unscaled unit of the vacuum `b`** is the scale of the realized unit of its probe times the uncut
nested cup followed by the cut of its letters `W`. -/
theorem realize_cellUnitWord (b : Bool) :
    (AlphY).realize (cellUnitWord Y b).hom = ((UReal) b).κ • (cellBlockUnit Y ≫ cellBlockCut Y b) := by
  have h := Detectors.Alpha.realize_liftUnit₀ (UReal) (fun k => ((UReal) k).retract) (LiftsY)
    (fun k => ((UReal) k).unit_retract) (FixY) (VacY) b
  have h1 := unitPowCut_one (UReal) b
  have h2 := (congrArg (· ≫ Detectors.Alpha.powCut (UReal) b 1) h1).trans (Linear.smul_comp _ _ _ _ _ _)
  kernel_exact h.trans h2

set_option maxHeartbeats 1000000 in
/-- **The realized vacuum projection is fixed by the cut of its letters `W`** at the level of the words of the wire. -/
theorem cellVacProj_cut (b : Bool) : cellVacProj Y b ≫ cellBlockCut Y b = cellVacProj Y b := by
  have h := Detectors.Alpha.liftRealProj_powCut (UReal) (LiftsY) b (Y.probeIncl_cutPair b)
  kernel_exact h

set_option maxHeartbeats 1000000 in
/-- **The realized unscaled unit of the vacuum `b` at the record** (Section 15): for `c` in the field of the record
with value the scale of the realized unit of its probe, `c` times the nested cup of the record followed by the cut of
its letters `W` by the realized position. -/
theorem realNat_cellUnitWord (b : Bool) (c : X.L.K) (hc : X.L.complexEmbedding c = ((UReal) b).κ) :
    realNat Y N R' X E hK hO (cellUnitWord Y b) (cellUnitWord_actual Y b) =
      c • RecordDatum.ocomp (RLaws)
        (RecordDatum.otensor (RLaws) (cellBlockCutRec N R' X E (posRec Y N R' X E hK hO b))
          (RecordDatum.oid (RLaws) []))
        (RecordDatum.otensor (RLaws) (sideCupRec N R' X E) (RecordDatum.oid (RLaws) [])) := by
  have hr := Y.realize_cellUnitWord b
  have hZ := (EActY).comp_mem (cellBlockUnit_actual Y) (cellBlockCut_actual Y b)
  have hA : ((UReal) b).κ • (cellBlockUnit Y ≫ cellBlockCut Y b) ∈ (EActY).actual :=
    (congrArg (· ∈ (EActY).actual) hr).mp
      (Detectors.Alpha.DetectorFamily.realize_actual (A := AlphY) (cellUnitWord_actual Y b))
  have e1 := realNat_eq_realWire Y N R' X E hK hO (cellUnitWord Y b) (cellUnitWord_actual Y b) _ hA hr
  have e2 := realWire_smul' Y N R' X E hK hO hZ c hc hA
  have e3 := (realWire_comp Y N R' X E hK hO (cellBlockUnit_actual Y) (cellBlockCut_actual Y b) hZ).trans
    (congrArg₂ (RecordDatum.ocomp (RLaws)) (realWire_cellBlockCut Y N R' X E hK hO b)
      (realWire_cellBlockUnit Y N R' X E hK hO))
  exact e1.trans (e2.trans (congrArg (c • ·) e3))

set_option maxHeartbeats 1000000 in
/-- **The realized unscaled product of the vacuum `b` at the record** (Lemma 15.16): for `m` in the field
of the record with value `|q|^(-1/2)`, the opened block product `m⁻¹ e ∘ midCaps ∘ (e ⊗ e)`. -/
theorem realNat_vacMul₀ (b : Bool) (m : X.L.K) (hm : X.L.complexEmbedding m = hadamardClassScale (Fin q)) :
    realNat Y N R' X E hK hO
        ((((VacY) b).ιW ⊗ₘ ((VacY) b).ιW) ≫ (Detectors.Alpha.wordChain (LiftsY) b).mul ≫
          (AWY).adjoint ((VacY) b).ιW) (vacMul_actual Y b) =
      cellBlockMulRec Y N R' X E hK hO m b := by
  have hμ := cellHost_scale_ne Y
  have hmul := Y.cellHost_hmul b
  have hr := realize_cellSideMul₀ Y b _ hμ hmul
  have hB := cellBlockMul_actual Y _ hμ b hmul
  have e1 := realNat_eq_realWire Y N R' X E hK hO
    (Detectors.Alpha.liftSideMul₀ (LiftsY) (VacY) b) (vacMul_actual Y b) _ hB hr
  have e2 := realWire_cellBlockMul Y N R' X E hK hO _ m hm b hB
  kernel_exact e1.trans e2

set_option maxHeartbeats 1000000 in
/-- **The realized vacuum projection is fixed by the realized cut of its letters `W`** at the record. -/
theorem cellVacRec_cut (b : Bool) :
    RecordDatum.ocomp (RLaws)
        (RecordDatum.otensor (RLaws) (cellBlockCutRec N R' X E (posRec Y N R' X E hK hO b))
          (RecordDatum.oid (RLaws) []))
        (cellVacRec Y N R' X E hK hO b) = cellVacRec Y N R' X E hK hO b := by
  have hP := cellVacProj_actual Y b
  have hPC := (EActY).comp_mem hP (cellBlockCut_actual Y b)
  have h1 := realWire_comp Y N R' X E hK hO hP (cellBlockCut_actual Y b) hPC
  have h2 := realWire_congr Y N R' X E hK hO (Y.cellVacProj_cut b) hPC hP
  have h3 := realWire_cellBlockCut Y N R' X E hK hO b
  have h4 := realWire_cellVacProj Y N R' X E hK hO b
  have h5 := (congrArg₂ (RecordDatum.ocomp (RLaws)) h3 h4).symm.trans (h1.symm.trans (h2.trans h4))
  kernel_exact h5

end RNatCell

end SymPlGH.Evaluation.Odd.Record
