module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellChartHchart
public import SymPlGH.Evaluation.Odd.Structure.PadCapSplit
public import SymPlGH.Evaluation.Odd.Record.Cell.CellActRead
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCapLoop
public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnedBaseChartsRecord
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireCupsRecord
public import SymPlGH.Evaluation.Odd.Record.Cell.CellChartConjLift
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The realized cap of `W Wᵛ` in the one-letter words is the nested cap of the middle pair (Lemma 15.17)

Lemma 15.17 (the cups and caps of the wire; `cap_(bᵛ) = cup_b^*`), Lemma 15.17 (the realization at the
record).

The Frobenius cap of `W Wᵛ` in the one-letter words (`RNatCell.cellPadCap`) is the product of the middle pair, the right
action of the pair on `d` beside `dᵛ` (`RNatCell.cellMidMul`), followed by the cap of the outer letters
(`RNatCell.cellPadCapOut`, the cap of the wire after the unitors): `RNatCell.cellPadCap_eq_split`, the scales of the
evaluation and of the unit of `W.dualEnd s` cancelling as `s` is real. The product realizes as `dᵛ` beside the record
right action `capDual d ⊗ 1` and the outer cap as the cap of `d`, so the realized cap is the nested cap of the middle
pair `[dᵛ, d]` (`RNatCell.cellPadCapRead`, the input `(R1)` of `RNatCell.cellChart_hchart`).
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
  Notation.sY Notation.dB Notation.AWY Notation.Rb_3 Notation.lawsb_3 Notation.Wl Notation.PYn

/-- **The cap of the outer letters `W Wᵛ` in the one-letter words**: the adjoints of the unitors, then the cap of the
wire. -/
abbrev cellPadCapOut : (Wl) ⟶ 𝟙_ (Detectors.Alpha.AWords (LObjY)) :=
  (AWY).adjoint (cellPadUnitors Y) ≫ cellCapW Y

/-- The outer pad cap is actual. -/
theorem cellPadCapOut_actual : (Y.cellPadCapOut).hom ∈ (EActY).actual :=
  (EActY).comp_mem ((EActY).adjoint_mem (cellPadUnitors_actual Y)) (by exact (ExtCY).cap_actual)

set_option maxHeartbeats 1000000 in
/-- **The Frobenius cap of `W Wᵛ` in the one-letter words splits** as the product of the middle pair followed by the
cap of the outer letters. -/
theorem cellPadCap_eq_split : Y.cellPadCap = cellMidMul Y ≫ Y.cellPadCapOut := by
  apply InducedCategory.hom_ext
  apply InducedCategory.hom_ext
  have hs : star (sY) = sY := by
    rw [star_mul', hadamardClassScale_adjoint, chartUnitScale_star]
  have hsr : (starRingEnd ℂ) (sY) = sY := hs
  have hRA := Y.cellRightActD_bim
  have hcap := Y.cellCap_hom
  have h := padCap_split (dB) _ _ Y.M.cellPairScale_ne hsr _ hRA _ hcap
  kernel_exact h

set_option maxHeartbeats 1000000 in
/-- **The realized unitors of `W Wᵛ` into the one-letter words are the opened identity.** -/
theorem heq_realNat_cellPadUnitors :
    HEq (realNat Y N R' X E hK hO (cellPadUnitors Y) (cellPadUnitors_actual Y))
      (RecordDatum.oid (RLaws) [cw false, cw true]) := by
  have h1 := congrArg (fun t => (EDagY).adjoint ((AlphY).rincl (FreeMonoidalCategory.of (Sum.inl false) ⊗
    FreeMonoidalCategory.of (Sum.inl true) : Detectors.Alpha.AWords (LObjY))) ≫ t) (cellPadUnitors_rincl Y)
  have h2 := rproj_wire Y (U := (FreeMonoidalCategory.of (Sum.inl false) ⊗ FreeMonoidalCategory.of (Sum.inl true) :
    Detectors.Alpha.AWords (LObjY))) ⟨rfl, rfl⟩
  have hr : (AlphY).realize (cellPadUnitors Y).hom = 𝟙 _ := by
    kernel_exact h1.trans h2
  have e := realNat_eq_realWire Y N R' X E hK hO (cellPadUnitors Y) (cellPadUnitors_actual Y) (𝟙 _)
    ((EActY).id_mem _) hr
  exact heq_of_eq (e.trans (realWire_id Y N R' X E hK hO [false, true] _))

set_option maxHeartbeats 1000000 in
/-- **The realized cap of the wire `W Wᵛ → 𝟙`** is the adjoint of the opened cup of `W`. -/
theorem realNat_cellCapW :
    realNat Y N R' X E hK hO (cellCapW Y) (by exact (ExtCY).cap_actual) =
      RecordDatum.oadj (RLaws) (RecordDatum.ocup (RLaws) (cw false)) := by
  have hw : (cellCapW Y).hom ∈ (EActY).actual := by exact (ExtCY).cap_actual
  have ha : ((AWY).adjoint (cellCapW Y)).hom ∈ (EActY).actual := (EActY).adjoint_mem hw
  have e1 : realNat Y N R' X E hK hO ((AWY).adjoint (cellCapW Y)) ha = RecordDatum.ocup (RLaws) (cw false) :=
    (realNat_eq_realNatAt Y N R' X E hK hO _ ha).trans ((congrArg (fun ey => realNatAt Y N R' X E hK hO
      ((AWY).adjoint (cellCapW Y)) ha (cellWordEquiv Y N R' X E (𝟙_ (Detectors.Alpha.AWords (LObjY)))) ey)
      (cellWordEquiv_capWord Y N R' X E)).trans (realNatAt_cellCapW_adj Y N R' X E hK hO))
  have e2 := oadj_realNat Y N R' X E hK hO ha ((EActY).adjoint_mem ha)
  have e3 := realNat_of_eq Y N R' X E hK hO ((AWY).adjoint_adjoint (cellCapW Y)) ((EActY).adjoint_mem ha) hw
  exact (e2.trans e3).symm.trans (congrArg (RecordDatum.oadj (RLaws)) e1)

variable (hpiv : (Rn).PivotalBends')

include hpiv in
set_option maxHeartbeats 1000000 in
/-- **The realized cap of the outer letters is the opened cap of `d`.** -/
theorem heq_realNat_cellPadCapOut :
    HEq (realNat Y N R' X E hK hO Y.cellPadCapOut (cellPadCapOut_actual Y)) (RecordDatum.ocap (RLaws) (cw true)) := by
  have hpad := cellPadUnitors_actual Y
  have hpa := (EActY).adjoint_mem hpad
  have hw : (cellCapW Y).hom ∈ (EActY).actual := by exact (ExtCY).cap_actual
  have c1 := ocomp_realNat Y N R' X E hK hO hpa hw
  have p1 := oadj_realNat Y N R' X E hK hO hpad hpa
  have p2 := heq_realNat_cellPadUnitors Y N R' X E hK hO
  have hpo : HEq (realNat Y N R' X E hK hO ((AWY).adjoint (cellPadUnitors Y)) hpa)
      (RecordDatum.oid (RLaws) [cw false, cw true]) :=
    (heq_of_eq p1.symm).trans ((RecordDatum.heq_oadj rfl rfl p2).trans
      (heq_of_eq (RecordDatum.oadj_oid (laws := RLaws) _)))
  have q := (heq_of_eq c1.symm).trans (RecordDatum.heq_ocomp rfl rfl rfl
    (heq_of_eq (realNat_cellCapW Y N R' X E hK hO)) hpo)
  refine q.trans ((heq_of_eq (RecordDatum.ocomp_oid_right (laws := RLaws) _)).trans ?_)
  exact RecordDatum.oadj_ocup_heq_ocap (laws := RLaws) hpiv (cw false) (cw true) rfl

variable (hcup : cupWire Y ∈ (EActY).actual) (snake : (Rn).Snake)

include hcup hpiv in
set_option maxHeartbeats 1000000 in
/-- **The realized cap of `W Wᵛ` in the one-letter words is the nested cap of the middle pair `[dᵛ, d]`**
(Lemma 15.17): the input `(R1)` of `RNatCell.cellChart_hchart`. -/
theorem cellPadCapRead (hC : (Y.cellPadCap).hom ∈ (EActY).actual) : CellPadCapRead Y N R' X E hK hO snake hC := by
  have hM := cellMidMul_actual Y hcup
  have hO' := cellPadCapOut_actual Y
  have e0 := realNat_of_eq Y N R' X E hK hO (Y.cellPadCap_eq_split) hC ((EActY).comp_mem hM hO')
  have c1 := ocomp_realNat Y N R' X E hK hO hM hO'
  have m1 := realNat_cellMidMul Y N R' X E hK hO hcup hpiv
  have o1 := heq_realNat_cellPadCapOut Y N R' X E hK hO hpiv
  have L : HEq (realNat Y N R' X E hK hO (Y.cellPadCap) hC)
      (RecordDatum.ocomp (RLaws) (RecordDatum.ocap (RLaws) (cw true))
        (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) [cw false])
          (RecordDatum.rightActD (RLaws) (cw true) rfl))) :=
    (heq_of_eq (e0.trans c1.symm)).trans (RecordDatum.heq_ocomp rfl rfl rfl o1 (heq_of_eq m1))
  unfold CellPadCapRead
  refine eq_of_heq ((RecordDatum.heq_ocast _ _ _).trans (L.trans ?_))
  refine RecordDatum.heq_ocomp rfl rfl rfl HEq.rfl ?_
  refine HEq.symm ((RecordDatum.heq_ocast _ _ _).trans ?_)
  refine RecordDatum.heq_otensor rfl rfl rfl rfl HEq.rfl ?_
  unfold RecordDatum.rightActD
  refine RecordDatum.heq_otensor rfl rfl rfl rfl ?_ HEq.rfl
  change HEq (RecordDatum.ocast (Rn) rfl rfl (RecordDatum.ocap (RLaws) ((Rn).dual (cw true)))) _
  exact (RecordDatum.heq_ocast _ _ _).trans (RecordDatum.heq_ocast _ _ _).symm

include hcup in
/-- The Frobenius cap of `W Wᵛ` in the one-letter words is actual. -/
theorem cellPadCap_actual : (Y.cellPadCap).hom ∈ (EActY).actual :=
  (congrArg (fun g => g.hom ∈ (EActY).actual) Y.cellPadCap_eq_split).mpr
    ((EActY).comp_mem (cellMidMul_actual Y hcup) (cellPadCapOut_actual Y))

open scoped Notation.Ob_2

include hcup hpiv in
/-- **The adjoint of the mate of the chart of a block at every vacuum is the chart** (Section 15), b
→ b, from the two per-block inputs on the vacuum: `RNatCell.cellChart_hchart` with the input
`(R1)` discharged. -/
theorem cellChart_hchart_of_vac (b : Bool) (hNC : CellNatural Y N R' X E (cellChart Y b))
    (hNe : CellNatural Y N R' X E (𝟙 (blockWord Y b)))
    (hEt : CellVacSelfMate Y N R' X E hK hO snake b) (hcX : CellVacFormCap Y N R' X E hK hO snake b) (v : (Ob).V) :
    mateAdjoint (RecordDatum.wordDagger (lawsb))
        (RecordDatum.OPairing.block (RecordDatum.OPairing.ofLetter (lawsb) (snake_bend N R' X E snake) (cw true))
          (RecordDatum.OPairing.dualLetter (lawsb) (snake_bend N R' X E snake) (cw true) rfl)).P
        (RecordDatum.OPairing.midPair (RecordDatum.OPairing.ofLetter (lawsb) (snake_bend N R' X E snake) (cw true))
          (RecordDatum.OPairing.dualLetter (lawsb) (snake_bend N R' X E snake) (cw true) rfl)).P
        (RecordDatum.wordRd (lawsb) (RecordDatum.otwist (lawsb) ((Ob).shift v) (cellChartRec Y N R' X E hK hO b))) =
      RecordDatum.wordRd (lawsb) (RecordDatum.otwist (lawsb) ((Ob).shift v) (cellChartRec Y N R' X E hK hO b)) :=
  cellChart_hchart Y N R' X E hK hO snake b hNC hNe (cellPadCap_actual Y hcup) hEt hcX
    (cellPadCapRead Y N R' X E hK hO hpiv hcup snake (cellPadCap_actual Y hcup)) v

end RNatCell

end SymPlGH.Evaluation.Odd.Record
