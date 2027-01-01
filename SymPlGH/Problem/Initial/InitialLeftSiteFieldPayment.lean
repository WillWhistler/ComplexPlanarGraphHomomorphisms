module

public import SymPlGH.Problem.Initial.InitialLeftSiteMarkedPacket
public import SymPlGH.Problem.Native.NativeMarkedPointPayment

/-!
# Pay the actual original left mark on the matched decoder field pin

The marked point is the original vertex's executed field word.
Its occupied column uses the exact mirror return selected by the
original number of signed arms.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.TwoSorted SymPlGH.Envelope FieldReaderCycle
open SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition
open scoped Matrix Classical

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R}
  {L : NativeUniformCodeModel (P := D.transpose.presentation) D.transpose.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
    D.presentation.field.complexEmbedding}
  {N : NativeUniformCodeModel (P := D.transpose.presentation) D.transpose.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  (ML : NativeBankShoreData L) (MR : NativeBankShoreData N)
  (C : D.transpose.RightEntranceCarriers MR.control period phasePeriod)
  (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2^a)
  (x : FieldedNonzeroConnectedInput D.residuePalette) (v : Fin x.val.val.val.val.graph.val.leftVertices)

local notation "graph" => x.val.val.val.val.graph
local notation "site" => (.inl v : PublicExteriorSite graph)
local notation "m" => (checkerboardArmWord (checkerboardPrintedSiteRow graph site)).length
local notation "ret" => leftMirrorReturnAt C.large divides twoPower m
local notation "pal" => D.transpose.residuePalette
local notation "emb" => D.presentation.field.complexEmbedding
local notation "f" => D.transpose.presentation.rightFields.get (initialLeftSiteMark D x v)
local notation "conj" => MR.control.conjugate
local notation "rows" => rightRequestedRows (P := D.transpose.presentation) (conj) f (ret).finish.val (ret).start.val
local notation "mass" => Finset.card (Finset.filter (fun j : Fin q => f j ≠ 0) Finset.univ)
local notation "X" => FieldReaderClass rows
local notation "h" => (fun _ : Fin 1 => -((2*(ret).power.val : ℕ) : (pal).PortCurrent))
local notation "E" => NativePacketCut.empty (pal) emb
local notation "markPoint" => initialLeftMirrorSiteFieldState (D := D) (x := x) (v := v)
  C.large divides twoPower C.leftDivides C.rightDivides

/-- The literal left mark is paid at the actual original reader
chart with field multiplier one. -/
def originalLeftMirrorFieldPayment (chart : FieldReaderClassChart (conj) rows mass)
    (Y : NativeMarkedSourcePacket (C.source ML.control) (ret).finish (ret).start (fun _ : Fin 1 => true) (-h) X)
    (fieldChart : Y.cut.chart = physicalPinChart (controlEmbedding q q) * fieldClassInclusion chart emb)
    (fieldGauge : Y.cut.gauge = 1) :
    (E).PaidMap Y.cut (Matrix.of fun i (_ : Unit) =>
      rightFieldOccupiedVector (P := D.transpose.presentation) (conj) f (ret).finish.val (ret).start.val chart i) := by
  let point : MarkedRectangularOperator (pal) Fin.elim0 (fun _ : Fin 1 => true) 0 (-h) :=
    (markPoint).castWordsAndCurrents rfl rfl (Subsingleton.elim _ _) (funext fun _ => (neg_neg _).symm)
  have reads := fieldClassInclusion_mulVec_rightField (P := D.transpose.presentation) (conj) f
    (ret).finish.val (ret).start.val chart MR.control.compatible
    (C.source ML.control (ret).finish).hadamard (C.source ML.control (ret).start).hadamard
  refine Y.cut.paidOriginalMarkedPoint point (fieldClassInclusion chart emb) _ fieldChart fieldGauge (fun i => ?_)
  have literal : point.table (fun _ => Sum.inr i) Fin.elim0 = f i := by
    dsimp only [point]
    rw [table_castWordsAndCurrents]
    exact initialLeftMirrorSiteFieldState_table (D := D) (x := x) (v := v)
      C.large divides twoPower C.leftDivides C.rightDivides i
  exact (congrArg emb literal).trans (congrFun reads i).symm

end SymPlGH.Record
