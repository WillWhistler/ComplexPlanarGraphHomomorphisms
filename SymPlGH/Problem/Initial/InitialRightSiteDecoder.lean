module

public import SymPlGH.Problem.Initial.InitialRightSiteInlet
public import SymPlGH.Problem.NativeRight.NativeRightJoinedDecoderAt
public import SymPlGH.Problem.NativeRight.NativeRightFieldInclusion
public import SymPlGH.Problem.NativeField.NativeFieldFringePlacement
public import SymPlGH.Problem.NativeSource.NativeSourceOneProjectedCup

/-!
# The paid right decoder at an original numbered site

The source-one field packet, the single literal mark point, and the
paid decoder share the same signed input. The output is on the
original host chart with both passage laws.
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Record

open SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Envelope SymPlGH.CopyPartition
open SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical Matrix Kronecker BigOperators

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData T)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)
  (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2^a)
  (x : FieldedNonzeroConnectedInput D.residuePalette)
  (v : Fin x.val.val.val.val.graph.val.rightVertices)

local notation "P'" => D.presentation
local notation "pal" => D.residuePalette
local notation "embed" => D.presentation.field.complexEmbedding
local notation "Colour" => Fin q ⊕ Fin q
local notation "one" => nativeSourceOne (phasePeriod := phasePeriod) C.large
local notation "site" => (fun _ : Fin 1 => true)
local notation "mark" => initialRightSiteMark D x v
local notation "f" => D.presentation.rightFields.get mark
local notation "conj" => DR.control.conjugate
set_option quotPrecheck false in
local notation "ret" => (RightCarryLabel.endsAt divides twoPower (one) (initialRightSiteArmCount D x v)).mate
set_option quotPrecheck false in
local notation "h" => (fun _ : Fin 1 => -((2 * (ret).power.val : ℕ) : D.residuePalette.PortCurrent))
set_option quotPrecheck false in
local notation "W" => (C.packetAt DL.control ret).val
set_option quotPrecheck false in
local notation "rows" => rightRequestedRows conj f (ret).finish.val (ret).start.val
set_option quotPrecheck false in
local notation "mass" => Finset.card (Finset.filter (fun j : Fin q => f j ≠ 0) Finset.univ)
local notation "FClass" => FieldReaderClass rows
local notation "source" => C.source DL.control
local notation "E" => NativePacketCut.empty pal embed
local notation "H" => physicalPinChart (controlEmbedding q q)

/-- A placed decoder and the selected original field projection
at a positive-degree right site or a neutral one-site inlet. -/
structure OriginalRightSiteDecoder where
  grade : fieldDegree (ret).finish.val (ret).start.val % period ≡ (pal).right_grade mark [MOD (pal).rightOrder]
  chart : FieldReaderClassChart conj rows mass
  fieldPacket : NativeMarkedSourcePacket source (ret).finish (ret).start site (-h) FClass
  fieldProjector : fieldPacket.cut.projector.gadget = (placedReaderGram
      (placedReader pal (ret).finish.val (ret).start.val (Nat.zero_lt_of_lt C.large)
        C.leftDivides C.rightDivides mark grade) DR.control.mirror).gadget
  fieldChart : fieldPacket.cut.chart = H * fieldClassInclusion chart embed
  fieldGauge : fieldPacket.cut.gauge = 1
  fringe : NativeFringePlacement ((W).successive DL.control DR.control fieldPacket) DR.control
  decoder : fringe.decoder =
    fieldPacketDecoder (D.rightCarryChartForControl (half := (ret).power.val) DR.control C.positive C.hadamard C.fine
      (C.coarse (ret).power)).carryChart (fieldClassInclusion chart embed)
      (((W).cut.tensor fieldPacket.cut).gauge / DR.control.hostPacketCut.gauge : ℂˣ)
  decoderPlaced : fringe.paid.placed = placedFieldDecoder (W).cut.projector fieldPacket.cut.projector
  decoderScale : fringe.paid.scale = (W).cut.projectorScale * fieldPacket.cut.projectorScale
  own : ∀ i, passageBlock ((W).successive DL.control DR.control fieldPacket).right.operator i i *ᵥ
    fringe.decoderᴴ.col i = fringe.decoderᴴ.col i

namespace OriginalRightSiteDecoder

variable {DL DR C divides twoPower x v}
  (decoder : OriginalRightSiteDecoder DL DR C divides twoPower x v)

/-- Put the literal old mark point on the decoder's field input. -/
def placedFieldMark :
    MarkedRectangularOperator pal Fin.elim0 site 0 (-h) :=
  (initialRightSiteFieldState D x v divides twoPower (one) C.leftDivides C.rightDivides).castWordsAndCurrents
    rfl rfl (Subsingleton.elim _ _) (funext fun _ => (neg_neg _).symm)

/-- The placed field mark reads the field function at each right colour. -/
theorem placedFieldMark_read (j : Fin q) :
    (placedFieldMark (DR := DR) (C := C) (divides := divides) (twoPower := twoPower)
      (x := x) (v := v)).table (fun _ => Sum.inr j) Fin.elim0 = f j := by
  rw [placedFieldMark,table_castWordsAndCurrents,initialRightSiteFieldState_table]

/-- The original field keeps its coefficients in the actual
class chart selected for this vertex. -/
def occupiedFieldMark : Matrix FClass Unit ℂ :=
  Matrix.of fun i _ => rightFieldOccupiedVector conj f (ret).finish.val (ret).start.val decoder.chart i

/-- The literal original mark point is already in the occupied
field range. Its payment is one on the selected field chart. -/
def paidFieldMark : (E).PaidMap decoder.fieldPacket.cut decoder.occupiedFieldMark := by
  let point := placedFieldMark (DR := DR) (C := C) (divides := divides) (twoPower := twoPower)
    (x := x) (v := v)
  let input : Unit ↪ (Fin 0 → Colour) := ⟨fun _ => Fin.elim0,fun _ _ _ => Subsingleton.elim _ _⟩
  let A : Matrix Unit Unit ℂ := 1
  let B := fieldClassInclusion decoder.chart embed
  have support : B *ᵥ rightFieldOccupiedVector conj f (ret).finish.val (ret).start.val decoder.chart = embed ∘ f :=
    fieldClassInclusion_mulVec_rightField conj f (ret).finish.val (ret).start.val decoder.chart DR.control.compatible
      (C.source DL.control (ret).finish).hadamard (C.source DL.control (ret).start).hadamard
  have empty_complete : ∀ pins : Fin 0 → Colour, (∀ j, shoreSide (pins j) = Fin.elim0 j) → pins ∈ Set.range input :=
    fun _ _ => ⟨(),Subsingleton.elim _ _⟩
  have inputChart : physicalPinChart input = ((E).chart : Matrix (Fin 0 → Colour) Unit ℂ) := by
    ext a ⟨⟩
    simp only [physicalPinChart,Matrix.of_apply,Subsingleton.elim a (input ()),ite_true]
    rfl
  have read : (point.table.submatrix (controlEmbedding q q) input).map embed =
      embed 1 • (B * decoder.occupiedFieldMark * Aᴴ) := by
    ext j ⟨⟩
    simp only [map_one,one_smul,A,Matrix.conjTranspose_one,Matrix.mul_one,Matrix.map_apply,Matrix.submatrix_apply]
    change embed (point.table (fun _ => Sum.inr j) Fin.elim0) = (B * decoder.occupiedFieldMark) j ()
    rw [placedFieldMark_read]
    exact (congrFun support j).symm
  refine ⟨point,1,?_⟩
  have factor : (E).multiplier decoder.fieldPacket.cut 1 = 1 := by
    change embed 1 * ((decoder.fieldPacket.cut.gauge / 1 : ℂˣ) : ℂ) = _
    simp [decoder.fieldGauge]
  rw [factor,one_smul,decoder.fieldChart]
  have result := point.table_map_numberedCode input (controlEmbedding q q) empty_complete
    (singleHostNumbering_complete (rightCarryColour q q) (rightCarryColour_complete q q))
    embed A B decoder.occupiedFieldMark 1 read
  simpa only [A,map_one,one_smul,Matrix.mul_one,inputChart] using result

end OriginalRightSiteDecoder

end SymPlGH.Record
