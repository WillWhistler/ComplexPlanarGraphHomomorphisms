module

public import SymPlGH.Problem.NativeRight.NativeRightEntranceCarriers
public import SymPlGH.Problem.Native.NativeSelectedFieldPacket
public import SymPlGH.Problem.NativeField.NativeFieldDecoderAlignedCurrents
public import SymPlGH.Problem.NativeField.NativeFieldDecoderFactor
public import SymPlGH.Core.FieldDecoderOwnColumns

/-!
# Join a named field to the selected original carry

The field follows the reverse of the carry's source path.
Both projections and the two physical passages are those of the
original marked packets. The output uses the original host chart.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers

open SymPlGH.CopyPartition SymPlGH.Envelope SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Kronecker Classical

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R} [Nonempty (Fin q)]
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData T)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)
  (path : RightCarryLabel period phasePeriod)

local notation "Pres" => D.presentation
local notation "pal" => D.residuePalette
local notation "read" => D.presentation.field.complexEmbedding
local notation "rightSite" => (fun _ : Fin 1 => true)
local notation "source" => C.source DL.control
set_option quotPrecheck false in
local notation "W" => (C.packetAt DL.control path).val
local notation "conj" => DR.control.conjugate
set_option quotPrecheck false in
local notation "rows[" mark "]" => rightRequestedRows conj ((Pres).rightFields.get mark) path.finish.val path.start.val
local notation "charge" => 2 * path.power.val
set_option quotPrecheck false in
local notation "J" => (D.rightCarryChartForControl (half := path.power.val) DR.control C.positive C.hadamard C.fine
  (C.coarse path.power)).carryChart

end SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers
