module

public import SymPlGH.Problem.FirstWhiteOriginalHostChart
public import SymPlGH.Problem.NativePacket.NativePacketHostPayments
public import SymPlGH.Problem.Numbered.NumberedCarrierPassage
public import SymPlGH.Problem.Source.SourceOneHostRegular

/-!
# Transport between the original host cut and its charged matrix coordinates
-/

@[expose] public section

noncomputable section
set_option quotPrecheck false

namespace SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers

open SymPlGH.CopyPartition SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Classical

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R}
  {rightControl : CheckerboardEncoderControl (P := D.presentation) D.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  (C : D.RightEntranceCarriers rightControl period phasePeriod)
  (leftControl : CheckerboardEncoderControl (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
    D.presentation.field.complexEmbedding)

local notation "Field" => D.presentation.field.K
local notation "embed" => D.presentation.field.complexEmbedding
local notation "one[" s "]" => (fun _ : Fin 1 => s)
local notation "Mixed" => Fin.append one[false] one[true]
local notation "Host" => Fin.append one[false] one[false]
local notation "HostGrade" => Fin.append one[(1 : D.residuePalette.PortCurrent)] one[-1]
local notation "T" => checkerboardHostLR (C.source leftControl (nativeSourceOne C.large)).matrix
local notation "H" => (Fin q × Fin q)
local notation "mixed" => (leftControl.hostPacketCut.tensor rightControl.hostPacketCut)
local notation "mixedPins" => returnAppendPins (decoderOutputEmbedding (q := q) false) (decoderOutputEmbedding true)
local notation "hostPins" => returnAppendPins (decoderOutputEmbedding (q := q) false) (decoderOutputEmbedding false)

/-- Both directions use the same literal host chart, with the two original
left socket colours in matrix-unit order. -/
structure OriginalHostPacketChart where
  cut : NativePacketCut D.residuePalette embed Host HostGrade H
  chart : cut.chart = physicalPinChart hostPins
  gauge : cut.gauge = 1
  forward : (mixed).PaidMap cut T
  reverse : cut.PaidMap mixed ((q : ℂ) • Tᴴ)
  reversePlaced : reverse.placed = forward.placed.adjoint leftControl.mirror
  occupiedPlaced : cut.projector = reverse.placed.series forward.placed
  occupiedScale : cut.projectorScale = forward.scale * reverse.scale

private theorem mixed_chart : (mixed).chart = physicalPinChart mixedPins := by
  have hL :
      leftControl.hostPacketCut.chart = physicalPinChart (decoderOutputEmbedding false) := rfl
  have hR :
      rightControl.hostPacketCut.chart = physicalPinChart (decoderOutputEmbedding true) := rfl
  change orderedProductChart leftControl.hostPacketCut.chart rightControl.hostPacketCut.chart = _
  rw [hL,hR,physicalPinChart_returnAppendPins]

set_option quotPrecheck false in
set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 2200 in
/-- Realize the whole occupied chart from the original source-one
resources and use its literal adjoint for the inverse. -/
theorem exists_originalHostPacketChart : Nonempty (C.OriginalHostPacketChart leftControl) := by
  obtain ⟨original,factor,reverse,forwardRead,reverseRead⟩ := C.exists_sourceOneOriginalHostChart leftControl
  have neutral : (0 : Fin 2 → D.residuePalette.PortCurrent) =
      Fin.append (0 : Fin 1 → D.residuePalette.PortCurrent) (0 : Fin 1 → D.residuePalette.PortCurrent) := by
    funext i
    fin_cases i <;> rfl
  let placed : MarkedRectangularOperator D.residuePalette Mixed Host
      (Fin.append (0 : Fin 1 → D.residuePalette.PortCurrent) (0 : Fin 1 → D.residuePalette.PortCurrent)) HostGrade :=
    original.castWordsAndCurrents rfl rfl neutral rfl
  let adj := placed.adjoint leftControl.mirror
  have placedTable : placed.table = original.table := table_castWordsAndCurrents _ _ _ _ _
  have adjTable : adj.table.map embed = (original.adjoint leftControl.mirror).table.map embed := by
    rw [show adj = placed.adjoint leftControl.mirror from rfl,
      table_map_adjoint _ _ _ leftControl.edge leftControl.left leftControl.right,
      table_map_adjoint _ _ _ leftControl.edge leftControl.left leftControl.right,placedTable]
  let J := physicalPinChart mixedPins
  let K := physicalPinChart hostPins
  have numberedForward : (placed.table.submatrix hostPins mixedPins).map embed =
      embed (factor : Field) • T := by
    rw [placedTable]
    ext ⟨a,b⟩ ⟨x,y⟩
    exact forwardRead a b x y
  have numberedReverse : (adj.table.submatrix mixedPins hostPins).map embed =
      embed (reverse : Field) • ((q : ℂ) • Tᴴ) := by
    ext ⟨x,y⟩ ⟨a,b⟩
    have exactEntry := congrFun (congrFun adjTable (mixedPins (x,y))) (hostPins (a,b))
    exact exactEntry.trans (reverseRead a b x y)
  have completeMixed := returnAppendPins_complete (decoderOutputEmbedding (q := q) false)
    (decoderOutputEmbedding true) (decoderOutputEmbedding_complete false) (decoderOutputEmbedding_complete true)
  have completeHost := returnAppendPins_complete (decoderOutputEmbedding (q := q) false)
    (decoderOutputEmbedding false) (decoderOutputEmbedding_complete false) (decoderOutputEmbedding_complete false)
  have forwardFull : placed.table.map embed = embed (factor : Field) • (K * T * Jᴴ) :=
    placed.table_map_numberedSupport mixedPins hostPins completeMixed completeHost embed T factor numberedForward
  have reverseFull : adj.table.map embed = embed (reverse : Field) • (J * ((q : ℂ) • Tᴴ) * Kᴴ) :=
    adj.table_map_numberedSupport hostPins mixedPins completeHost completeMixed embed _ reverse numberedReverse
  have inner : Jᴴ * J = 1 := physicalPinChart_isometry _
  let : Nonempty (Fin q) := ⟨⟨0,C.positive⟩⟩
  have inverse : T * ((q : ℂ) • Tᴴ) = 1 := by
    simpa only [Fintype.card_fin] using sourceOneHostChart_rightInverse
      (C.source leftControl (nativeSourceOne C.large)).hadamard
  have occupied : (adj.series placed).table.map embed =
      embed ((factor * reverse : Fieldˣ) : Field) • (K * Kᴴ) := by
    rw [table_map_series,forwardFull,reverseFull,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
      Units.val_mul,map_mul]
    congr 1
    calc
      _ = K * (T * (Jᴴ * J) * ((q : ℂ) • Tᴴ)) * Kᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [inner,Matrix.mul_one,inverse,Matrix.mul_one]
  let cut : NativePacketCut D.residuePalette embed Host HostGrade H :=
    ⟨K,physicalPinChart_isometry _,1,adj.series placed,factor * reverse,occupied⟩
  have readsMixed : (mixed).chart = J := mixed_chart leftControl
  have forwardPay : (mixed).multiplier cut factor = embed (factor : Field) := by
    change embed (factor : Field) * ((((1 : ℂˣ) / (1 * 1)) : ℂˣ) : ℂ) = _
    rw [one_mul,div_one,Units.val_one,mul_one]
  have reversePay : cut.multiplier mixed reverse = embed (reverse : Field) := by
    change embed (reverse : Field) * ((((1 * 1 : ℂˣ) / 1) : ℂˣ) : ℂ) = _
    rw [one_mul,div_one,Units.val_one,mul_one]
  let forward : (mixed).PaidMap cut T := ⟨placed,factor,by rw [forwardPay,readsMixed]; exact forwardFull⟩
  let backward : cut.PaidMap mixed ((q : ℂ) • Tᴴ) :=
    ⟨adj,reverse,by rw [reversePay,readsMixed]; exact reverseFull⟩
  exact ⟨⟨cut,rfl,rfl,forward,backward,rfl,rfl,rfl⟩⟩

end SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers
