module

public import SymPlGH.Problem.Initial.InitialLeftHostLeaf

/-!
# The original left host leaf in the mirrored weld

Both original left coordinate columns keep their physical rail
names. In the mirror they occupy the same shore as the neutral
host, so the paid split chain can retain their original order.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers

open SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition
open scoped Classical Matrix

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R}
  {control : CheckerboardEncoderControl (P := D.transpose.presentation) D.transpose.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  (C : D.transpose.RightEntranceCarriers control period phasePeriod)

local notation "pal" => D.transpose.residuePalette
local notation "K" => D.presentation.field.K
local notation "KM" => D.transpose.presentation.field.K
local notation "emb" => D.presentation.field.complexEmbedding
local notation "Colour" => Fin q ⊕ Fin q
local notation "site" => (fun _ : Fin 1 => true)
local notation "ports" => Fin.append site site
local notation "currents" => Fin.append (fun _ : Fin 1 => (1 : (pal).PortCurrent)) (fun _ : Fin 1 => -1)

/-- Use the same paid original host leaf in the mirrored
work word. Its two marked rails remain primal then dual. -/
def leftMirrorEntranceHostLeaf : MarkedRectangularOperator (pal) site (ports) 0 (currents) :=
  (D.transverseRectangle (C.originalLeftEntranceHostLeaf).swapShores).castWordsAndCurrents rfl
    (by funext i; fin_cases i <;> rfl) rfl (by funext i; fin_cases i <;> rfl)

/-- The mirrored host leaf is the original left host leaf with the shores swapped. -/
theorem leftMirrorEntranceHostLeaf_table (pins : Fin (1+1) → Colour) (i : Fin q) :
    (C.leftMirrorEntranceHostLeaf).table pins (fun _ => Sum.inr i) =
      (show KM from (C.originalLeftEntranceHostLeaf).table (Sum.swap ∘ pins) (fun _ => Sum.inl i)) := by
  rw [leftMirrorEntranceHostLeaf,table_castWordsAndCurrents,D.table_transverseRectangle]
  have reads := (C.originalLeftEntranceHostLeaf).table_swapShores (Sum.swap ∘ pins) (fun _ => Sum.inl i)
  have equal : (Sum.swap : Colour → Colour) ∘ Sum.swap ∘ pins = pins := by
    funext j
    exact Sum.swap_swap (pins j)
  rw [equal] at reads
  exact reads

/-- The actual two exposed mirror lanes carry the same copied
coordinate, now on the mirrored right shore. -/
def leftMirrorEntranceHostLeafChart : Matrix (Fin (1+1) → Colour) (Fin q) ℂ :=
  (originalLeftEntranceHostLeafChart (q := q)).submatrix (fun pins => Sum.swap ∘ pins) id

/-- For a Hadamard presentation, the embedded left mirror host leaf times the packet chart is the
    embedded leaf unit times the left mirror host leaf chart. -/
theorem leftMirrorEntranceHostLeafChart_read (hadamard : D.presentation.complexMatrix.IsHadamard) :
    (C.leftMirrorEntranceHostLeaf).table.map emb * control.hostPacketCut.chart =
      emb (C.originalLeftEntranceHostLeafUnit : K) • (leftMirrorEntranceHostLeafChart (q := q)) := by
  ext pins i
  let mirror := singleHostNumbering (rightCarryColour q q)
  let original := singleHostNumbering (oppositePacketColour (rightCarryColour q q))
  have inlet : control.hostPacketCut.chart.col i = Pi.single (mirror i) 1 := by
    funext a
    change (if a = mirror i then (1 : ℂ) else 0) = _
    simp [Pi.single_apply]
  have originalInlet : (D.unmirrorControl control).hostPacketCut.chart.col i = Pi.single (original i) 1 := by
    funext a
    change (if a = original i then (1 : ℂ) else 0) = _
    simp [Pi.single_apply]
  have read := congrArg (fun M : Matrix (Fin (1+1) → Colour) (Fin q) ℂ => M (Sum.swap ∘ pins) i)
    (C.originalLeftEntranceHostLeafChart_read hadamard)
  change (((C.originalLeftEntranceHostLeaf).table.map emb) *ᵥ
    (D.unmirrorControl control).hostPacketCut.chart.col i) (Sum.swap ∘ pins) = _ at read
  rw [originalInlet,Matrix.mulVec_single_one] at read
  change (((C.leftMirrorEntranceHostLeaf).table.map emb) *ᵥ control.hostPacketCut.chart.col i) pins = _
  rw [inlet,Matrix.mulVec_single_one,Matrix.col_apply,Matrix.map_apply]
  change emb ((C.leftMirrorEntranceHostLeaf).table pins (fun _ => Sum.inr i)) = _
  rw [C.leftMirrorEntranceHostLeaf_table]
  exact read

end SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers
