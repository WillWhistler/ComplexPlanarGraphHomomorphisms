module

public import SymPlGH.Even.Direct.Table.TableVacua

/-!
# The keys of the field currents

Lemmas 14.13 and 14.21 (Lemma 14.13). The decoder
of a field of state charge `c` is taken with the units `b := 1`, `a := 1 - c`, so its field current carries the
passages of a current on the path `a → 1` (Lemma 14.20). The key of a current of a bank with the first source `u` is
the bank key itself at `u = 1` and the field-current key `(x, u)` otherwise; in both cases the passage of the opposite
strand is the restriction, to the carried atom chart of the current, of the mixed cable of the crossings at `u` and
at `1`.

* `fieldCurrentKey`: the key of a current of the bank of the shore `s` on the path `u → 1`; `fieldCurrentKey_one`.
* `segment_bankKey_left`, `segment_fieldCurrentKey_left`: the chart and the passage of `A_R` of a current of `Bank_L`.
* `segment_bankKey_right`, `segment_fieldCurrentKey_right`: the chart and the passage of `A_L` of a current of `Bank_R`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
  FieldReaderCycle
open scoped Matrix

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  (D : FramedProductData P₀ R₀)
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData T)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)

/-- **The key of a current on the path `u → 1`** (Section 14): the bank key at `u = 1`, the field-current
key otherwise. -/
def fieldCurrentKey : (s : Bool) → TableBank DL DR s → NativeSourceUnit period phasePeriod →
    EntranceTableKey D period phasePeriod DL DR
  | false, x, u => if h : u.val.val = 1 then .inl (.inr (.inl x)) else .inr (.inr (.inl (x, ⟨u, h⟩)))
  | true, y, u => if h : u.val.val = 1 then .inl (.inr (.inr y)) else .inr (.inr (.inr (y, ⟨u, h⟩)))

omit [Nonempty (Fin q)] in
/-- A source unit of value one is the native source one. -/
theorem eq_nativeSourceOne_of_val (u : NativeSourceUnit period phasePeriod) (h : u.val.val = 1) :
    u = nativeSourceOne C.large :=
  Subtype.ext (Fin.ext h)

local notation "cross[" p "]" => checkerboardSourceCrossing (PlacedCheckerboardSource.matrix p)

/-- **A current of `Bank_L` at the source `1`**: its chart is the carried atom chart, its passage of `A_R` the
restriction of the mixed cable of the crossing at `1`. -/
theorem segment_bankKey_left (x : DL.Label) :
    (entranceTableSegment D DL DR C (.inl (.inr (.inl x)))).packet.cut.chart =
        L.physicalCarriedAtomChart x.selected.representative DL.root ∧
      (packetPassage (entranceTableSegment D DL DR C (.inl (.inr (.inl x)))).packet true).operator =
        restrictProbePassage (L.carriedAtomProbeChart x.selected.representative DL.root)
          (mixedProbePassage cross[C.source DL.control (nativeSourceOne C.large)]
            cross[C.source DL.control (nativeSourceOne C.large)]) :=
  ⟨DL.labelPacketCut_chart x,
    (DL.selectedBankPacket DR.control x (C.source DL.control (nativeSourceOne C.large))).oppositeRead⟩

/-- **A field current of `Bank_L`** on the path `u → 1`: its chart is the carried atom chart, its passage of `A_R`
the restriction of the mixed cable of the crossings at `u` and at `1`. -/
theorem segment_fieldCurrentKey_left (x : DL.Label) (u : {u : NativeSourceUnit period phasePeriod // u.val.val ≠ 1}) :
    (entranceTableSegment D DL DR C (.inr (.inr (.inl (x, u))))).packet.cut.chart =
        L.physicalCarriedAtomChart x.selected.representative DL.root ∧
      (packetPassage (entranceTableSegment D DL DR C (.inr (.inr (.inl (x, u))))).packet true).operator =
        restrictProbePassage (L.carriedAtomProbeChart x.selected.representative DL.root)
          (mixedProbePassage cross[C.source DL.control u.val]
            cross[C.source DL.control (nativeSourceOne C.large)]) :=
  ⟨DL.labelPacketCut_chart x,
    (DL.selectedBankPathPacket DR.control x (C.source DL.control u.val)
      (C.source DL.control (nativeSourceOne C.large))).oppositeRead⟩

/-- **A current of `Bank_R` at the source `1`**: its passage of `A_L` is the restriction of the mixed cable of the
mirror crossing at `1`. -/
theorem segment_bankKey_right (y : DR.Label) :
    (entranceTableSegment D DL DR C (.inl (.inr (.inr y)))).packet.cut.chart =
        T.physicalCarriedAtomChart y.selected.representative DR.root ∧
      (packetPassage (entranceTableSegment D DL DR C (.inl (.inr (.inr y)))).packet false).operator =
        restrictProbePassage (T.carriedAtomProbeChart y.selected.representative DR.root)
          (mixedProbePassage cross[(C.source DL.control (nativeSourceOne C.large)).mirrorSource DL.control]
            cross[(C.source DL.control (nativeSourceOne C.large)).mirrorSource DL.control]) :=
  ⟨DR.labelPacketCut_chart y,
    (DR.selectedBankPacket DL.control y
      ((C.source DL.control (nativeSourceOne C.large)).mirrorSource DL.control)).oppositeRead⟩

/-- **A field current of `Bank_R`** on the path `u → 1`: its passage of `A_L` is the restriction of the mixed cable
of the mirror crossings at `u` and at `1`. -/
theorem segment_fieldCurrentKey_right (y : DR.Label) (u : {u : NativeSourceUnit period phasePeriod // u.val.val ≠ 1}) :
    (entranceTableSegment D DL DR C (.inr (.inr (.inr (y, u))))).packet.cut.chart =
        T.physicalCarriedAtomChart y.selected.representative DR.root ∧
      (packetPassage (entranceTableSegment D DL DR C (.inr (.inr (.inr (y, u))))).packet false).operator =
        restrictProbePassage (T.carriedAtomProbeChart y.selected.representative DR.root)
          (mixedProbePassage cross[(C.source DL.control u.val).mirrorSource DL.control]
            cross[(C.source DL.control (nativeSourceOne C.large)).mirrorSource DL.control]) :=
  ⟨DR.labelPacketCut_chart y,
    (DR.selectedBankPathPacket DL.control y ((C.source DL.control u.val).mirrorSource DL.control)
      ((C.source DL.control (nativeSourceOne C.large)).mirrorSource DL.control)).oppositeRead⟩

end SymPlGH.Record.Direct
