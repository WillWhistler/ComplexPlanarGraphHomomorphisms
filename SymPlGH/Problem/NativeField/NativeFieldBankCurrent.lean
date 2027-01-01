module

public import SymPlGH.Problem.Native.NativeFilledReaderCurrent
public import SymPlGH.Problem.NativeField.NativeFieldAmbientRange
public import SymPlGH.Problem.Field.FieldChannelAnchors
public import SymPlGH.Problem.NativeField.NativeFieldChannelBankLabel

/-!
# The conjugate field current is a current of the bank

Lemma 14.13 and Section 14. The conjugated field channel of a
placed field reader is anchored; its Kraus slices are the conjugate field currents `conj(V_y)`, with
`conj(V_y) η = conj(f_y) η`, and its weighted return `Σ_y f_y conj(V_y)` is entrywise `q |T|^2 ≥ 0`, vanishing
exactly where every slice vanishes. So its saturated current is a current of the bank (Section 14), and the class
range of the field (the span of the normalized conjugate rows, `fieldRangeInclusion`) lies in it.

* `exists_fieldBankLabel`: a label of the bank whose carried atom chart contains the class range of the field, the
  case of the left host of `exists_bankLabel_of_fieldChannel` with the channel of the placed reader.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.NativeBankShoreData

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.Envelope
open SymPlGH.ChannelProjection (entries)
open scoped Matrix ComplexOrder

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  [Nonempty (Fin q)] {C : NativeUniformCodeModel R false (leftFieldHostColours q) embed} (D : NativeBankShoreData C)

local notation "host" => neutralChannelWord false
local notation "pins" => physicalChannelNumbering (leftFieldHostColours q)

/-- **The class range of a field lies in a current of the bank** (Lemma 14.13 and Section 14): for a
placed field reader of
the field current `M_f` on the left host, some label of the bank carries, in its atom chart, every normalized
conjugate row of the field: `J J^* V = V` for the chart `J` of the label and `V = fieldRangeInclusion`. -/
theorem exists_fieldBankLabel {p : Fin 1 → R.PortCurrent}
    (F : MarkedRectangularOperator R rightControl leftOutputs p (fun _ => 0)) (M : MarkedMirrorPlacement R)
    (conj : P.field.K →+* P.field.K) (compatible : ∀ z, embed (conj z) = star (embed z))
    (edge : ∀ x y, P.block x y ^ (M.period-1) = conj (P.block x y))
    (left : ∀ m x, P.leftFields.get (M.leftLabel m) x = conj (P.leftFields.get m x))
    (right : ∀ m y, P.rightFields.get (M.rightLabel m) y = conj (P.rightFields.get m y))
    (A B : Matrix (Fin q) (Fin q) P.field.K) (f : Fin q → P.field.K) (scale : P.field.K)
    (read : ∀ y x, F.table (outputEmbedding q q x) (controlEmbedding q q y) = scale * fieldCurrentHost conj A B f y x)
    (scaleLive : scale ≠ 0) (order : 0 < q) {mass : ℕ} (positive : 0 < mass)
    (leftHadamard : (A.map embed).IsHadamard) (rightHadamard : (B.map embed).IsHadamard)
    (norm : (∑ y, embed (f y) * star (embed (f y))) = (mass : ℂ)) :
    ∃ x : D.Label,
      C.carriedAtomProbeChart x.selected.representative D.root *
          (C.carriedAtomProbeChart x.selected.representative D.root)ᴴ *
          fieldRangeInclusion embed (fieldCurrentHost conj A B f) mass =
        fieldRangeInclusion embed (fieldCurrentHost conj A B f) mass := by
  have numbering : fieldChannelNumbering q q = pins := by
    ext x i
    rfl
  have e (x y) : embed (P.block x y ^ (M.period-1)) = star (embed (P.block x y)) := by rw [edge,compatible]
  have lv (i x) : embed (P.leftFields.get (M.leftLabel i) x) = star (embed (P.leftFields.get i x)) := by
    rw [left,compatible]
  have rv (i y) : embed (P.rightFields.get (M.rightLabel i) y) = star (embed (P.rightFields.get i y)) := by
    rw [right,compatible]
  have native₀ : NativeAnchoredChannel R host pins embed
      (normalizedGramChannel (fieldChannelFactor embed (fieldCurrentHost conj A B f)) mass) := by
    rw [← numbering]
    exact placedFieldChannel_native F M embed conj compatible edge left right A B f scale read scaleLive
      order positive leftHadamard rightHadamard norm
  exact D.exists_bankLabel_of_fieldChannel conj compatible A B f positive leftHadamard rightHadamard norm native₀
    (native₀.mate M conj compatible e lv rv)

end SymPlGH.TwoSorted.NativeBankShoreData
