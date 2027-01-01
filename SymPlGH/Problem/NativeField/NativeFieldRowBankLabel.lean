module

public import SymPlGH.Problem.NativeField.NativeFieldChannelBankLabel
public import SymPlGH.Problem.FramedTranspose
public import SymPlGH.Problem.NativeRight.NativeRightCarryChart

@[expose] public section

attribute [local simp] Function.swap

/-!
# The conjugate field current of a left field is a current of `Bank_R`

Lemma 14.13 and Section 14, with the mirror holding on `A_R`. A left
field of the datum is a right field of the transposed datum; its conjugated field channel is a native anchored channel
there, on the host of the shore L of the transposed datum. Exchanging the two shores of the actual rectangle
(`untransverseRectangle`, then `swapShores`) gives a native anchored channel of the datum on the host of the shore R,
with the same matrix, the pins exchanged by `Sum.swap`. So the class range of the left field lies in the carried atom
chart of a label of `Bank_R`.

* `FramedProductData.nativeAnchoredChannel_untranspose`: a native anchored channel of the transposed datum is one of
  the datum on the exchanged word and pins.
* `FramedProductData.exists_rowFieldBankLabel`.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.FramedProductData

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.Envelope
open scoped Matrix

variable {q : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀} (D : FramedProductData P₀ R₀)

/-- **Exchange the shores of a native anchored channel** (Lemma 14.13): a native anchored channel of the transposed
datum on the word `word` and the pins `pins` is a native anchored channel of the datum on the negated word and the
pins exchanged by `Sum.swap`, with the same matrix. -/
theorem nativeAnchoredChannel_untranspose {n : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    {word word' : Fin n → Bool} (hw : word' = Bool.not ∘ word)
    {pins pins' : (I × I) ↪ (Fin n → Fin q ⊕ Fin q)} (hp : ∀ p, pins' p = Sum.swap ∘ pins p)
    {embed : D.presentation.field.K →+* ℂ} {A : Matrix (I × I) (I × I) ℂ}
    (a : NativeAnchoredChannel D.transpose.residuePalette word pins embed A) :
    NativeAnchoredChannel D.residuePalette word' pins' embed A := by
  subst hw
  refine ⟨?_, a.kraus, a.identity, a.traceIdentity, a.uniform⟩
  obtain ⟨G, s, live, read⟩ := a.placement
  refine ⟨(D.untransverseRectangle G).swapShores, s, live, ?_⟩
  refine Eq.trans ?_ read
  ext i j
  simp only [Matrix.map_apply, Matrix.submatrix_apply]
  rw [hp i, hp j]
  exact congrArg embed ((MarkedRectangularOperator.table_swapShores (D.untransverseRectangle G) (pins i) (pins j)).trans
    (congrFun (congrFun (D.table_untransverseRectangle G) (pins i)) (pins j)))

/-- Negating the neutral channel word of a side gives the neutral channel word of the opposite
    side. -/
theorem not_neutralChannelWord (side : Bool) : Bool.not ∘ neutralChannelWord side = neutralChannelWord (!side) := by
  funext i
  fin_cases i <;> rfl

local notation "embed" => D.presentation.field.complexEmbedding
local notation "PT" => D.transpose.presentation
local notation "RT" => D.transpose.residuePalette

set_option maxHeartbeats 1600000 in
/-- **The class range of a left field lies in a current of `Bank_R`** (Section 14, the mirror on `A_R`): for a placed
field reader of the transposed datum (a left field of the datum read as a right field there), some label of `Bank_R`
carries every normalized conjugate row of the field in its atom chart. -/
theorem exists_rowFieldBankLabel [Nonempty (Fin q)]
    {T : NativeUniformCodeModel D.residuePalette true (rightCarryColour q q) embed} (DR : NativeBankShoreData T)
    {p : Fin 1 → D.transpose.residuePalette.PortCurrent}
    (F : MarkedRectangularOperator RT rightControl leftOutputs p (fun _ => 0)) (M : MarkedMirrorPlacement RT)
    (conj : (PT).field.K →+* (PT).field.K) (compatible : ∀ z, embed (conj z) = star (embed z))
    (edge : ∀ x y, (PT).block x y ^ (M.period-1) = conj ((PT).block x y))
    (left : ∀ m x, (PT).leftFields.get (M.leftLabel m) x = conj ((PT).leftFields.get m x))
    (right : ∀ m y, (PT).rightFields.get (M.rightLabel m) y = conj ((PT).rightFields.get m y))
    (A B : Matrix (Fin q) (Fin q) (PT).field.K) (f : Fin q → (PT).field.K) (scale : (PT).field.K)
    (read : ∀ y x, F.table (outputEmbedding q q x) (controlEmbedding q q y) = scale * fieldCurrentHost conj A B f y x)
    (scaleLive : scale ≠ 0) (order : 0 < q) {mass : ℕ} (positive : 0 < mass)
    (leftHadamard : (A.map embed).IsHadamard) (rightHadamard : (B.map embed).IsHadamard)
    (norm : (∑ y, embed (f y) * star (embed (f y))) = (mass : ℂ)) :
    ∃ y : DR.Label,
      T.carriedAtomProbeChart y.selected.representative DR.root *
          (T.carriedAtomProbeChart y.selected.representative DR.root)ᴴ *
          fieldRangeInclusion embed (fieldCurrentHost conj A B f) mass =
        fieldRangeInclusion embed (fieldCurrentHost conj A B f) mass := by
  have e (x y) : embed ((PT).block x y ^ (M.period-1)) = star (embed ((PT).block x y)) := by rw [edge,compatible]
  have lv (i x) : embed ((PT).leftFields.get (M.leftLabel i) x) = star (embed ((PT).leftFields.get i x)) := by
    rw [left,compatible]
  have rv (i y) : embed ((PT).rightFields.get (M.rightLabel i) y) = star (embed ((PT).rightFields.get i y)) := by
    rw [right,compatible]
  have nativeT := placedFieldChannel_native F M embed conj compatible edge left right A B f scale read scaleLive
    order positive leftHadamard rightHadamard norm
  have mateT := nativeT.mate M conj compatible e lv rv
  have hw : neutralChannelWord true = Bool.not ∘ neutralChannelWord false := (not_neutralChannelWord false).symm
  have hp : ∀ x, physicalChannelNumbering (rightCarryColour q q) x = Sum.swap ∘ fieldChannelNumbering q q x := by
    intro x
    funext i
    fin_cases i <;> rfl
  exact DR.exists_bankLabel_of_fieldChannel conj compatible A B f positive leftHadamard rightHadamard norm
    (D.nativeAnchoredChannel_untranspose hw hp nativeT) (D.nativeAnchoredChannel_untranspose hw hp mateT)

end SymPlGH.TwoSorted.FramedProductData
