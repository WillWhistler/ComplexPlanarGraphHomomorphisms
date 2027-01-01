module

public import SymPlGH.Problem.Native.NativeLeftPowerGram

/-!
# The actual right range of a power of the source

The original charge on the right endpoint is the negative
power. Sewing the original bundle to its marked adjoint gives
the right Gram on that same cut and its supported chart.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH.Envelope SymPlGH.TwoSorted.MarkedRectangularOperator Matrix
open scoped Matrix Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

local notation "one[" x "]" => (fun _ : Fin 1 => x)
local notation "site" => one[true]
local notation "rightPins" => controlEmbedding l r
local notation "leftPins" => leftColourEmbedding l r

/-- The right Gram rows are conjugates of the original power
columns, in the original colour numbering. -/
def rightPowerConjugateRows (conj : P.field.K →+* P.field.K) (copies : ℕ) (y : Fin r) (x : Fin l) : P.field.K :=
  conj (P.block x y ^ copies)

/-- The original charged bundle followed by its marked adjoint. -/
def rightPowerGram (R : ResiduePalette P) (copies : ℕ) (mirror : MarkedMirrorPlacement R) :
    MarkedRectangularOperator R site site one[-(copies : R.PortCurrent)] one[-(copies : R.PortCurrent)] :=
  (markedSourceTurnBundle R copies).series ((markedSourceTurnBundle R copies).adjoint mirror)

variable (embed : P.field.K →+* ℂ) (conj : P.field.K →+* P.field.K)
  (compatible : ∀ z, embed (conj z) = star (embed z)) (mirror : MarkedMirrorPlacement R)
  (edge : ∀ x y, P.block x y ^ (mirror.period-1) = conj (P.block x y))
  (left : ∀ m x, P.leftFields.get (mirror.leftLabel m) x = conj (P.leftFields.get m x))
  (right : ∀ m y, P.rightFields.get (mirror.rightLabel m) y = conj (P.rightFields.get m y))

include compatible edge left right in
/-- Read the Gram on the complete original right numbering. -/
theorem rightPowerGram_table (copies : ℕ) :
    (rightPowerGram R copies mirror).table.submatrix rightPins rightPins =
      fieldReaderGramMatrix conj (rightPowerConjugateRows (P := P) conj copies) := by
  have involutive (z : P.field.K) : conj (conj z) = z := by
    apply embed.injective
    rw [compatible,compatible,star_star]
  rw [rightPowerGram, table_series_submatrix _ _ _ _ _ leftColourEmbedding_complete,
    table_adjoint _ mirror conj edge left right]
  ext y z
  simp only [Matrix.mul_apply,Matrix.submatrix_apply,Matrix.transpose_apply,Matrix.map_apply,
    fieldReaderGramMatrix,Matrix.of_apply,fieldReaderGram,rightPowerConjugateRows,involutive]
  apply Finset.sum_congr rfl
  intro x _
  change conj ((markedSourceTurnBundle R copies).table one[Sum.inl x] one[Sum.inr y]) *
    (markedSourceTurnBundle R copies).table one[Sum.inl x] one[Sum.inr z] = _
  rw [markedSourceTurnBundle_table, markedSourceTurnBundle_table]

include compatible edge left right in
/-- The complete physical table reads the occupied right
projector with its original integer field payment. -/
theorem rightPowerGram_fullTable (copies : ℕ)
    (chart : FieldReaderClassChart conj (rightPowerConjugateRows (P := P) conj copies) l)
    [Fintype (FieldReaderClass (rightPowerConjugateRows (P := P) conj copies))] :
    let U := physicalPinChart rightPins * fieldClassInclusion chart embed
    (rightPowerGram R copies mirror).table.map embed =
      embed ((l : P.field.K) * (chart.width : P.field.K)) • (U * Uᴴ) := by
  dsimp only
  let J := fieldClassInclusion chart embed
  have gram := rightPowerGram_table embed conj compatible mirror edge left right copies
  have phaseRead := fieldReaderGram_eq_classInclusion_projector chart embed compatible
  have numbered : ((rightPowerGram R copies mirror).table.submatrix rightPins rightPins).map embed =
      embed ((l : P.field.K) * (chart.width : P.field.K)) •
        (J * (1 : Matrix (FieldReaderClass (rightPowerConjugateRows (P := P) conj copies))
          (FieldReaderClass (rightPowerConjugateRows (P := P) conj copies)) ℂ) * Jᴴ) := by
    rw [gram,phaseRead]
    simp only [map_mul,map_natCast,Matrix.mul_one,J]
  simpa only [Matrix.mul_one] using
    (rightPowerGram R copies mirror).table_map_numberedCode rightPins rightPins
      controlEmbedding_complete controlEmbedding_complete embed J J 1 _ numbered

include compatible edge left right in
/-- Finite raw type at the literal right binary supplies the
occupied column classes of the original power. -/
theorem nonempty_rightPowerClassChart_of_frt (copies : ℕ) (lPositive : 0 < l) (rPositive : 0 < r)
    (unit : ∀ x y, ‖embed (P.block x y)‖ = 1)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour site site)).Finite) :
    Nonempty (FieldReaderClassChart conj (rightPowerConjugateRows (P := P) conj copies) l) := by
  let G := rightPowerGram R copies mirror
  let V := rightPowerConjugateRows (P := P) conj copies
  have gram : G.table.submatrix rightPins rightPins = (1 : P.field.K) • fieldReaderGramMatrix conj V := by
    simpa only [one_smul,G,V] using rightPowerGram_table embed conj compatible mirror edge left right copies
  have norm (y : Fin r) : ∑ x : Fin l, ‖embed (V y x)‖^2 = (l : ℝ) := by
    simp only [V,rightPowerConjugateRows,compatible,map_pow,norm_star,norm_pow,
      unit,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_one]
  exact nonempty_fieldReaderClassChart_of_rightGram G mirror rPositive embed conj compatible edge left right
    V 1 one_ne_zero gram l lPositive norm finite

end SymPlGH.TwoSorted.FieldReaderCycle
