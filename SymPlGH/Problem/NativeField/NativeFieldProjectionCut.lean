module

public import SymPlGH.Problem.Native.NativeMarkedSourcePacket
public import SymPlGH.Problem.Placed.PlacedFieldReaderGram
public import SymPlGH.Problem.Field.FieldClassInclusion

/-!
# The occupied cut of the original mixed field reader

The actual Gram of the conjugated reader projects onto the
original field classes. The square of the colour count, the
support size and the class width pay for the projection.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH.Envelope SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical Matrix

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {p : Fin 1 → R.PortCurrent} {u : Fin 2 → R.PortCurrent}
  (F : MarkedRectangularOperator R rightControl leftOutputs p u)
  (mirror : MarkedMirrorPlacement R) (conj : P.field.K →+* P.field.K)
  {rows : Fin q → Fin q × Fin q → P.field.K} {mass : ℕ}
  (chart : FieldReaderClassChart conj rows mass) [Fintype (FieldReaderClass rows)]

local notation "embed" => P.field.complexEmbedding
local notation "H" => physicalPinChart (controlEmbedding q q)
local notation "J" => fieldClassInclusion chart embed
local notation "pay" => ((q : P.field.K)^2 * ((mass : P.field.K) * (chart.width : P.field.K)))

/-- The exact numbered table of the original field Gram. -/
theorem placedFieldGram_numberedProjection
    (compatible : ∀ z, embed (conj z) = star (embed z))
    (edge : ∀ x y, P.block x y ^ (mirror.period-1) = conj (P.block x y))
    (left : ∀ m x, P.leftFields.get (mirror.leftLabel m) x = conj (P.leftFields.get m x))
    (right : ∀ m y, P.rightFields.get (mirror.rightLabel m) y = conj (P.rightFields.get m y))
    (read : ∀ y x, F.table (outputEmbedding q q x) (controlEmbedding q q y) = (q : P.field.K) * rows y x) :
    ((placedReaderGram F mirror).table.submatrix (controlEmbedding q q) (controlEmbedding q q)).map embed =
      embed pay • (J * Jᴴ) := by
  rw [placedReaderGram_table F mirror embed conj compatible edge left right rows (q : P.field.K) read,
    Matrix.map_smul' _ _ _ (map_mul _), fieldReaderGram_eq_classInclusion_projector chart embed compatible,smul_smul]
  simp only [map_mul,map_natCast,pow_two]

/-- The literal Gram cuts out the original field classes at the
opposite current of its reader. -/
def placedFieldProjectionCut (order : 0 < q) (massPositive : 0 < mass)
    (compatible : ∀ z, embed (conj z) = star (embed z))
    (edge : ∀ x y, P.block x y ^ (mirror.period-1) = conj (P.block x y))
    (left : ∀ m x, P.leftFields.get (mirror.leftLabel m) x = conj (P.leftFields.get m x))
    (right : ∀ m y, P.rightFields.get (mirror.rightLabel m) y = conj (P.rightFields.get m y))
    (read : ∀ y x, F.table (outputEmbedding q q x) (controlEmbedding q q y) = (q : P.field.K) * rows y x) :
    NativePacketCut R embed rightControl (-p) (FieldReaderClass rows) where
  chart := H * J
  isometry := by
    rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Hᴴ H,physicalPinChart_isometry,
      Matrix.one_mul,fieldClassInclusion_isometry chart embed compatible]
  gauge := 1
  projector := placedReaderGram F mirror
  projectorScale := Units.mk0 pay (by
    apply (map_ne_zero embed).mp
    simp only [map_mul,map_pow,map_natCast]
    exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr order.ne'))
      (mul_ne_zero (Nat.cast_ne_zero.mpr massPositive.ne') (Nat.cast_ne_zero.mpr chart.width_pos.ne')))
  projectorRead := by
    have readG := placedFieldGram_numberedProjection F mirror conj chart compatible edge left right read
    have whole := (placedReaderGram F mirror).table_map_numberedCode (controlEmbedding q q) (controlEmbedding q q)
      controlEmbedding_complete controlEmbedding_complete embed J J 1 pay
      (by simpa only [Matrix.mul_one] using readG)
    change _ = embed pay • ((H * J) * (H * J)ᴴ)
    simpa only [Matrix.mul_one] using whole

end SymPlGH.TwoSorted.FieldReaderCycle
