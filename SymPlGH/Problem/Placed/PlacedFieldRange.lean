module

public import SymPlGH.Problem.Field.FieldReaderRangeIsometry
public import SymPlGH.Problem.Native.NativeInverseSquareProjector
public import SymPlGH.Problem.EvenChargeFieldClasses
public import SymPlGH.Problem.Placed.PlacedFieldDecoderExact
/-!
# The placed field current in the left matrix host

Restrict the conjugated reader to its occupied right columns.
Its mate joins on that charged cut and leaves an actual return
on the two left sites. The return reads the occupied host projector.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH.Envelope
open scoped Matrix Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {p : Fin 1 → R.PortCurrent} {u : Fin 2 → R.PortCurrent}
  (F : MarkedRectangularOperator R rightControl leftOutputs p u)
  (M : MarkedMirrorPlacement R)

/-- A return on the two physical left output ports, with the common
charged right line sewn to its actual mate. -/
def placedFieldHostReturn :
    MarkedRectangularOperator R leftOutputs leftOutputs (-u) (-u) :=
  ((F.conjugate M).adjoint M).series (F.conjugate M)

variable
  (embed : P.field.K →+* ℂ) (conj : P.field.K →+* P.field.K)
  (compatible : ∀ z, embed (conj z) = star (embed z))
  (edge : ∀ x y, P.block x y ^ (M.period-1) = conj (P.block x y))
  (left : ∀ m x, P.leftFields.get (M.leftLabel m) x = conj (P.leftFields.get m x))
  (right : ∀ m y, P.rightFields.get (M.rightLabel m) y = conj (P.rightFields.get m y))
  (V : Fin r → Fin l × Fin l → P.field.K) (scale : P.field.K)
  (read : ∀ y x, F.table (outputEmbedding l r x) (controlEmbedding l r y) = scale * V y x)

include compatible edge left right read in
/-- The embedded table of the placed conjugate field operator, restricted to the output and control
    pins, is the conjugate of the embedded scale times the conjugated field matrix. -/
theorem placedConjugateFieldMatrix_table :
    ((F.conjugate M).table.submatrix (outputEmbedding l r) (controlEmbedding l r)).map embed =
      star (embed scale) • conjugatedFieldMatrix embed V := by
  rw [MarkedRectangularOperator.table_conjugate F M conj edge left right]
  ext x y
  simp only [Matrix.map_apply,Matrix.submatrix_apply, Matrix.smul_apply,smul_eq_mul,
    conjugatedFieldMatrix,Matrix.of_apply,read,map_mul,compatible]

include compatible edge left right read in
/-- Join the actual conjugated reader to its mate on the common
charged right line. The surviving left cut reads its row Gram. -/
theorem placedFieldHostReturn_gram :
    ((placedFieldHostReturn F M).table.submatrix (outputEmbedding l r) (outputEmbedding l r)).map embed =
      embed (conj scale * scale) •
        (conjugatedFieldMatrix embed V * (conjugatedFieldMatrix embed V)ᴴ) := by
  let T := F.conjugate M
  have edgeRead (x y) : embed (P.block x y ^ (M.period-1)) = star (embed (P.block x y)) := by
    rw [edge,compatible]
  have leftRead (m x) : embed (P.leftFields.get (M.leftLabel m) x) = star (embed (P.leftFields.get m x)) := by
    rw [left,compatible]
  have rightRead (m y) : embed (P.rightFields.get (M.rightLabel m) y) = star (embed (P.rightFields.get m y)) := by
    rw [right,compatible]
  have mate : ((T.adjoint M).table.submatrix (controlEmbedding l r) (outputEmbedding l r)).map embed =
      (((T.table.submatrix (outputEmbedding l r) (controlEmbedding l r))).map embed)ᴴ := by
    ext y x
    change (T.adjoint M).table.map embed (controlEmbedding l r y) (outputEmbedding l r x) = _
    rw [T.table_map_adjoint M embed edgeRead leftRead rightRead]
    rfl
  unfold placedFieldHostReturn
  rw [MarkedRectangularOperator.table_series_submatrix _ _ _ _ _ controlEmbedding_complete,Matrix.map_mul]
  change (T.table.submatrix (outputEmbedding l r) (controlEmbedding l r)).map embed *
    ((T.adjoint M).table.submatrix (controlEmbedding l r) (outputEmbedding l r)).map embed = _
  rw [mate,placedConjugateFieldMatrix_table F M embed conj compatible edge left right V scale read,
    Matrix.conjTranspose_smul,star_star,Matrix.smul_mul,Matrix.mul_smul,smul_smul,map_mul,compatible]

variable {mass : ℕ} (chart : FieldReaderClassChart conj V mass)
  [Fintype (FieldReaderClass V)] (positive : 0 < mass)

include compatible edge left right read positive in
/-- The native conjugated reader on the occupied field class
coordinates is an isometric inclusion into the left host up to its
displayed scalar. -/
theorem placedFieldRange_occupiedRead :
    ((F.conjugate M).table.submatrix (outputEmbedding l r) (controlEmbedding l r)).map embed *
        fieldClassInclusion chart embed =
      (star (embed scale) * ((Real.sqrt (mass : ℝ) : ℂ) * (Real.sqrt (chart.width : ℝ) : ℂ))) •
        fieldRangeInclusion embed V mass := by
  rw [placedConjugateFieldMatrix_table F M embed conj compatible edge left right V scale read,
    conjugatedFieldMatrix_factor chart embed positive,smul_smul,Matrix.smul_mul,Matrix.mul_assoc,
    fieldClassInclusion_isometry chart embed compatible,Matrix.mul_one]

include compatible edge left right read positive in
/-- Before normalization, the actual return on the native matrix
host is a known field scalar times the occupied range projection. -/
theorem placedFieldHostReturn_table :
    ((placedFieldHostReturn F M).table.submatrix (outputEmbedding l r) (outputEmbedding l r)).map embed =
      embed (conj scale * scale * ((mass : P.field.K) * (chart.width : P.field.K))) •
        (fieldRangeInclusion embed V mass * (fieldRangeInclusion embed V mass)ᴴ) := by
  rw [placedFieldHostReturn_gram F M embed conj compatible edge left right V scale read,
    conjugatedFieldMatrix_rangeGram chart embed positive compatible,smul_smul]
  simp only [map_mul,map_natCast]

end SymPlGH.TwoSorted.FieldReaderCycle
