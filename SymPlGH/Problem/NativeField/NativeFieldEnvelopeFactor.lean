module

public import SymPlGH.Problem.Placed.PlacedFieldRange

/-!
# The full supported field inclusion

The actual charged field reader annihilates the complement of
its input class range. Its already calibrated target therefore
also describes the complete read of its marked adjoint.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH.Envelope
open scoped Matrix Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {p : Fin 1 → R.PortCurrent}
  {u : Fin 2 → R.PortCurrent} {V : Fin r → Fin l × Fin l → P.field.K} {mass : ℕ}
  [Fintype (FieldReaderClass V)]

/-- The genuine field reader factors through its occupied chart.
The supplied target may be its calibrated embedding into the same
carried atom chart as the two-sided readers. -/
theorem table_placedFieldEnvelope_factor
    (F : MarkedRectangularOperator R rightControl leftOutputs p u)
    (M : MarkedMirrorPlacement R) (conj : P.field.K →+* P.field.K)
    (compatible : ∀ x, P.field.complexEmbedding (conj x) = star (P.field.complexEmbedding x))
    (edge : ∀ x y, P.block x y ^ (M.period-1) = conj (P.block x y))
    (left : ∀ m x, P.leftFields.get (M.leftLabel m) x = conj (P.leftFields.get m x))
    (right : ∀ m y, P.rightFields.get (M.rightLabel m) y = conj (P.rightFields.get m y))
    (chart : FieldReaderClassChart conj V mass) (positive : 0 < mass)
    (scale : P.field.K)
    (read : ∀ y x, F.table (outputEmbedding l r x) (controlEmbedding l r y) = scale * V y x)
    (target : Matrix (Fin l × Fin l) (FieldReaderClass V) ℂ) (s : ℂ)
    (occupied : ((F.conjugate M).table.submatrix (outputEmbedding l r) (controlEmbedding l r)).map
      P.field.complexEmbedding * fieldClassInclusion chart P.field.complexEmbedding = s • target) :
    ((F.conjugate M).table.submatrix (outputEmbedding l r) (controlEmbedding l r)).map P.field.complexEmbedding =
      s • (target*(fieldClassInclusion chart P.field.complexEmbedding)ᴴ) := by
  let D := fieldClassInclusion chart P.field.complexEmbedding
  let H := ((F.conjugate M).table.submatrix (outputEmbedding l r) (controlEmbedding l r)).map P.field.complexEmbedding
  have factor : H = (star (P.field.complexEmbedding scale) *
      ((Real.sqrt (mass : ℝ) : ℂ) * (Real.sqrt (chart.width : ℝ) : ℂ))) •
      (fieldRangeInclusion P.field.complexEmbedding V mass * Dᴴ) := by
    dsimp only [H]
    rw [placedConjugateFieldMatrix_table F M P.field.complexEmbedding conj compatible edge left right V scale read,
      conjugatedFieldMatrix_factor chart P.field.complexEmbedding positive,smul_smul]
  have inputIso : Dᴴ*D=1 := fieldClassInclusion_isometry chart P.field.complexEmbedding compatible
  have retract : H * D * Dᴴ = H := by
    nth_rw 1 [factor]
    rw [Matrix.smul_mul,Matrix.mul_assoc,inputIso,Matrix.mul_one,Matrix.smul_mul,factor]
  have readD : H*D=s • target := occupied
  change H = s • (target*Dᴴ)
  calc
    H = H*D*Dᴴ := retract.symm
    _ = _ := by rw [readD,Matrix.smul_mul]

end SymPlGH.TwoSorted.FieldReaderCycle
