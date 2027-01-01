module

public import SymPlGH.Core.PoweredSourceRangePair
public import SymPlGH.Problem.NativeRight.NativeRightPowerGram

/-!
# The two aligned charts of the original powered bundle

The chosen right classes fix the normalized inclusion on both
sides of the power. The left chart uses the image of the actual
bundle, so its labels require no independent choice of classes.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH.CopyPartition SymPlGH.Envelope
open scoped Matrix Classical

variable {q copies : ℕ} {P : Presentation q q}
  (embed : P.field.K →+* ℂ) (conj : P.field.K →+* P.field.K)
  (chart : FieldReaderClassChart conj (rightPowerConjugateRows (P := P) conj copies) q)
  [Fintype (FieldReaderClass (rightPowerConjugateRows (P := P) conj copies))]

/-- The power has the original right Gram on its occupied
coordinates, with the same numerical payment as its marked return. -/
theorem rightPowerSourceMatrix_gram (compatible : ∀ z, embed (conj z) = star (embed z)) :
    let D := leftPowerSourceMatrix embed copies
    let J := fieldClassInclusion chart embed
    Dᴴ * D = ((q : ℂ) * (chart.width : ℂ)) • (J * Jᴴ) := by
  intro D J
  have involution (z : P.field.K) : conj (conj z) = z := by
    apply embed.injective
    rw [compatible,compatible,star_star]
  calc
    _ = (fieldReaderGramMatrix conj (rightPowerConjugateRows (P := P) conj copies)).map embed := by
      ext y z
      simp only [fieldReaderGramMatrix,Matrix.map_apply,Matrix.of_apply,Matrix.mul_apply,
        Matrix.conjTranspose_apply,D,leftPowerSourceMatrix,leftPowerRows,rightPowerConjugateRows,
        fieldReaderGram,map_sum,map_mul,involution,compatible]
    _ = _ := fieldReaderGram_eq_classInclusion_projector chart embed compatible

/-- The right finite class chart supplies both full Gram identities
and the supports on the same occupied coordinate space. -/
theorem rightPowerSourceMatrix_rangePair
    (compatible : ∀ z, embed (conj z) = star (embed z)) (qPositive : 0 < q) :
    let D := leftPowerSourceMatrix embed copies
    let J := fieldClassInclusion chart embed
    let K := ((Real.sqrt ((q : ℝ) * (chart.width : ℝ)) : ℂ)⁻¹) • (D * J)
    Jᴴ * J = 1 ∧ Kᴴ * K = 1 ∧ D * (J * Jᴴ) = D ∧ (K * Kᴴ) * D = D ∧
      Dᴴ * D = ((q : ℂ) * (chart.width : ℂ)) • (J * Jᴴ) ∧
      D * Dᴴ = ((q : ℂ) * (chart.width : ℂ)) • (K * Kᴴ) := by
  intro D J K
  let s := (Real.sqrt ((q : ℝ) * (chart.width : ℝ)) : ℂ)
  have massPositive : 0 < (q : ℝ) * (chart.width : ℝ) :=
    mul_pos (Nat.cast_pos.mpr qPositive) (Nat.cast_pos.mpr chart.width_pos)
  have square : s*s = (q : ℂ) * (chart.width : ℂ) := by
    change (Real.sqrt _ : ℂ) * (Real.sqrt _ : ℂ) = _
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt massPositive.le,Complex.ofReal_mul,Complex.ofReal_natCast,
      Complex.ofReal_natCast]
  have live : s ≠ 0 := by
    change (Real.sqrt _ : ℂ) ≠ 0
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 massPositive).ne'
  have real : star s = s := Complex.conj_ofReal _
  have jIso : Jᴴ * J = 1 := fieldClassInclusion_isometry chart embed compatible
  have gram : Dᴴ * D = ((q : ℂ) * (chart.width : ℂ)) • (J * Jᴴ) :=
    rightPowerSourceMatrix_gram embed conj chart compatible
  obtain ⟨kIso,right,left,read⟩ := powered_source_range_pair D J s jIso live real (by rw [square]; exact gram)
  refine ⟨jIso,kIso,right,left,gram,?_⟩
  simpa only [square] using read

end SymPlGH.TwoSorted.FieldReaderCycle
