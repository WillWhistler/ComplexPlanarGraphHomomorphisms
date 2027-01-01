module

public import SymPlGH.Core.PoweredSourceRatioBlocks
public import SymPlGH.Core.GradedRightCarryChart
public import SymPlGH.Core.MixedProbeProjectedPoint

/-!
# The matched diagonal of a mixed power passage

The original diagonal verification vector is the conjugate
power row. On the marked fine chart its coordinates are the
representative values multiplied by the original class factor.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Matrix Classical

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

omit [Fintype I] [DecidableEq I] in
/-- Multiply a source row by the chosen class inclusion without
changing its original phase. -/
theorem phasedClassChart_mulVec_of_fibrePhase
    (label : I → J) (width : ℕ) (positive : 0 < width)
    (phase : I → ℂ) (v : I → ℂ) (w : J → ℂ)
    (coordinate : ∀ x, v x = phase x * w (label x)) :
    phasedClassChart label width phase *ᵥ (balancedCopyScale width • w) = v := by
  funext x
  rw [Matrix.mulVec,dotProduct,Finset.sum_eq_single (label x)]
  · simp only [phasedClassChart,Matrix.of_apply,ite_true,Pi.smul_apply,smul_eq_mul,coordinate]
    calc
      _ = ((balancedCopyScale width)⁻¹ * balancedCopyScale width) * (phase x * w (label x)) := by ring
      _ = _ := by rw [inv_mul_cancel₀ (balancedCopyScale_ne_zero _ positive),one_mul]
  · intro j _ off
    simp [phasedClassChart,Ne.symm off]
  · simp

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
/-- At equal probe labels the two source tables differ by exactly
the conjugate of their power quotient. -/
theorem poweredLeftRatio_diagonal_of_quotient
    (A B D : Matrix I I ℂ)
    (quotient : ∀ i j, A i j = D i j * B i j)
    (unit : ∀ i j, star (B i j) * B i j = 1) (x : I) :
    poweredLeftRatio A B x x = fun y => star (D x y) := by
  funext y
  simp only [poweredLeftRatio,quotient,star_mul,mul_comm (star (D x y)),mul_assoc,
    ← mul_assoc (star (B x y)),unit,one_mul]

omit [DecidableEq J] in
/-- An originally occupied diagonal ratio is matched by the
entire restricted crossing, at the original probe coordinate. -/
theorem poweredOppositePassage_matches_diagonal [Nonempty I]
    (χ : Matrix (I × I) (I × I) ℂ) (laws : CheckerboardBlockProjections χ)
    (W : Matrix I J ℂ) (x : I) (v : I → ℂ)
    (unit : ∀ y, star (v y) * v y = 1)
    (diagonal : passageBlock χ x x = (Fintype.card I : ℂ)⁻¹ • vecMulVec v (star v))
    (occupied : (W * Wᴴ) *ᵥ v = v) :
    let u := Wᴴ *ᵥ v
    (restrictProbePassage W χ) *ᵥ (fun p => ((Pi.single x 1) : I → ℂ) p.1 * u p.2) =
      fun p => u p.1 * ((Pi.single x 1) : I → ℂ) p.2 := by
  intro u
  have paired : star v ⬝ᵥ v = (Fintype.card I : ℂ) := by
    simp only [dotProduct,Pi.star_apply,unit,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  have point : passageBlock χ x x *ᵥ v = v := by
    rw [diagonal,Matrix.smul_mulVec,Matrix.vecMulVec_mulVec,paired]
    funext y
    simp only [Pi.smul_apply,MulOpposite.smul_eq_mul_unop,MulOpposite.unop_op,smul_eq_mul]
    rw [mul_comm (v y),← mul_assoc,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),one_mul]
  have full (z : I) : passageBlock χ z x *ᵥ v = if z = x then v else 0 := by
    by_cases same : z = x
    · subst z
      rw [point,ite_eq_left rfl]
    · calc
        _ = passageBlock χ z x *ᵥ (passageBlock χ x x *ᵥ v) := by rw [point]
        _ = _ := by rw [Matrix.mulVec_mulVec,laws.columnProduct,ite_eq_right same,Matrix.zero_mulVec,ite_eq_right same]
  have compressed (z : I) :
      passageBlock (restrictProbePassage W χ) z x *ᵥ u = if z = x then u else 0 := by
    rw [restrictProbePassage_block,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
    rw [show W *ᵥ u = v from by rw [show u = Wᴴ *ᵥ v from rfl, Matrix.mulVec_mulVec,occupied],full]
    by_cases same : z = x <;> simp [same,u]
  funext ⟨i,z⟩
  have entry :
      ((restrictProbePassage W χ) *ᵥ (fun p => ((Pi.single x 1) : I → ℂ) p.1 * u p.2)) (i,z) =
        (passageBlock (restrictProbePassage W χ) z x *ᵥ u) i := by
    simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Pi.single_apply,passageBlock,
      mul_ite,ite_mul]
  rw [entry,compressed]
  by_cases same : z = x <;> simp [same]

end SymPlGH.CopyPartition
