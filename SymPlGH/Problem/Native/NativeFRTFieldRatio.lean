module

public import SymPlGH.Problem.Native.NativeNeutralReturnPositivePowers
public import SymPlGH.Core.PoweredSourceCubeRangeOverlap

/-!
# Finite raw type saturates the marked mixed ratio test

The chord is an occupied projection. A retained ratio sets the
positive common magnitude of the actual binary's nonzero
entries. The complementary projection handles the equality case.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH.CopyPartition Matrix
open scoped Classical Matrix ComplexOrder

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {X : Type} [Fintype X] [DecidableEq X]

/-- An actual calibrated mixed diamond on the original left
boundary supplies exactly the two occupied ratio alternatives. -/
theorem fieldRatioSupport_of_placedDiamond
    (g : NativeNeutralReturn P R true)
    (J : Matrix (Fin q) X ℂ) (iso : Jᴴ * J = 1)
    (A B : Matrix (Fin q) (Fin q) ℂ) (aHadamard : A.IsHadamard) (bHadamard : B.IsHadamard)
    (order : 0 < q) (scale : ℝ) (positive : 0 < scale)
    (read : ∀ x z,
      let v := poweredLeftRatio A B x z
      P.field.complexEmbedding (g.table x z) = (scale : ℂ) * (star v ⬝ᵥ ((J * Jᴴ) *ᵥ v)))
    (retained : ∃ x z, (J * Jᴴ) *ᵥ poweredLeftRatio A B x z = poweredLeftRatio A B x z)
    (finite : (ResidueBoundaryGadget.rays R (fun _ : Fin 2 => false)).Finite)
    (x z : Fin q) :
    let v := poweredLeftRatio A B x z
    (J * Jᴴ) *ᵥ v = v ∨ (J * Jᴴ) *ᵥ v = 0 := by
  intro v
  let Q := J * Jᴴ
  have psd : Q.PosSemidef := posSemidef_self_mul_conjTranspose J
  have idem : Q * Q = Q := by
    change (J * Jᴴ) * (J * Jᴴ) = _
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Jᴴ J, iso, Matrix.one_mul]
  have perpFactor : (1 - Q)ᴴ * (1 - Q) = 1 - Q := by
    rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,psd.isHermitian.eq,
      Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,idem,sub_self,sub_zero]
  have perp : (1 - Q).PosSemidef := perpFactor ▸ posSemidef_conjTranspose_mul_self (1 - Q)
  let score (x z : Fin q) : ℂ :=
    let u := poweredLeftRatio A B x z
    star u ⬝ᵥ (Q *ᵥ u)
  have scorePos (x z : Fin q) : 0 ≤ score x z := psd.dotProduct_mulVec_nonneg _
  let table : Matrix (Fin q) (Fin q) ℝ := fun x z => scale * (score x z).re
  have re (x z : Fin q) : (((score x z).re : ℝ) : ℂ) = score x z :=
    (Complex.eq_re_of_ofReal_le (r := 0) (by rw [Complex.ofReal_zero]; exact scorePos x z)).symm
  have placed (x z : Fin q) : P.field.complexEmbedding (g.table x z) = (table x z : ℂ) := by
    change _ = Complex.ofReal (scale * (score x z).re)
    rw [Complex.ofReal_mul,re]
    exact read x z
  have nonnegative (x z : Fin q) : 0 ≤ table x z :=
    mul_nonneg positive.le (Complex.le_def.mp (scorePos x z)).1
  have norm (x z : Fin q) :
      star (poweredLeftRatio A B x z) ⬝ᵥ poweredLeftRatio A B x z = (q : ℂ) := by
    have term (y : Fin q) : star (poweredLeftRatio A B x z y) * poweredLeftRatio A B x z y = 1 := by
      unfold poweredLeftRatio
      rw [star_mul, star_star]
      calc
        _ = (A x y * star (A x y)) * (star (B z y) * B z y) := by ring
        _ = _ := by rw [Unitary.mul_star_self_of_mem (aHadamard.apply_mem x y),
          Unitary.star_mul_self_of_mem (bHadamard.apply_mem z y),one_mul]
    simp only [dotProduct, Pi.star_apply, term]
    simp [Finset.sum_const]
  obtain ⟨u,w,fixed⟩ := retained
  have exactRef : score u w = (q : ℂ) := by
    dsimp only [score,Q]
    rw [fixed,norm]
  have reference : table u w = scale * (q : ℝ) := by simp [table,exactRef]
  have live : 0 < table u w := reference.symm ▸ mul_pos positive (Nat.cast_pos.mpr order)
  rcases g.nonnegative_table_eq_zero_or_of_finite_parallelPowers finite table placed nonnegative x z u w
      live with zero | full
  · right
    have vanish : (score x z).re = 0 := (mul_eq_zero.mp zero).resolve_left positive.ne'
    have val : score x z = 0 := by rw [← re x z,vanish,Complex.ofReal_zero]
    exact psd.dotProduct_mulVec_zero_iff.mp val
  · left
    have amount : (score x z).re = (q : ℝ) := by
      rw [reference] at full
      exact mul_left_cancel₀ positive.ne' full
    have val : score x z = (q : ℂ) := by rw [← re x z,amount,Complex.ofReal_natCast]
    have vanish : star v ⬝ᵥ ((1 - Q) *ᵥ v) = 0 := by
      rw [Matrix.sub_mulVec,Matrix.one_mulVec,dotProduct_sub,norm]
      change (q : ℂ) - score x z = 0
      rw [val,sub_self]
    have complement := perp.dotProduct_mulVec_zero_iff.mp vanish
    rw [Matrix.sub_mulVec,Matrix.one_mulVec] at complement
    exact (sub_eq_zero.mp complement).symm

end SymPlGH.TwoSorted.FieldReaderCycle
