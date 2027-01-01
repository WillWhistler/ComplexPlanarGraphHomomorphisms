module

public import SymPlGH.Core.Checkerboard.CheckerboardCurrentPassageIsometry
public import SymPlGH.Core.Checkerboard.CheckerboardSourceCrossingBlocks
public import SymPlGH.Core.MixedProbeCableMultiplication

/-!
# Orthogonal resolutions of checkerboard passage blocks

The source crossings and the change between current charts
have blocks given by scaled outer products. At each position
the corresponding vector is zero or has the required norm.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Matrix Classical ComplexOrder

variable {C X : Type} [Fintype C] [DecidableEq C] [Fintype X] [DecidableEq X]

/-- A unitary passage of Hermitian idempotents resolves the
identity separately in every row and every column. -/
theorem checkerboardBlockProjections_of_unitary_blocks
    (P : Matrix (X × C) (C × X) ℂ) (iso : Pᴴ * P = 1) (coiso : P * Pᴴ = 1)
    (herm : ∀ b a, (passageBlock P b a).IsHermitian)
    (idem : ∀ b a, IsIdempotentElem (passageBlock P b a)) :
    CheckerboardBlockProjections P := by
  have row (b : C) : ∑ a, passageBlock P b a = 1 := by
    simpa only [(idem _ _).eq, ite_true] using passageBlock_rowResolution P coiso herm b b
  have col (a : C) : ∑ b, passageBlock P b a = 1 := by
    simpa only [(idem _ _).eq, ite_true] using passageBlock_columnResolution P iso herm a a
  exact ⟨herm,
    fun b => product_eq_of_projection_sum (fun a => passageBlock P b a) (herm b) (idem b) (row b),
    fun a => product_eq_of_projection_sum (fun b => passageBlock P b a)
      (fun b => herm b a) (fun b => idem b a) (col a),
    row, col⟩

omit [DecidableEq X] in
private theorem scaled_outer_projection
    (c : ℂ) (real : star c = c) (v : X → ℂ)
    (norm : star v ⬝ᵥ v = 0 ∨ c * (star v ⬝ᵥ v) = 1) :
    (c • vecMulVec v (star v)).IsHermitian ∧ IsIdempotentElem (c • vecMulVec v (star v)) := by
  refine ⟨by simp [Matrix.IsHermitian, real], ?_⟩
  rcases norm with zero | unit
  · have vanished := dotProduct_star_self_eq_zero.mp zero
    simp [vanished, IsIdempotentElem]
  · change (c • vecMulVec v (star v)) * (c • vecMulVec v (star v)) = c • vecMulVec v (star v)
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul,
      smul_smul, smul_smul, mul_assoc, unit, mul_one]

variable [Nonempty C]

/-- At a fixed probe input and output the source crossing is
the orthogonal projection on the corresponding Hadamard ratio. -/
theorem checkerboardSourceCrossing_blocks {H : Matrix C C ℂ} (hadamard : H.IsHadamard) :
    CheckerboardBlockProjections (checkerboardSourceCrossing H) := by
  obtain ⟨iso, coiso⟩ := checkerboardSourceCrossing_unitary hadamard
  refine checkerboardBlockProjections_of_unitary_blocks _ iso coiso
    (checkerboardSourceCrossing_block_hermitian H) ?_
  intro k i
  let q : ℂ := Fintype.card C
  let v (x : C) := H x i * star (H x k)
  have qLive : q ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have unit (x : C) : star (v x) * v x = 1 := by
    calc
      _ = (star (H x i) * H x i) * (H x k * star (H x k)) := by
        simp only [v, star_mul, star_star]
        ring
      _ = _ := by
        rw [Unitary.star_mul_self_of_mem (hadamard.apply_mem x i),
          Unitary.mul_star_self_of_mem (hadamard.apply_mem x k), mul_one]
  have norm : star v ⬝ᵥ v = q := by
    simp only [dotProduct, Pi.star_apply, unit, Finset.sum_const, Finset.card_univ, nsmul_one, q]
  have block : passageBlock (checkerboardSourceCrossing H) k i = q⁻¹ • vecMulVec v (star v) := by
    ext a b
    simp only [checkerboardSourceCrossing_block_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      smul_eq_mul, Pi.star_apply, v, star_mul, star_star, q]
    ring
  rw [block]
  exact (scaled_outer_projection q⁻¹ (by simp [q]) v (Or.inr (by rw [norm, inv_mul_cancel₀ qLive]))).2

omit [Nonempty C] [Fintype X] [DecidableEq X] in
/-- A fixed pair of physical colours reads one outer product
of the row of the occupied chart at that pair. -/
theorem checkerboardCurrentOppositePassage_block
    (scale : ℂ) (J : Matrix (C × C) X ℂ) (a b : C) :
    let v (g : X) := star (J (a,b) g)
    passageBlock (checkerboardCurrentOppositePassage scale J) b a =
      (star scale * scale) • vecMulVec v (star v) := by
  intro v
  ext g h
  let L := checkerboardCurrentLeftChart scale J
  let R := checkerboardCurrentRightChart scale J
  change (∑ p : C × C, star (R p (g,b)) * L p (a,h)) = _
  have entry (x y : C) : star (R (x,y) (g,b)) * L (x,y) (a,h) =
      if a = x then if b = y then (star scale * scale) * (star (J (x,y) g) * J (x,y) h) else 0 else 0 := by
    by_cases row : a = x
    · subst x
      by_cases col : b = y
      · subst y
        simp only [L, R, checkerboardCurrentLeftChart, checkerboardCurrentRightChart,
          Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, ite_true, star_mul]
        ring
      · simp [R, checkerboardCurrentRightChart, col]
    · simp [L, checkerboardCurrentLeftChart, row]
  simp only [Fintype.sum_prod_type, entry]
  rw [Finset.sum_eq_single a]
  · simp [v, Matrix.vecMulVec_apply]
  · intro x _ off
    simp [Ne.symm off]
  · simp

omit [Nonempty C] in
/-- The chart transition of a current is a passage of
projections when each chart row is zero or has normalized
square norm. The two lifts must be isometries with one range. -/
theorem checkerboardCurrentOppositePassage_blocks
    (scale : ℂ) (J : Matrix (C × C) X ℂ)
    (leftIso : (checkerboardCurrentLeftChart scale J)ᴴ * checkerboardCurrentLeftChart scale J = 1)
    (rightIso : (checkerboardCurrentRightChart scale J)ᴴ * checkerboardCurrentRightChart scale J = 1)
    (range : ∀ v : C × X → ℂ, ∃ u : X × C → ℂ,
      checkerboardCurrentRightChart scale J *ᵥ u = checkerboardCurrentLeftChart scale J *ᵥ v)
    (norm : ∀ a b, let v (g : X) := J (a,b) g
      star v ⬝ᵥ v = 0 ∨ (star scale * scale) * (star v ⬝ᵥ v) = 1) :
    CheckerboardBlockProjections (checkerboardCurrentOppositePassage scale J) := by
  obtain ⟨iso, coiso⟩ := checkerboardCurrentOppositePassage_unitary scale J leftIso rightIso range
  have outer (b a : C) : (passageBlock (checkerboardCurrentOppositePassage scale J) b a).IsHermitian ∧
      IsIdempotentElem (passageBlock (checkerboardCurrentOppositePassage scale J) b a) := by
    rw [checkerboardCurrentOppositePassage_block]
    apply scaled_outer_projection
    · simp [star_mul]
    · let v : X → ℂ := fun g => J (a,b) g
      change star (star v) ⬝ᵥ star v = 0 ∨ (star scale * scale) * (star (star v) ⬝ᵥ star v) = 1
      rw [star_star, dotProduct_comm v (star v)]
      exact norm a b
  exact checkerboardBlockProjections_of_unitary_blocks _ iso coiso
    (fun b a => (outer b a).1) (fun b a => (outer b a).2)

end SymPlGH.CopyPartition
