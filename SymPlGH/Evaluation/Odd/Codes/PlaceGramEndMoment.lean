module

public import SymPlGH.Evaluation.Odd.Codes.PlaceGramWholeClosure

/-!
# The Gram scalar from the end-cut trace moment, with the identity as the head (Lemma 15.17)

See Lemma 15.17.

With the identity of the physical pair as the head, the closure through the first passage gives
`Σ_z |tr A_z|² = k Σ_h |tr R_h|²` for the columns of the whole marginal (`EndMoment.moment_of_columns`), and the
unit in the span with the Gram `c P` gives the head moment. A single total moment `Σ_z |tr A_z|² = b k` of the passed
centre slices then forces `c = b` (`EndMoment.gram_of_end_trace`).
-/

@[expose] public section


noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace SymPlGH.Evaluation.Odd.Codes
open Matrix
open scoped Kronecker
namespace EndMoment

variable {V Y Z H : Type} [Fintype V] [DecidableEq V] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z] [Fintype H] [DecidableEq H]

/-- **The trace moment of the columns of the whole marginal** with the identity as the head. -/
theorem moment_of_columns (R : H → Matrix Y Y ℂ) (f : Matrix H Z ℂ)
    {k : ℂ} (hkr : star k = k)
    (hx : ∀ h, ∑ l, (f * fᴴ) l h * (R l).trace = k * (R h).trace) :
    (∑ z, star (colAct R f z).trace * (colAct R f z).trace) =
    k * ∑ h, star (R h).trace * (R h).trace := by
  have hw := closure_of_rowMoment' R 1 f hkr (by simp) (by simpa only [Matrix.one_mul] using hx)
  simp only [Matrix.mul_one, Matrix.trace_conjTranspose] at hw
  have ht (z : Z) : (colAct R f z).trace = ∑ h, f h z * (R h).trace := by
    simp only [colAct, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
  calc
    _ = ∑ z, ∑ h, (f h z * star (colAct R f z).trace) * (R h).trace := by
      refine Finset.sum_congr rfl fun z _ => ?_
      conv_lhs => rhs; rw [ht]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun h _ => by ring
    _ = _ := by
      rw [Finset.sum_comm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun h _ => by rw [← Finset.sum_mul, hw, mul_assoc]

/-- **The Gram scalar from the total trace moment of the passed centre slices** (Lemma 15.17). -/
theorem gram_of_end_trace (R : H → Matrix (V × Y) (V × Y) ℂ) (u : H → ℂ)
    {b c : ℂ} (hg : famGram R = c • kerProj (famGramCols R))
    (hu : 1 = ∑ h, u h • R h) (hcard : Fintype.card V = Fintype.card Y)
    (hne : (Fintype.card V : ℂ) ≠ 0)
    (A : Z → Matrix V V ℂ) (f : Matrix H Z ℂ)
    (hmarg : ∀ z, A z ⊗ₖ (1 : Matrix Y Y ℂ) = colAct R f z)
    (Q : H → Matrix (V × Y) (V × Y) ℂ) (S : H → H → Matrix V V ℂ)
    (hR : ∀ h, R h = ∑ l, Q l * (S l h ⊗ₖ (1 : Matrix Y Y ℂ)))
    {k : ℂ} (hk : k ≠ 0) (hkr : star k = k)
    (hS : ∀ j h, ∑ l, (f * fᴴ) l h • S j l = ∑ l, (f * fᴴ) j l • S l h)
    (hmid : ∀ l B, ∑ j, (f * fᴴ) j l * (Q j * (B ⊗ₖ (1 : Matrix Y Y ℂ))).trace =
      k * (Q l * (B ⊗ₖ (1 : Matrix Y Y ℂ))).trace)
    (hcut : ∑ z, star (A z).trace * (A z).trace = b * k) :
    famGram R = b • kerProj (famGramCols R) := by
  have hx := rowMoment_of_middle R Q S hR 1 (f * fᴴ) k hS
    (by simpa only [Matrix.one_mul] using hmid)
  simp only [Matrix.one_mul] at hx
  have he := moment_of_columns R f hkr hx
  have ht : (1 : Matrix (V × Y) (V × Y) ℂ).trace =
      (Fintype.card V : ℂ) * Fintype.card V := by
    rw [Matrix.trace_one, Fintype.card_prod, Nat.cast_mul, ← hcard]
  apply gram_of_head_moment R u 1 hg hu (Matrix.one_mul _)
  · rw [ht]
    exact mul_ne_zero hne hne
  simp only [Matrix.mul_one, Matrix.one_mul, Matrix.trace_conjTranspose, ht]
  apply mul_left_cancel₀ hk
  rw [← he, ← mul_assoc, mul_comm k b, ← hcut, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← hmarg, Matrix.trace_kronecker, Matrix.trace_one, ← hcard, star_mul', star_natCast]
  ring

end EndMoment
end SymPlGH.Evaluation.Odd.Codes
