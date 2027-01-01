module

public import SymPlGH.Evaluation.Odd.Codes.FrobCopyRebase
/-!
# The points of a commutative code as a basis (Lemmas 13.19 and 15.17)

Lemmas 13.19 and 15.17 (the points of the centre are its block
units), Lemma 15.17.

A commutative code with projection `1` and algebraic product and unit has a **point basis** (`FrobCode.PointBasis`,
`FrobCode.exists_pointBasis`): a unitary `U` whose columns `v_t = U(·, t)` are the points of the code. They are
orthogonal idempotents for the product (`PointBasis.mul`), they sum to the unit (`PointBasis.sum`), they are
orthonormal (`PointBasis.orth`), hence linearly independent, and they span the coordinates: every vector is
`x = Σ_t ⟨v_t, x⟩ v_t` (`PointBasis.expand`), in particular `e_h = Σ_t conj(U(h, t)) v_t` (`PointBasis.coord`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition
open SymPlGH.Record.Direct (copyProduct unitColumn)
open scoped Matrix Kronecker

/-- **The points of a code as a basis**: a unitary with algebraic entries whose columns are orthogonal idempotents
for the product summing to the unit. -/
structure FrobCode.PointBasis (K : FrobCode) where
  /-- The number of points. -/
  k : ℕ
  /-- The points, as the columns. -/
  U : Matrix K.H (Fin k) ℂ
  iso : Uᴴ * U = 1
  coiso : U * Uᴴ = 1
  alg : ∀ i a, IsAlgebraic ℚ (U i a)
  /-- The points are orthogonal idempotents: `v_t v_t' = [t = t'] v_t`. -/
  mul : ∀ t t' g, ∑ a, ∑ b, K.m g (a, b) * (U a t * U b t') = if t = t' then U g t else 0
  /-- The points sum to the unit. -/
  sum : ∀ h, ∑ t, U h t = K.η h ()

namespace FrobCode.PointBasis

variable {K : FrobCode} (B : K.PointBasis)

/-- The point `t`, as a column. -/
def pt (t : Fin B.k) : Matrix K.H Unit ℂ := Matrix.of fun h _ => B.U h t

/-- **The points are orthonormal**: `Σ_h conj(v_t(h)) v_t'(h) = [t = t']`. -/
theorem orth (t t' : Fin B.k) : ∑ h, star (B.U h t) * B.U h t' = if t = t' then 1 else 0 := by
  have e := congrFun (congrFun B.iso t) t'
  simpa [Matrix.mul_apply, Matrix.one_apply] using e

/-- **The coordinate vectors in the points**: `Σ_t conj(U(h, t)) U(h', t) = [h = h']`. -/
theorem coord (h h' : K.H) : ∑ t, star (B.U h t) * B.U h' t = if h = h' then 1 else 0 := by
  have e := congrFun (congrFun B.coiso h') h
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at e
  rw [show (if h = h' then (1 : ℂ) else 0) = if h' = h then 1 else 0 by simp only [eq_comm], ← e]
  exact Finset.sum_congr rfl fun t _ => mul_comm _ _

/-- **The points span**: every vector is `x = Σ_t ⟨v_t, x⟩ v_t`. -/
theorem expand (x : K.H → ℂ) (h : K.H) : x h = ∑ t, (∑ h', star (B.U h' t) * x h') * B.U h t := by
  have e : ∀ h', (∑ t, star (B.U h' t) * B.U h t) * x h' = if h' = h then x h' else 0 := fun h' => by
    rw [B.coord h' h]
    split_ifs <;> simp
  rw [show x h = ∑ h', (∑ t, star (B.U h' t) * B.U h t) * x h' by
    rw [Finset.sum_congr rfl fun h' _ => e h', Finset.sum_ite_eq']; simp]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun h' _ => by ring

/-- **The points are linearly independent.** -/
theorem coeff_eq_zero (c : Fin B.k → ℂ) (hc : ∀ h, ∑ t, c t * B.U h t = 0) (t : Fin B.k) : c t = 0 := by
  have e : ∑ h, star (B.U h t) * ∑ t', c t' * B.U h t' = c t := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ t', ∑ h, star (B.U h t) * (c t' * B.U h t') = c t' * (if t = t' then 1 else 0) := fun t' => by
      rw [← B.orth t t', Finset.mul_sum]
      exact Finset.sum_congr rfl fun h _ => by ring
    rw [Finset.sum_congr rfl fun t' _ => this t']
    simp
  rw [← e]
  simp [hc]

end FrobCode.PointBasis

end SymPlGH.Evaluation.Odd.Codes
