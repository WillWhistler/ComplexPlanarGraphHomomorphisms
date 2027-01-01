module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Tactic.Ring

/-!
# Periodic weighted traces at inverse powers

For a tuple of matrices `A` with left inverse `B`, suppose the weighted
traces of positive powers of `A` are periodic of period eight. To read
the trace at `-p`, use the linear functional given by the weighted trace
after left multiplication by `B ^ p`. It is constant on positive powers
of `A ^ (8 * p)`. Finite dimensionality extends this to the zeroth power.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.MatchgateCycles.Weighted

/-- A functional constant on the positive powers of a left-invertible
element in a finite-dimensional algebra also takes that value at one. -/
private theorem constant_at_one {R : Type} [Ring R] [Algebra ℂ R] [FiniteDimensional ℂ R]
    (x y : R) (hy : y * x = 1) (F : R →ₗ[ℂ] ℂ) (c : ℂ)
    (h : ∀ j : ℕ, F (x ^ (j + 1)) = c) : F 1 = c := by
  let S : Submodule ℂ R :=
    { carrier := {v | ∀ j : ℕ, F (x ^ j * v) = F v}
      zero_mem' := by intro j; rw [mul_zero]
      add_mem' := by
        intro u v hu hv j
        rw [mul_add, map_add, hu j, hv j, map_add]
      smul_mem' := by
        intro a v hv j
        rw [mul_smul_comm, map_smul, hv j, map_smul] }
  have hx : F x = c := by simpa using h 0
  have xs : x ∈ S := by
    intro j
    rw [← pow_succ, h, hx]
  have stable : ∀ v ∈ S, x * v ∈ S := by
    intro v hv j
    rw [← mul_assoc, ← pow_succ, hv (j + 1)]
    simpa using (hv 1).symm
  let T : S →ₗ[ℂ] S := (LinearMap.mulLeft ℂ x).restrict stable
  have hi : Function.Injective (x * ·) :=
    (show Function.LeftInverse (y * ·) (x * ·) from by
      intro v
      simp only [← mul_assoc, hy, one_mul]).injective
  have inj : Function.Injective T := fun u v he => Subtype.ext (hi (congrArg Subtype.val he))
  obtain ⟨v, hv⟩ := LinearMap.surjective_of_injective inj ⟨x, xs⟩
  have hvx : x * v.val = x := congrArg Subtype.val hv
  have hv1 : v.val = 1 := hi (hvx.trans (mul_one x).symm)
  have key := v.property 1
  rw [pow_one, hvx, hv1, hx] at key
  exact key.symm

open Matrix

/-- Periodicity of the weighted traces on positive powers determines the
weighted traces of all positive powers of the inverse matrices. -/
theorem trace_backward {h : ℕ} {n : Fin h → ℕ} (c : Fin h → ℂ)
    (A B : ∀ g, Matrix (Fin (n g)) (Fin (n g)) ℂ)
    (hAB : ∀ g, B g * A g = 1) (f : ℕ → ℂ) (hf : ∀ p, f (p + 8) = f p)
    (he : ∀ p : ℕ, 0 < p → ∑ g, c g * ((A g) ^ p).trace = f p)
    (p : ℕ) (hp : 0 < p) : ∑ g, c g * ((B g) ^ p).trace = f (7 * p) := by
  let F : (∀ g, Matrix (Fin (n g)) (Fin (n g)) ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun Y => ∑ g, c g * ((B g) ^ p * Y g).trace
      map_add' := by
        intro Y Z
        simp only [Pi.add_apply, Matrix.trace_add, mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro a Y
        simp only [Pi.smul_apply, Matrix.trace_smul, mul_smul_comm,
          RingHom.id_apply, Finset.smul_sum] }
  have per (j : ℕ) : f (7 * p + 8 * j) = f (7 * p) := by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.mul_succ, ← Nat.add_assoc, hf, ih]
  have hBA : B * A = 1 := funext hAB
  suffices F 1 = f (7 * p) by simpa [F] using this
  refine constant_at_one (A ^ (8 * p)) (B ^ (8 * p))
    (pow_mul_pow_eq_one _ hBA) F _ ?_
  intro j
  have e : 8 * p * (j + 1) = p + (7 * p + 8 * (p * j)) := by ring
  rw [← pow_mul, e]
  change ∑ g, c g * ((B g) ^ p * (A ^ (p + (7 * p + 8 * (p * j)))) g).trace = _
  simp only [Pi.pow_apply, pow_add _ p, ← Matrix.mul_assoc, pow_mul_pow_eq_one p (hAB _),
    Matrix.one_mul]
  rw [he _ (by omega), per]

end SymPlGH.Paper.MatchgateCycles.Weighted
