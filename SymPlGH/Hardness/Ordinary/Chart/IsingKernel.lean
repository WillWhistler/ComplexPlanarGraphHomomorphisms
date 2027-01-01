module

public import SymPlGH.Hardness.Ordinary.Chart.Endpoint

/-!
# Stochastic Ising kernels on the support components

Theorem 34.5: `B_a := N^{∘a} / σ_a` is an
even stochastic binary, zero on the complement of the `E`-code, and on `Γ`
it is `J_h / h` times the Kronecker product over `l` of the matrices
`(1/2)[[1 + t, 1 − t], [1 − t, 1 + t]]`; a series word in the `B_{a_u}`
is on `Γ` the same Kronecker product with `t` replaced by `T_r`.

For a relation `F` whose classes carry a cube chart `φ` with fibres of `h`
colours, the kernel `kern T` with parameters `T u ∈ ℝ^e` (constant on
`F`-classes) is
`kern T (u, v) = [F u v] h⁻¹ ∏_l (1 ± T_l(u))/2`, the sign `+` when
`φ u` and `φ v` agree at `l`. Kernels multiply by multiplying parameters
(`kern_mul`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Chart

open SymPlGH.Hardness.Ordinary
open scoped BigOperators Matrix
open Classical

/-- Support classes with a cube chart whose fibres in each class have `h`
colours. -/
structure CubeChart (C : Type) [Fintype C] (e : ℕ) where
  F : Setoid C
  φ : C → Cube e
  h : ℕ
  h_pos : 0 < h
  fibre : ∀ u x, (Finset.univ.filter fun w => F u w ∧ φ w = x).card = h

namespace CubeChart

variable {C : Type} [Fintype C] {e : ℕ} (K : CubeChart C e)

/-- The sign `±1` of agreement at a coordinate. -/
def agree (x y : ZMod 2) : ℝ := if x = y then 1 else -1

/-- The stochastic Ising kernel with parameters `T`. -/
def kern (T : C → Fin e → ℝ) : Matrix C C ℝ := fun u v =>
  if K.F u v then (K.h : ℝ)⁻¹ * ∏ l, (1 + agree (K.φ u l) (K.φ v l) * T u l) / 2 else 0

/-- A sum over a class grouped by chart values. -/
theorem sum_class (u : C) (G : Cube e → ℝ) :
    ∑ w, (if K.F u w then G (K.φ w) else 0) = K.h * ∑ x, G x := by
  rw [← Finset.sum_filter]
  rw [← Finset.sum_fiberwise_of_maps_to (g := K.φ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have : ∀ w ∈ (Finset.univ.filter fun w => K.F u w).filter (fun w => K.φ w = x), G (K.φ w) = G x :=
    fun w hw => by rw [(Finset.mem_filter.mp hw).2]
  rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, Finset.filter_filter, K.fibre u x]

/-- The two-point identity behind `kern_mul`. -/
theorem sum_agree (a c : ZMod 2) (t t' : ℝ) :
    ∑ b : ZMod 2, (1 + agree a b * t) / 2 * ((1 + agree b c * t') / 2) =
      (1 + agree a c * (t * t')) / 2 := by
  rw [show ∀ f : ZMod 2 → ℝ, ∑ b, f b = f 0 + f 1 from fun f => Fin.sum_univ_two f]
  have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases h01 a with rfl | rfl <;> rcases h01 c with rfl | rfl <;>
    simp (config := {decide := true}) [agree] <;> ring

/-- **Kernels multiply by multiplying parameters.** -/
theorem kern_mul (T T' : C → Fin e → ℝ)
    (hT' : ∀ u w, K.F u w → T' u = T' w) :
    K.kern T * K.kern T' = K.kern (T * T') := by
  ext u v
  rw [Matrix.mul_apply]
  have hh : (K.h : ℝ) ≠ 0 := by exact_mod_cast K.h_pos.ne'
  by_cases huv : K.F u v
  · have hterm : ∀ w, K.kern T u w * K.kern T' w v =
        if K.F u w then (K.h : ℝ)⁻¹ * (K.h : ℝ)⁻¹ *
          ∏ l, ((1 + agree (K.φ u l) (K.φ w l) * T u l) / 2 *
            ((1 + agree (K.φ w l) (K.φ v l) * T' u l) / 2)) else 0 := by
      intro w
      by_cases huw : K.F u w
      · have hwv : K.F w v := K.F.trans (K.F.symm huw) huv
        simp only [kern, huw, hwv, ↓reduceIte, hT' u w huw, Finset.prod_mul_distrib]
        ring
      · simp [kern, huw]
    rw [Finset.sum_congr rfl fun w _ => hterm w]
    rw [K.sum_class u (fun x => (K.h : ℝ)⁻¹ * (K.h : ℝ)⁻¹ *
      ∏ l, ((1 + agree (K.φ u l) (x l) * T u l) / 2 *
        ((1 + agree (x l) (K.φ v l) * T' u l) / 2)))]
    rw [← Finset.mul_sum]
    have hprod : ∑ x : Cube e, ∏ l, ((1 + agree (K.φ u l) (x l) * T u l) / 2 *
        ((1 + agree (x l) (K.φ v l) * T' u l) / 2)) =
        ∏ l, (1 + agree (K.φ u l) (K.φ v l) * (T u l * T' u l)) / 2 := by
      rw [← Fintype.prod_sum (fun l (b : ZMod 2) => (1 + agree (K.φ u l) b * T u l) / 2 *
        ((1 + agree b (K.φ v l) * T' u l) / 2))]
      exact Finset.prod_congr rfl fun l _ => sum_agree _ _ _ _
    rw [hprod]
    simp only [kern, huv, ↓reduceIte, Pi.mul_apply]
    field_simp
  · have : ∀ w, K.kern T u w * K.kern T' w v = 0 := by
      intro w
      by_cases huw : K.F u w
      · have hwv : ¬ K.F w v := fun hwv => huv (K.F.trans huw hwv)
        simp [kern, hwv]
      · simp [kern, huw]
    rw [Finset.sum_congr rfl fun w _ => this w]
    simp [kern, huv]

end CubeChart

end SymPlGH.Hardness.Ordinary.Chart
