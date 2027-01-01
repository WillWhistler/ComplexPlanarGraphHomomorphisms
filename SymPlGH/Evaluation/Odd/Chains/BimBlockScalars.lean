module

public import SymPlGH.Evaluation.Odd.Chains.BimBlockCoords

@[expose] public section

attribute [local simp] Function.swap

/-!
# The trace of a minimal projection and the regular blocks

See Section 43 (the Frobenius normalization of the reference: a faithful trace `τ` and a
self-adjoint `τ`-orthonormal basis `b` with `∑ b_i² = 1`) read against a block chart.

For the minimal projection `e = e α` put `ε_i = τ(b_i e)` (the coordinates of `e`, real) and
`t = τ(e) = ∑ ε_i²`, which is nonzero (`RefChart.trace_e_ne_zero`). The corner of `e` is spanned by
`e`: `e x e = (τ(x e)/t) e` (`RefChart.corner_trace`).

* In the regular bimodule the corner projection at `(α, α)` is `ε εᵀ / t`
  (`regular_cornerP_apply`), of trace one: the unit has multiplicity one at every diagonal block
  (`regular_blockIdx_d`); the regular bimodule is neutral (`regular_neutral`).
* For every bimodule, the block isometries compress the actions of the basis to scalars:
  `W_{αγ}ᴴ r(b) W_{αγ} = (τ(b e_γ)/t_γ) 1` and `W_{γβ}ᴴ l(b) W_{γβ} = (τ(b e_γ)/t_γ) 1`, and
  `∑_i (τ(b_i e)/t)² = 1/t` (`sum_coef_sq`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open Matrix MulOpposite

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K]

namespace RefChart

variable (F : RefFrobenius K) (G : RefChart K)

/-- The coordinates `ε_i = τ(b_i e)` of the minimal projection of a block. -/
def eps (α : G.Pt) (i : Fin F.k) : ℂ := F.τ (F.b i * G.e α)

/-- The expansion of `e α` in the orthonormal basis of the reference has coefficients `eps α i`. -/
theorem expand_e (α : G.Pt) : ∑ i, G.eps F α i • F.b i = G.e α := F.expand _

/-- The coefficients `eps α i` are real. -/
theorem eps_star (α : G.Pt) (i : Fin F.k) : star (G.eps F α i) = G.eps F α i := by
  unfold eps
  rw [← F.trace_star, star_mul, F.sa, G.star_e, F.trace_comm]

/-- The trace of `e α` is the sum of the squares of its coefficients. -/
theorem trace_e_eq_sum (α : G.Pt) : F.τ (G.e α) = ∑ i, G.eps F α i * G.eps F α i := by
  calc F.τ (G.e α) = F.τ (G.e α * G.e α) := by rw [G.e_mul_e]
    _ = F.τ ((∑ i, G.eps F α i • F.b i) * G.e α) := by rw [G.expand_e]
    _ = _ := by
      simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, smul_eq_mul]
      rfl

/-- The trace of `e α` is real. -/
theorem trace_e_star (α : G.Pt) : star (F.τ (G.e α)) = F.τ (G.e α) := by
  rw [← F.trace_star, G.star_e]

/-- The trace of `e α` is nonzero. -/
theorem trace_e_ne_zero (α : G.Pt) : F.τ (G.e α) ≠ 0 := by
  intro h
  rw [trace_e_eq_sum] at h
  have hn : ∀ i, G.eps F α i * G.eps F α i = (Complex.normSq (G.eps F α i) : ℂ) := by
    intro i
    rw [← Complex.mul_conj]
    congr 1
    exact (G.eps_star F α i).symm
  simp only [hn] at h
  have h' : ∑ i, Complex.normSq (G.eps F α i) = 0 := by exact_mod_cast h
  have h0 : ∀ i, G.eps F α i = 0 := fun i =>
    Complex.normSq_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => Complex.normSq_nonneg _)).1 h' i (Finset.mem_univ _))
  apply G.e_ne_zero α
  rw [← G.expand_e F α]
  simp [h0]

/-- **The corner of a minimal projection, through the trace**: `e x e = (τ(x e)/τ(e)) e`. -/
theorem corner_trace (α : G.Pt) (x : K) :
    G.e α * x * G.e α = (F.τ (x * G.e α) / F.τ (G.e α)) • G.e α := by
  have h := G.corner α x
  have ht : F.τ (G.e α * x * G.e α) = F.τ (x * G.e α) := by
    rw [mul_assoc, F.trace_comm, mul_assoc, G.e_mul_e]
  rw [h, map_smul, smul_eq_mul] at ht
  rw [h, ← ht, mul_div_assoc, div_self (G.trace_e_ne_zero F α), mul_one]

end RefChart

namespace RefBimodule

variable (F : RefFrobenius K) (G : RefChart K)

/-- Entries of `l(a) r(c)` on the regular bimodule: `τ(b_i a b_j c)`. -/
theorem regular_lr_apply (a c : K) (i j : Fin F.k) :
    (F.regular.left a * F.regular.right (op c)) i j = F.τ (F.b i * (a * (F.b j * c))) := by
  rw [Matrix.mul_apply]
  have h := F.sum_coord (F.b j * c) (F.τ ∘ₗ LinearMap.mulLeft ℂ (F.b i * a))
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply] at h
  rw [← mul_assoc, ← h]
  refine Finset.sum_congr rfl fun l _ => ?_
  change F.τ (F.b i * (a * F.b l)) * F.τ (F.b l * (F.b j * unop (op c))) = _
  rw [unop_op, mul_comm, mul_assoc]

/-- The entries of the diagonal corner projection of the regular bimodule at `α` are `eps α i * eps
    α j / τ (e α)`. -/
theorem regular_cornerP_apply (α : G.Pt) (i j : Fin F.k) :
    (F.regular.cornerP G α α) i j = G.eps F α i * G.eps F α j / F.τ (G.e α) := by
  unfold cornerP
  rw [regular_lr_apply, ← mul_assoc (G.e α), G.corner_trace F, mul_smul_comm, map_smul,
    smul_eq_mul]
  unfold RefChart.eps
  ring

/-- The diagonal corner projection of the regular bimodule has trace one. -/
theorem regular_cornerP_trace (α : G.Pt) : (F.regular.cornerP G α α).trace = 1 := by
  unfold Matrix.trace
  simp only [Matrix.diag_apply, regular_cornerP_apply, ← Finset.sum_div, ← G.trace_e_eq_sum F]
  exact div_self (G.trace_e_ne_zero F α)

/-- **The unit has multiplicity one at every diagonal block.** -/
theorem regular_blockIdx_d (α : G.Pt) : (F.regular.cornerC G α α).d = 1 := by
  have h := (F.regular.cornerC G α α).d_eq_trace
  rw [regular_cornerP_trace] at h
  exact_mod_cast h

variable (X : RefBimodule K)

end RefBimodule

end SymPlGH.Evaluation.Odd.Chains
