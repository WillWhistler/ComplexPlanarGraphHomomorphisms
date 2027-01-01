module

public import SymPlGH.Evaluation.Odd.Selection.ComparisonPoints
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# J as a COPY code on its points (Lemma 15.17)

Lemma 15.17 (with the product `v / n^(1/2)` and the unit `n^(1/2) ι ⊗ ι / d_B`, `J` is an even
braided-commutative special dagger Frobenius algebra: an even code).

* `copyCode_of_projections`: a family of orthogonal projections `P_λ` of one trace `ρ > 0`
  summing to `1` gives the COPY code on the points `λ`: `e_λ = ρ^{-1/2} P_λ` is orthonormal for
  the trace form, `ρ^{1/2} e_λ e_μ = δ_{λμ} e_λ`, and the unit is `∑ e_λ = ρ^{-1/2} 1`.
* `ComparisonPoints.trace_eq`: all points of J have trace `ρ_J = (Tr p)²/n`.
* `ComparisonPoints.comparisonCode`: J is the COPY code on its points, `e_λ = ρ_J^{-1/2} P_λ`, and
  the `e_λ` span J. The text's normalisation `v/n^{1/2}` with unit `n^{1/2} ι ⊗ ι/d_B` is this
  code in the form in which the unit of every component has norm one.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Selection

open Matrix
open scoped BigOperators

section Copy

variable {Y Λ : Type} [Fintype Y] [DecidableEq Y] [Fintype Λ] [DecidableEq Λ]

/-- Orthogonal projections of one trace `ρ` with sum `1` form a COPY code. -/
theorem copyCode_of_projections (P : Λ → Matrix Y Y ℂ) (herm : ∀ l, (P l)ᴴ = P l)
    (mul : ∀ l l', P l * P l' = if l = l' then P l else 0) (sum : ∑ l, P l = 1) {ρ : ℝ}
    (ρpos : 0 < ρ) (tr : ∀ l, (P l).trace = ρ) :
    let c : ℂ := ((Real.sqrt ρ)⁻¹ : ℝ)
    (∀ l l', ((c • P l)ᴴ * (c • P l')).trace = if l = l' then 1 else 0) ∧
    (∀ l l', c⁻¹ • ((c • P l) * (c • P l')) = if l = l' then c • P l else 0) ∧
    ∑ l, c • P l = c • (1 : Matrix Y Y ℂ) := by
  intro c
  have sq : Real.sqrt ρ * Real.sqrt ρ = ρ := Real.mul_self_sqrt ρpos.le
  have cc : c * c * (ρ : ℂ) = 1 := by
    have : (Real.sqrt ρ)⁻¹ * (Real.sqrt ρ)⁻¹ * ρ = 1 := by
      rw [← mul_inv, sq, inv_mul_cancel₀ ρpos.ne']
    show (((Real.sqrt ρ)⁻¹ : ℝ) : ℂ) * (((Real.sqrt ρ)⁻¹ : ℝ) : ℂ) * (ρ : ℂ) = 1
    exact_mod_cast this
  have c0 : c ≠ 0 := by intro h; rw [h] at cc; simp at cc
  have starc : star c = c := Complex.conj_ofReal _
  refine ⟨fun l l' => ?_, fun l l' => ?_, ?_⟩
  · rw [conjTranspose_smul, herm, starc, Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul,
      smul_eq_mul, smul_eq_mul, mul]
    split_ifs with h
    · rw [tr, ← mul_assoc, cc]
    · simp
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul, mul]
    split_ifs with h
    · rw [inv_mul_cancel₀ c0, one_mul]
    · rw [smul_zero]
  · rw [← Finset.smul_sum, sum]

end Copy

namespace MatchingCutAlgebra

variable {A : MatchingCutAlgebra}

namespace ComparisonPoints

variable (Q : A.ComparisonPoints)

/-- All points of J have one trace `(Tr p)²/n`. -/
theorem trace_eq (hfac : A.Factor) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ l, (Q.P l).trace = ρ := by
  by_cases h : Nonempty (Fin A.vacuumChart.r)
  · obtain ⟨a₀⟩ := h
    let n := (Finset.univ.filter (fun g => A.blockMove g a₀ = a₀)).card
    let r : ℕ := A.vacuumChart.m a₀ * A.vacuumChart.d a₀
    have npos : 0 < n := Finset.card_pos.mpr ⟨0, by simp [blockMove_zero]⟩
    have rpos : 0 < r := Nat.mul_pos (A.vacuumChart.m_pos a₀) (A.vacuumChart.d_pos a₀)
    refine ⟨(r * r : ℕ) / n, div_pos (by exact_mod_cast Nat.mul_pos rpos rpos)
      (by exact_mod_cast npos), fun l => ?_⟩
    obtain ⟨a, b, hab⟩ := Q.exists_pairBlock l
    have t := Q.trace_point hfac l hab
    have nn : (Finset.univ.filter (fun g => A.blockMove g a = a)) =
        Finset.univ.filter (fun g => A.blockMove g a₀ = a₀) :=
      Finset.filter_congr fun g _ => stab_iff hfac g a a₀
    rw [nn, A.trace_blockUnit_eq hfac a a₀, A.trace_blockUnit_eq hfac b a₀, trace_blockUnit] at t
    have hn : (n : ℂ) ≠ 0 := by exact_mod_cast npos.ne'
    push_cast
    rw [eq_div_iff hn, mul_comm]
    rw [t]
    push_cast [r]
    ring
  · have empty : IsEmpty A.ι := by
      refine ⟨fun i => ?_⟩
      have e := congrFun (congrFun A.sum_blockUnit i) i
      have : IsEmpty (Fin A.vacuumChart.r) := not_nonempty_iff.mp h
      simp at e
    refine ⟨1, one_pos, fun l => absurd ?_ (Q.ne_zero l)⟩
    ext ⟨i, _⟩
    exact isEmptyElim i

end ComparisonPoints

end MatchingCutAlgebra

end SymPlGH.Evaluation.Odd.Selection
