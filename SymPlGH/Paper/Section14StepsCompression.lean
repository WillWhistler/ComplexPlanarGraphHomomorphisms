module

public import Mathlib

/-!
# A passage compressed to the range of a partial isometry (Section 14.6, Lemma 14.18)

Let `J` be a partial isometry with `J^*J = P`, a projection of rank `s` on `ℂ^ι`, let `L_{zx}` be an array of
projections of rank one on `ℂ^ι` with sum `I` in every row and column, and let `P_{zx}` be an array of
orthogonal projections on `ℂ^r` with sum `I` in every column. Suppose `J^* P_{zx} J = [zx ∈ D] L_{zx}` for a
set `D` of pairs that meets every row `z` in exactly `s` pairs. Then

* `compress_PY` (the range test): `P L_{zx} P = [zx ∈ D] L_{zx}`, so `P` commutes with every `L_{zx}`
  (`PY_comm`);
* `pass_mul_J` (**(14.Jleft)**): `P_{zx} J = J P L_{zx} P`; the passage maps the range of `J` into itself.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsCompression

open Matrix
open scoped ComplexOrder

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem trace_zero_iff {X : Matrix κ ι ℂ} : trace (Xᴴ * X) = 0 ↔ X = 0 :=
  trace_conjTranspose_mul_self_eq_zero_iff

theorem eq_zero_of_sum_trace {σ : Type} [Fintype σ] (X : σ → Matrix κ ι ℂ)
    (h : ∑ i, (X i)ᴴ * X i = 0) (i : σ) : X i = 0 := by
  have h0 : ∑ j, trace ((X j)ᴴ * X j) = 0 := by rw [← trace_sum, h, trace_zero]
  have nn : ∀ j ∈ Finset.univ, 0 ≤ trace ((X j)ᴴ * X j) :=
    fun j _ => (posSemidef_conjTranspose_mul_self _).trace_nonneg
  exact trace_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg nn).mp h0 i (Finset.mem_univ _))

variable (J : Matrix κ ι ℂ) (P : Matrix ι ι ℂ) (Lp : ι → ι → Matrix ι ι ℂ) (Pk : ι → ι → Matrix κ κ ℂ)
  (D : ι → ι → Prop) [∀ z x, Decidable (D z x)]

variable {J P Lp Pk D}

theorem J_mul_P (hPH : Pᴴ = P) (hPI : P * P = P) (hJ : Jᴴ * J = P) : J * P = J := by
  have : (J - J * P)ᴴ * (J - J * P) = 0 := by
    rw [conjTranspose_sub, conjTranspose_mul, hPH, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hJ,
      show P * Jᴴ * J = P * (Jᴴ * J) by rw [Matrix.mul_assoc], hJ, hPI,
      show Jᴴ * (J * P) = Jᴴ * J * P by rw [Matrix.mul_assoc], hJ, hPI,
      show P * Jᴴ * (J * P) = P * (Jᴴ * J) * P by simp only [Matrix.mul_assoc], hJ, hPI, hPI]
    simp
  exact (sub_eq_zero.mp (trace_zero_iff.mp (by rw [this, trace_zero]))).symm

/-- `J^* X J` when `X J` sits in the range: the case `zx ∈ D` of the range test. -/
theorem PLP_of_mem (hPH : Pᴴ = P) (hPI : P * P = P) (hJ : Jᴴ * J = P)
    (hrel : ∀ z x, Jᴴ * Pk z x * J = if D z x then Lp z x else 0) {z x : ι} (h : D z x) :
    P * Lp z x * P = Lp z x := by
  have e := hrel z x
  rw [if_pos h] at e
  rw [← e]
  have hJP := J_mul_P hPH hPI hJ
  calc P * (Jᴴ * Pk z x * J) * P = (J * P)ᴴ * Pk z x * (J * P) := by
        rw [conjTranspose_mul, hPH]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hJP]

/-- **The range test**: off `D`, `L_{zx}` annihilates the range of `P`. -/
theorem L_mul_P_of_not (hPH : Pᴴ = P) (hPI : P * P = P) (hJ : Jᴴ * J = P)
    (hLH : ∀ z x, (Lp z x)ᴴ = Lp z x) (hLI : ∀ z x, Lp z x * Lp z x = Lp z x)
    (hLtr : ∀ z x, trace (Lp z x) = 1) (hLrow : ∀ z, ∑ x, Lp z x = 1)
    (hrel : ∀ z x, Jᴴ * Pk z x * J = if D z x then Lp z x else 0) (s : ℕ)
    (hcount : ∀ z, (Finset.univ.filter (D z)).card = s) (htr : trace P = s) {z x : ι} (h : ¬ D z x) :
    Lp z x * P = 0 := by
  classical
  have tq : ∀ x', trace (P * Lp z x' * P) = trace ((Lp z x' * P)ᴴ * (Lp z x' * P)) := fun x' => by
    rw [conjTranspose_mul, hPH, hLH, show P * Lp z x' * (Lp z x' * P) = P * (Lp z x' * Lp z x') * P by
      simp only [Matrix.mul_assoc], hLI]
  have total : ∑ x', trace (P * Lp z x' * P) = s := by
    rw [← trace_sum, ← Finset.sum_mul, ← Finset.mul_sum, hLrow, Matrix.mul_one, hPI, htr]
  have onD : ∑ x' ∈ Finset.univ.filter (D z), trace (P * Lp z x' * P) = s := by
    rw [Finset.sum_congr rfl fun x' hx' => by rw [PLP_of_mem hPH hPI hJ hrel (Finset.mem_filter.mp hx').2, hLtr],
      Finset.sum_const, hcount, nsmul_eq_mul, mul_one]
  have offD : ∑ x' ∈ Finset.univ.filter (fun x' => ¬ D z x'), trace (P * Lp z x' * P) = 0 := by
    have := Finset.sum_filter_add_sum_filter_not Finset.univ (D z) fun x' => trace (P * Lp z x' * P)
    rw [total, onD] at this
    linear_combination this
  have nn : ∀ x' ∈ Finset.univ.filter (fun x' => ¬ D z x'), 0 ≤ trace (P * Lp z x' * P) :=
    fun x' _ => by rw [tq]; exact (posSemidef_conjTranspose_mul_self _).trace_nonneg
  have z0 := (Finset.sum_eq_zero_iff_of_nonneg nn).mp offD x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  rw [tq] at z0
  exact trace_zero_iff.mp z0

/-- **The range test, as a compression**: `P L_{zx} P = [zx ∈ D] L_{zx}`. -/
theorem compress_PY (hPH : Pᴴ = P) (hPI : P * P = P) (hJ : Jᴴ * J = P)
    (hLH : ∀ z x, (Lp z x)ᴴ = Lp z x) (hLI : ∀ z x, Lp z x * Lp z x = Lp z x)
    (hLtr : ∀ z x, trace (Lp z x) = 1) (hLrow : ∀ z, ∑ x, Lp z x = 1)
    (hrel : ∀ z x, Jᴴ * Pk z x * J = if D z x then Lp z x else 0) (s : ℕ)
    (hcount : ∀ z, (Finset.univ.filter (D z)).card = s) (htr : trace P = s) (z x : ι) :
    P * Lp z x * P = if D z x then Lp z x else 0 := by
  by_cases h : D z x
  · rw [if_pos h, PLP_of_mem hPH hPI hJ hrel h]
  · rw [if_neg h, Matrix.mul_assoc, L_mul_P_of_not hPH hPI hJ hLH hLI hLtr hLrow hrel s hcount htr h,
      Matrix.mul_zero]

/-- **`P` commutes with every `L_{zx}`.** -/
theorem PY_comm (hPH : Pᴴ = P) (hPI : P * P = P) (hJ : Jᴴ * J = P)
    (hLH : ∀ z x, (Lp z x)ᴴ = Lp z x) (hLI : ∀ z x, Lp z x * Lp z x = Lp z x)
    (hLtr : ∀ z x, trace (Lp z x) = 1) (hLrow : ∀ z, ∑ x, Lp z x = 1)
    (hrel : ∀ z x, Jᴴ * Pk z x * J = if D z x then Lp z x else 0) (s : ℕ)
    (hcount : ∀ z, (Finset.univ.filter (D z)).card = s) (htr : trace P = s) (z x : ι) :
    P * Lp z x = Lp z x * P := by
  by_cases h : D z x
  · have e := PLP_of_mem hPH hPI hJ hrel h
    calc P * Lp z x = P * (P * Lp z x * P) := by rw [e]
      _ = P * Lp z x * P := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPI]
      _ = P * Lp z x * P * P := by rw [Matrix.mul_assoc _ P P, hPI]
      _ = Lp z x * P := by rw [e]
  · have h0 := L_mul_P_of_not hPH hPI hJ hLH hLI hLtr hLrow hrel s hcount htr h
    have h1 : P * Lp z x = 0 := by
      have := congrArg conjTranspose h0
      rwa [conjTranspose_mul, hPH, hLH, conjTranspose_zero] at this
    rw [h0, h1]

/-- **(14.Jleft)**: `P_{zx} J = J P L_{zx} P`. -/
theorem pass_mul_J (hPH : Pᴴ = P) (hPI : P * P = P) (hJ : Jᴴ * J = P)
    (hLH : ∀ z x, (Lp z x)ᴴ = Lp z x) (hLI : ∀ z x, Lp z x * Lp z x = Lp z x)
    (hLtr : ∀ z x, trace (Lp z x) = 1) (hLrow : ∀ z, ∑ x, Lp z x = 1)
    (hKH : ∀ z x, (Pk z x)ᴴ = Pk z x) (hKI : ∀ z x, Pk z x * Pk z x = Pk z x)
    (hrel : ∀ z x, Jᴴ * Pk z x * J = if D z x then Lp z x else 0) (s : ℕ)
    (hcount : ∀ z, (Finset.univ.filter (D z)).card = s) (htr : trace P = s) (z x : ι) :
    Pk z x * J = J * (P * Lp z x * P) := by
  have hL' : Jᴴ * Pk z x * J = P * Lp z x * P := by
    rw [hrel, compress_PY hPH hPI hJ hLH hLI hLtr hLrow hrel s hcount htr]
  have idem : (P * Lp z x * P) * (P * Lp z x * P) = P * Lp z x * P := by
    rw [compress_PY hPH hPI hJ hLH hLI hLtr hLrow hrel s hcount htr]
    split_ifs
    · exact hLI z x
    · simp
  set Q := J * Jᴴ
  have hJP := J_mul_P hPH hPI hJ
  have X0 : ((1 - Q) * Pk z x * J)ᴴ * ((1 - Q) * Pk z x * J) = 0 := by
    have hQ : (1 - Q)ᴴ * (1 - Q) = 1 - Q := by
      have QH : Qᴴ = Q := by simp [Q, conjTranspose_mul]
      have QQ : Q * Q = Q := by
        show J * Jᴴ * (J * Jᴴ) = J * Jᴴ
        rw [show J * Jᴴ * (J * Jᴴ) = J * (Jᴴ * J) * Jᴴ by simp only [Matrix.mul_assoc], hJ, hJP]
      rw [conjTranspose_sub, conjTranspose_one, QH, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
        Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, QQ]
      abel
    calc ((1 - Q) * Pk z x * J)ᴴ * ((1 - Q) * Pk z x * J)
        = Jᴴ * Pk z x * ((1 - Q)ᴴ * (1 - Q)) * Pk z x * J := by
          rw [conjTranspose_mul, conjTranspose_mul, hKH]; simp only [Matrix.mul_assoc]
      _ = Jᴴ * (Pk z x * Pk z x) * J - (Jᴴ * Pk z x * J) * (Jᴴ * Pk z x * J) := by
          rw [hQ]; simp only [Q, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = 0 := by rw [hKI, hL', idem, sub_self]
  have := trace_zero_iff.mp (by rw [X0, trace_zero] : trace (((1 - Q) * Pk z x * J)ᴴ * ((1 - Q) * Pk z x * J)) = 0)
  have e : Pk z x * J = Q * Pk z x * J := by
    rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at this
    exact this
  rw [e, show Q * Pk z x * J = J * (Jᴴ * Pk z x * J) by simp only [Q, Matrix.mul_assoc], hL']

end SymPlGH.Paper.StepsCompression
