module

public import SymPlGH.Paper.ShiftRuleOnce
public import SymPlGH.Hardness.Sorted.PumpClasses

/-!
# Tied couplings: the restriction to a coupling taken once is needed

The witness after Theorem 29.2 of the paper. Let `ζ` be a primitive eighth root of unity
(`ζ² = i`) and `H` the Hadamard matrix of order four whose rows, for the bit vectors
`00, 01, 10, 11`, are `c ↦ ζ^c, ζ^{7c}, ζ^{3c}, ζ^{5c}` (`H4`, `H4_eq_pow`). With `p = 1`,
`t̄ = 1` and two equal couplings `κ₁ = κ₂ = κ` it satisfies the hypothesis on the quotients
(`ratioDiagonal_H4`, `exists_ratioCube_H4`). The number `κ^{01} = κ^{10}` is not taken once
(`not_takenOnce_H4`), and at `δ = 01` the shift rule fails in every class of columns of every
factorization through the column classes (`not_shiftRule_H4`): no unimodular `ε` and signs `σ`
give `V((j, s + δ), c) = ε(j, s) σ(c) V((j, s), c)`. So the rows of a thread need not be
duplicates shifted by `δ`, and the computation of Theorem 29.2 at the sector `δ = δ' = 01` does
not go through; the theorem states its value clause only where `κ^δ` is taken once.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.TiedWitness

open Finset SymPlGH.Hardness.Sorted SymPlGH.Hardness.Sorted.Channel SymPlGH.Paper.ShiftRule
open Complex
open scoped ComplexConjugate BigOperators

/-- A square root of `i`: a primitive eighth root of unity. -/
def zeta : ℂ := Classical.choose (IsAlgClosed.exists_pow_nat_eq I (n := 2) (by norm_num))

theorem zeta_sq : zeta ^ 2 = I :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq I (n := 2) (by norm_num))

theorem zeta_normSq : Complex.normSq zeta = 1 := by
  have h : Complex.normSq (zeta ^ 2) = 1 := by rw [zeta_sq]; simp
  rw [map_pow] at h
  have hnn := Complex.normSq_nonneg zeta
  nlinarith [sq_nonneg (Complex.normSq zeta - 1), sq_nonneg (Complex.normSq zeta + 1)]

theorem conj_zeta_mul : conj zeta * zeta = 1 := by
  rw [mul_comm, Complex.mul_conj, zeta_normSq]; simp

theorem zeta_ne_zero : zeta ≠ 0 := by
  intro h; have := zeta_normSq; rw [h] at this; simp at this

theorem zeta_pow (n : ℕ) : zeta ^ n = I ^ (n / 2) * zeta ^ (n % 2) := by
  conv_lhs => rw [← Nat.div_add_mod n 2, pow_add, pow_mul, zeta_sq]

/-- The Gaussian units of the rows. -/
def gauss : Fin 4 → Fin 4 → ℂ :=
  ![![1, 1, I, I], ![1, -I, -I, -1], ![1, I, -I, 1], ![1, -1, I, -I]]

/-- The factor `ζ` of the odd columns. -/
def oddf (c : Fin 4) : ℂ := if c.val % 2 = 1 then zeta else 1

/-- **The Hadamard matrix of the witness.** -/
def H4 : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun r c => gauss r c * oddf c

/-- The multipliers `1, 7, 3, 5` of the rows. -/
def mult : Fin 4 → ℕ := ![1, 7, 3, 5]

/-- The rows of `H4` are `c ↦ ζ^c, ζ^{7c}, ζ^{3c}, ζ^{5c}`. -/
theorem H4_eq_pow (r c : Fin 4) : H4 r c = zeta ^ (mult r * c.val) := by
  rw [zeta_pow]
  fin_cases r <;> fin_cases c <;>
    simp [H4, gauss, oddf, mult, pow_succ]

theorem oddf_unit (c : Fin 4) : conj (oddf c) * oddf c = 1 := by
  unfold oddf; split_ifs
  · exact conj_zeta_mul
  · simp

theorem gauss_unit (r c : Fin 4) : conj (gauss r c) * gauss r c = 1 := by
  fin_cases r <;> fin_cases c <;> simp [gauss]

theorem isHadamard_H4 : H4.IsHadamard := by
  refine Matrix.IsHadamard.of_mul_conjTranspose (fun i j => ?_) ?_ ?_
  · refine Unitary.mem_iff.mpr ⟨?_, ?_⟩
    · show conj (H4 i j) * H4 i j = 1
      simp only [H4, Matrix.of_apply, map_mul]
      linear_combination (conj (oddf j) * oddf j) * gauss_unit i j + oddf_unit j
    · show H4 i j * conj (H4 i j) = 1
      simp only [H4, Matrix.of_apply, map_mul]
      linear_combination (conj (oddf j) * oddf j) * gauss_unit i j + oddf_unit j
  · ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, H4, Matrix.of_apply, Complex.star_def,
      map_mul, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have e : ∀ c, gauss i c * oddf c * (conj (gauss j c) * conj (oddf c)) =
        gauss i c * conj (gauss j c) := fun c => by
      linear_combination (gauss i c * conj (gauss j c)) * oddf_unit c
    simp only [e, Fin.sum_univ_four, Fintype.card_fin]
    fin_cases i <;> fin_cases j <;> simp [gauss] <;> ring_nf
  · exact isRegular_iff_ne_zero.mpr (by norm_num)

/-! ### The labelling and the hypothesis on the quotients -/

/-- The bit vectors of the rows: `0 ↦ 00`, `1 ↦ 01`, `2 ↦ 10`, `3 ↦ 11`. -/
def bitsOf (i : Fin 4) : Fin 2 → Bool := ![decide (2 ≤ i.val), decide (i.val % 2 = 1)]

/-- The labelling of the rows by `(summand, bit vector)` and a third coordinate, with `p = 1`
and `t̄ = 1`. -/
def lab4 : Fin 4 ≃ Lab 1 2 × Fin 1 where
  toFun i := ((0, bitsOf i), 0)
  invFun x := ⟨(if x.1.2 0 then 2 else 0) + (if x.1.2 1 then 1 else 0), by
    split_ifs <;> norm_num⟩
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by
    obtain ⟨⟨j, s⟩, u⟩ := x
    have hj : j = 0 := Subsingleton.elim _ _
    have hu : u = 0 := Subsingleton.elim _ _
    subst hj hu
    have hs : s = ![s 0, s 1] := by funext t; fin_cases t <;> rfl
    rw [hs]
    cases s 0 <;> cases s 1 <;> rfl

/-- Two equal couplings. -/
def tied (κ : ℝ) : Fin 2 → ℝ := fun _ => κ

/-- The vector of a quotient of two columns, without its common factor. -/
def uvec (c d : Fin 4) (r : Fin 4) : ℂ := gauss r c * conj (gauss r d)

theorem w_H4 (c d r : Fin 4) :
    Channel.w H4 c d r = (oddf c * conj (oddf d)) * uvec c d r := by
  simp only [Channel.w, H4, Matrix.of_apply, map_mul, uvec]
  ring

/-- The eigenvalue of the quotient of the columns `c` and `d`. -/
def eig (κ : ℝ) (c d : Fin 4) : ℂ :=
  if (c.val + 4 - d.val) % 4 = 0 then ((1 + κ) ^ 2 : ℝ)
  else if (c.val + 4 - d.val) % 4 = 2 then ((1 - κ) ^ 2 : ℝ) else ((1 - κ) * (1 + κ) : ℝ)

theorem cubeR_H4 (κ : ℝ) (r r' : Fin 4) :
    cubeR lab4 (tied κ) r r' =
      (((if bitsOf r 0 = bitsOf r' 0 then 1 else κ) *
        (if bitsOf r 1 = bitsOf r' 1 then 1 else κ) : ℝ) : ℂ) := by
  simp only [cubeR, cubeT, lab4, frameTable, Fin.prod_univ_two, tied, Matrix.of_apply,
    Equiv.coe_fn_mk, ↓reduceIte]
  rfl

theorem eigen_uvec (κ : ℝ) (c d : Fin 4) :
    (cubeR lab4 (tied κ)).mulVec (uvec c d) = eig κ c d • uvec c d := by
  ext r
  simp only [Matrix.mulVec, dotProduct, cubeR_H4, Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul]
  fin_cases c <;> fin_cases d <;> fin_cases r <;>
    simp [uvec, gauss, bitsOf, eig] <;> ring_nf

/-- **The hypothesis on the quotients** for `H4` with two equal couplings: every quotient of two
columns is an eigenvector of `Ising(κ, κ)`. -/
theorem ratioDiagonal_H4 (κ : ℝ) : RatioDiagonal (cubeR lab4 (tied κ)) H4 := by
  intro c d
  refine ⟨eig κ c d, ?_⟩
  have hw : Channel.w H4 c d = (oddf c * conj (oddf d)) • uvec c d := by
    funext r; rw [w_H4]; rfl
  rw [hw, Matrix.mulVec_smul, eigen_uvec, smul_comm]

theorem exists_ratioCube_H4 {κ : ℝ} (h0 : 0 < κ) (h1 : κ < 1) :
    Nonempty (RatioCube lab4 (tied κ) H4) :=
  exists_ratioCube isHadamard_H4 (fun _ => ⟨h0, h1⟩) (ratioDiagonal_H4 κ)

/-- The bit vector `01`. -/
def d01 : Fin 2 → Bool := ![false, true]

/-- `κ^{01} = κ^{10}`: the number `κ^{01}` is not taken once. -/
theorem not_takenOnce_H4 (κ : ℝ) : ¬ TakenOnce (tied κ) d01 := by
  intro h
  apply h ![true, false] (by decide)
  simp [kpow, Fin.prod_univ_two, tied, d01]

/-- **At `δ = 01` the shift rule fails.** For every factorization `R` of `H4` through its column
classes with two equal couplings, and every class of columns, there are no unimodular `ε` and
signs `σ` with `V((j, s + 01), c) = ε(j, s) σ(c) V((j, s), c)`. -/
theorem not_shiftRule_H4 {κ : ℝ} (R : RatioCube lab4 (tied κ) H4) (j : R.J) :
    ¬ ∃ ε : Lab 1 2 → ℂ, (∀ i, conj (ε i) * ε i = 1) ∧ ∃ s : Fin 4 → ℂ,
      (∀ c, R.cls c = j → s c = 1 ∨ s c = -1) ∧
      ∀ i c, R.cls c = j → R.V j (shift d01 i) c = ε i * s c * R.V j i c := by
  rintro ⟨ε, hε, s, hs, hV⟩
  -- every column lies in the class `j`
  have hall : ∀ c, R.cls c = j := by
    obtain ⟨Λ, D⟩ := R.data j
    have hcard := D.card
    have heq : (univ.filter fun c => R.cls c = j) = univ :=
      Finset.eq_univ_of_card _ (by rw [hcard]; simp)
    intro c
    have : c ∈ (univ.filter fun c => R.cls c = j) := by rw [heq]; exact mem_univ c
    simpa using this
  let i₀ : Lab 1 2 := (lab4 0).1
  have hsh : shift d01 i₀ = (lab4 1).1 := by
    simp [i₀, shift, lab4, bitsOf, d01]
    funext t; fin_cases t <;> rfl
  have row : ∀ c, H4 1 c * R.U 0 j = R.U 1 j * ε i₀ * s c * H4 0 c := by
    intro c
    rw [R.fact 1 c, R.fact 0 c, hall c]
    have h1 : R.V j (lab4 1).1 c = ε i₀ * s c * R.V j i₀ c := by
      rw [← hsh]; exact hV i₀ c (hall c)
    rw [h1]
    ring
  have e0 := row 0
  have e1 := row 1
  have hU : R.U 1 j * ε i₀ ≠ 0 := by
    refine mul_ne_zero ?_ ?_
    · intro h0; have := R.U_unit 1 j; rw [h0] at this; simp at this
    · intro h0; have := hε i₀; rw [h0] at this; simp at this
  have v00 : H4 0 0 = 1 := by simp [H4, gauss, oddf]
  have v10 : H4 1 0 = 1 := by simp [H4, gauss, oddf]
  have v01 : H4 0 1 = zeta := by simp [H4, gauss, oddf]
  have v11 : H4 1 1 = -I * zeta := by simp [H4, gauss, oddf]
  rw [v10, v00] at e0
  rw [v11, v01] at e1
  -- `s(1) = -i s(0)`
  have key : R.U 1 j * ε i₀ * (s 1 + I * s 0) = 0 := by
    have : zeta * (R.U 1 j * ε i₀ * (s 1 + I * s 0)) = 0 := by
      linear_combination (-1 : ℂ) * e1 - (I * zeta) * e0
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h zeta_ne_zero
    · exact h
  have hs1 : s 1 = -(I * s 0) := by
    rcases mul_eq_zero.mp key with h | h
    · exact absurd h hU
    · linear_combination h
  rcases hs 0 (hall 0) with h0 | h0 <;> rcases hs 1 (hall 1) with h1 | h1 <;>
    rw [h0, h1] at hs1 <;> simp [Complex.ext_iff] at hs1

end SymPlGH.Paper.TiedWitness
