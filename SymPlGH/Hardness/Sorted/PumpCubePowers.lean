module

public import SymPlGH.Hardness.Sorted.PumpCube

/-!
# Powers of a fixed pump and of its blocks

Section 28 (all components have the same
parameters):

* `diag_pow_eq_of_ratioDiagonal`: a matrix diagonal in the ratio basis of
  one column has powers with constant diagonal (each power of `R` is
  diagonal in the same ratio bases, whose vectors have constant modulus).
* `pow_apply_of_block`, `pow_eq_zero_of_block`: powers of a matrix that
  vanishes between blocks are computed blockwise.
* `framePow`, `framePow_succ`: the closed form of the powers of the frame
  `D = ⊗ W(ρ_t)`, entry `∏_t ((1+ρ_t)^n ± (1-ρ_t)^n) / 2`.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Hardness.Sorted.Channel

open Matrix Finset
open scoped ComplexConjugate BigOperators

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Matrix ι ι ℂ}

/-- Powers of a matrix diagonal in the ratio basis have constant diagonal. -/
theorem diag_pow_eq_of_ratioDiagonal (hK : K.IsHadamard) [Nonempty ι] {X : Matrix ι ι ℂ}
    (fixed : RatioDiagonal X K) (n : ℕ) (r r' : ι) : (X ^ n) r r = (X ^ n) r' r' := by
  obtain ⟨c⟩ := ‹Nonempty ι›
  choose μ hμ using fixed c
  have powVec (d : ι) : (X ^ n) *ᵥ w K c d = μ d ^ n • w K c d := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hμ d, smul_smul,
        ← pow_succ]
  have diag (s : ι) : (X ^ n) s s = (Fintype.card ι : ℂ)⁻¹ * ∑ d, μ d ^ n := by
    have expand : (X ^ n) s s = ((X ^ n) * ∑ d, L K c d) s s := by rw [sum_L hK c, mul_one]
    rw [expand, Matrix.mul_sum, Matrix.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    have entry : ((X ^ n) * L K c d) s s =
        (Fintype.card ι : ℂ)⁻¹ * (((X ^ n) *ᵥ w K c d) s * conj (w K c d s)) := by
      simp only [Matrix.mul_apply, L, Matrix.of_apply, Matrix.mulVec, dotProduct, Finset.sum_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [entry, powVec, Pi.smul_apply, smul_eq_mul, mul_assoc]
    congr 1
    have unit : w K c d s * conj (w K c d s) = 1 := by
      simp only [w, map_mul, Complex.conj_conj]
      have h1 := (SymPlGH.Hardness.Sorted.IsHadamard.entry_unimodular' (hK := hK)) s c
      have h2 := (SymPlGH.Hardness.Sorted.IsHadamard.entry_unimodular (hK := hK)) s d
      linear_combination (conj (K s d) * K s d) * h1 + h2
    rw [unit, mul_one]
  rw [diag, diag]

section Blocks

variable {t : ℕ} (block : ι → Fin t) (R : Matrix ι ι ℝ)

/-- The block of `R` at `r`. -/
def blockOf (r : Fin t) : Matrix {v // block v = r} {v // block v = r} ℝ :=
  fun i j => R i.1 j.1

/-- For a block-diagonal matrix, every power vanishes across blocks. -/
theorem pow_eq_zero_of_block (cross : ∀ i j, block i ≠ block j → R i j = 0) :
    ∀ (n : ℕ) (i j : ι), block i ≠ block j → (R ^ n) i j = 0 := by
  intro n
  induction n with
  | zero => intro i j h; simp [show i ≠ j from fun e => h (e ▸ rfl)]
  | succ n ih =>
    intro i j h
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : block i = block l
    · rw [cross l j (hl ▸ h), mul_zero]
    · rw [ih i l hl, zero_mul]

/-- For a block-diagonal matrix, powers act blockwise. -/
theorem pow_apply_of_block (cross : ∀ i j, block i ≠ block j → R i j = 0) (r : Fin t) :
    ∀ (n : ℕ) (i j : {v // block v = r}), (R ^ n) i.1 j.1 = (blockOf block R r ^ n) i j := by
  intro n
  induction n with
  | zero =>
    intro i j
    simp only [pow_zero, Matrix.one_apply]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Subtype.ext_iff.not.mp h]
  | succ n ih =>
    intro i j
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply,
      ← Fintype.sum_subtype_add_sum_subtype (fun l => block l = r)]
    have outside : ∑ l : {l // ¬ block l = r}, (R ^ n) i.1 l.1 * R l.1 j.1 = 0 :=
      Finset.sum_eq_zero fun l _ => by
        rw [pow_eq_zero_of_block block R cross n i.1 l.1 (by rw [i.2]; exact Ne.symm l.2),
          zero_mul]
    rw [outside, add_zero]
    exact Finset.sum_congr rfl fun l _ => by rw [ih]; rfl

end Blocks

section Frame

variable {e : ℕ}

/-- The closed form of the `n`-th power of `D = ⊗ W(ρ_t)`. -/
def framePow (ρ : Fin e → ℝ) (n : ℕ) (x y : Fin e → Bool) : ℝ :=
  ∏ s, if x s = y s then ((1 + ρ s) ^ n + (1 - ρ s) ^ n) / 2
    else ((1 + ρ s) ^ n - (1 - ρ s) ^ n) / 2

/-- The first frame power is the frame table. -/
theorem framePow_one (ρ : Fin e → ℝ) (x y : Fin e → Bool) :
    framePow ρ 1 x y = frameTable ρ x y := by
  simp only [framePow, frameTable]
  refine Finset.prod_congr rfl fun s _ => ?_
  split_ifs <;> ring

/-- Frame powers satisfy the matrix-power recursion. -/
theorem framePow_succ (ρ : Fin e → ℝ) (n : ℕ) (x z : Fin e → Bool) :
    ∑ y, framePow ρ n x y * frameTable ρ y z = framePow ρ (n + 1) x z := by
  have e1 : ∀ y, framePow ρ n x y * frameTable ρ y z =
      ∏ s, ((if x s = y s then ((1 + ρ s) ^ n + (1 - ρ s) ^ n) / 2
        else ((1 + ρ s) ^ n - (1 - ρ s) ^ n) / 2) * (if y s = z s then 1 else ρ s)) := by
    intro y
    rw [framePow, frameTable, ← Finset.prod_mul_distrib]
  simp_rw [e1]
  rw [← Fintype.piFinset_univ, Finset.sum_prod_piFinset univ (fun s (b : Bool) =>
    (if x s = b then ((1 + ρ s) ^ n + (1 - ρ s) ^ n) / 2
      else ((1 + ρ s) ^ n - (1 - ρ s) ^ n) / 2) * (if b = z s then 1 else ρ s))]
  unfold framePow
  refine Finset.prod_congr rfl fun s _ => ?_
  cases hx : x s <;> cases hz : z s <;> simp <;> ring

/-- The diagonal of the `n`-th frame power is `∏ ((1 + ρ_s) ^ n + (1 - ρ_s) ^ n) / 2`. -/
theorem framePow_diag (ρ : Fin e → ℝ) (n : ℕ) (x : Fin e → Bool) :
    framePow ρ n x x = ∏ s, ((1 + ρ s) ^ n + (1 - ρ s) ^ n) / 2 := by
  simp [framePow]

/-- Every row sum of the frame table is `∏ (1 + ρ_s)`. -/
theorem frameTable_rowSum (ρ : Fin e → ℝ) (x : Fin e → Bool) :
    ∑ y, frameTable ρ x y = ∏ s, (1 + ρ s) := by
  unfold frameTable
  rw [← Fintype.piFinset_univ, Finset.sum_prod_piFinset univ (fun s (b : Bool) =>
    if x s = b then (1 : ℝ) else ρ s)]
  refine Finset.prod_congr rfl fun s _ => ?_
  cases x s <;> simp [add_comm]

end Frame

end SymPlGH.Hardness.Sorted.Channel
