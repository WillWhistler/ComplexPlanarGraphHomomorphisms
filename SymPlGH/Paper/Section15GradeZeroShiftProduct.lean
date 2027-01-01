module

public import SymPlGH.Paper.Section15GradeZeroShiftLetters

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 15.31: the shift of a letter respects the product of the label wire

On each class of the fine classes of a side the minimal projections `P_γ` of `𝒜` have entries of modulus
`1 / s`; with `P_γ² = P_γ` this makes each `P_γ` of rank one on the class (`fineLabel_rankOne`):
`(P_γ)_{j i} (P_γ)_{i k} = s⁻¹ (P_γ)_{j k}` for `i`, `j`, `k` in one class. Hence
`s Σ_c (P_c)_{j i} (P_c)_{i k} = [j = k]` on a class (`sum_fineLabel_pair`), and the shifts
`S_{c,e} = s (P_e ⊙ P_cᵀ)` of a letter respect the product `μ` of the label wire exactly
(`labelShift_product`): `S_{c,e} (x ⊙ y) = Σ_{c'} (S_{c',e} x) ⊙ (S_{c,c'} y)`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Fine MarkedRectangularOperator
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Equality

variable {ι : Type} (C : Finset ι)

/-- **Equality in the triangle inequality**: if `s` numbers of modulus `n⁻²` (`s = |C|`) add up to a number
of modulus `n⁻¹`, `n = s`, then each of them is the sum divided by `n`. -/
theorem eq_of_sum_normSq (n : ℝ) (hn : 0 < n) (hC : (C.card : ℝ) = n) (z : ι → ℂ) (w : ℂ)
    (hz : ∀ l ∈ C, Complex.normSq (z l) = (n ^ 2)⁻¹ ^ 2) (hw : Complex.normSq w = (n ^ 2)⁻¹)
    (hsum : ∑ l ∈ C, z l = w) : ∀ l ∈ C, z l = w / n := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have key : ∑ l ∈ C, Complex.normSq (z l - w / n) = 0 := by
    have e : ∀ l, Complex.normSq (z l - w / n) =
        Complex.normSq (z l) + Complex.normSq (w / n) - 2 * (z l * (starRingEnd ℂ) (w / n)).re := by
      intro l
      rw [Complex.normSq_sub]
    simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_congr rfl hz, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Complex.re_sum,
      ← Finset.sum_mul, hsum, hC]
    have h1 : (w * (starRingEnd ℂ) (w / n)).re = Complex.normSq w / n := by
      rw [map_div₀, Complex.conj_ofReal, mul_div_assoc', Complex.mul_conj]
      rw [show ((Complex.normSq w : ℂ) / (n : ℂ)) = ((Complex.normSq w / n : ℝ) : ℂ) by push_cast; ring]
      exact Complex.ofReal_re _
    rw [h1, Complex.normSq_div, Complex.normSq_ofReal, hw]
    field_simp
    ring
  intro l hl
  have h := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => Complex.normSq_nonneg (z l - w / n))).mp key l hl
  exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp h)

end Equality

theorem sum3_rot_labels {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (f : α → β → γ → ℂ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ a, ∑ b, f a b c := by
  calc ∑ a, ∑ b, ∑ c, f a b c = ∑ a, ∑ c, ∑ b, f a b c :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T}
  (d : FineCodeData X CR CL) (b : Bool)

/-- **The minimal projections of `𝒜` are of rank one on each class**: for a partition into classes of `s`
elements on which every `P_a` is supported with entries of modulus `1 / s`,
`(P_a)_{j i} (P_a)_{i k} = s⁻¹ (P_a)_{j k}` for `j`, `i`, `k` in one class. -/
theorem fineLabel_rankOne (classes : Setoid (fineWire d b)) (pos : 0 < fineCount d b)
    (size : ∀ x, (SymPlGH.Core.matrixAverageClass classes x).card = fineCount d b)
    (off : ∀ a j k, ¬ classes.r j k → fineLabel d b a j k = 0)
    (modulus : ∀ a j k, classes.r j k → ‖fineLabel d b a j k‖ = ((fineCount d b : ℕ) : ℝ)⁻¹)
    (a : Fin (fineCount d b)) (i j k : fineWire d b) (hji : classes.r j i) (hik : classes.r i k) :
    fineLabel d b a j i * fineLabel d b a i k = ((fineCount d b : ℕ) : ℂ)⁻¹ * fineLabel d b a j k := by
  classical
  set n : ℝ := ((fineCount d b : ℕ) : ℝ)
  have hn : 0 < n := Nat.cast_pos.mpr pos
  set P := fineLabel d b a
  have hjk : classes.r j k := classes.trans hji hik
  have nrm : ∀ u v, classes.r u v → Complex.normSq (P u v) = (n ^ 2)⁻¹ := by
    intro u v huv
    rw [Complex.normSq_eq_norm_sq, modulus a u v huv]
    ring
  set C := Finset.univ.filter (classes.r j)
  have hC : (C.card : ℝ) = n := by
    have h := size j
    unfold SymPlGH.Core.matrixAverageClass at h
    have h' : C.card = fineCount d b := by convert h
    rw [h']
  have idem : P j k = ∑ l ∈ C, P j l * P l k := by
    have h := congrFun (congrFun ((d.D b).codeAtom_mul a a) j) k
    rw [if_pos rfl, Matrix.mul_apply] at h
    change ∑ l, P j l * P l k = P j k at h
    rw [← h, ← Finset.sum_filter_add_sum_filter_not Finset.univ (classes.r j)]
    have : ∑ l ∈ Finset.univ.filter (fun l => ¬ classes.r j l), P j l * P l k = 0 :=
      Finset.sum_eq_zero fun l hl => by
        rw [show P j l = 0 from off a j l (Finset.mem_filter.mp hl).2, zero_mul]
    rw [this, add_zero]
  have hz : ∀ l ∈ C, Complex.normSq (P j l * P l k) = (n ^ 2)⁻¹ ^ 2 := by
    intro l hl
    have hjl : classes.r j l := (Finset.mem_filter.mp hl).2
    have hlk : classes.r l k := classes.trans (classes.symm hjl) hjk
    rw [Complex.normSq_mul, nrm j l hjl, nrm l k hlk]
    ring
  have h := eq_of_sum_normSq C n hn hC (fun l => P j l * P l k) (P j k) hz (nrm j k hjk) idem.symm i
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji⟩)
  change P j i * P i k = _ at h
  rw [h, div_eq_inv_mul]
  push_cast
  rfl

/-- **The pair sum on a class**: `(P_e)_{i j} Σ_c (P_c)_{j i} (P_c)_{i k} = (P_e)_{i j} [j = k] / s`. -/
theorem sum_fineLabel_pair (e : Fin (fineCount d b)) (i j k : fineWire d b) :
    fineLabel d b e i j * ∑ c, fineLabel d b c j i * fineLabel d b c i k =
      fineLabel d b e i j * (if j = k then ((fineCount d b : ℕ) : ℂ)⁻¹ else 0) := by
  obtain ⟨classes, pos, size, -, -, off, modulus, -⟩ := d.flatAtoms b
  have off' : ∀ a j k, ¬ classes.r j k → fineLabel d b a j k = 0 := off
  have mod' : ∀ a j k, classes.r j k → ‖fineLabel d b a j k‖ = ((fineCount d b : ℕ) : ℝ)⁻¹ := modulus
  by_cases hij : classes.r i j
  · by_cases hik : classes.r i k
    · have e1 : ∀ c, fineLabel d b c j i * fineLabel d b c i k =
          ((fineCount d b : ℕ) : ℂ)⁻¹ * fineLabel d b c j k :=
        fun c => fineLabel_rankOne d b classes pos size off' mod' c i j k (classes.symm hij) hik
      simp only [e1, ← Finset.mul_sum]
      have hsum : ∑ c, fineLabel d b c j k = if j = k then 1 else 0 := by
        have h := congrFun (congrFun (d.D b).codeAtom_sum j) k
        rw [Matrix.sum_apply] at h
        rw [show (∑ c, fineLabel d b c j k) = ∑ c, (d.D b).codeAtom c j k from rfl, h, Matrix.one_apply]
      rw [hsum]
      split_ifs <;> simp
    · have h0 : ∀ c, fineLabel d b c i k = 0 := fun c => off' c i k hik
      simp only [h0, mul_zero, Finset.sum_const_zero]
      split_ifs with hjk
      · subst hjk; exact absurd hij hik
      · simp
  · rw [show fineLabel d b e i j = 0 from off' e i j hij, zero_mul, zero_mul]

/-- **The shift of a letter respects the product of the label wire**:
`S_{c,e} (x ⊙ y) = Σ_{c'} (S_{c',e} x) ⊙ (S_{c,c'} y)`. -/
theorem labelShift_product (c e : Fin (fineCount d b)) (x y : fineWire d b → ℂ) :
    labelShift d b c e *ᵥ (fun j => x j * y j) =
      fun i => ∑ c', (labelShift d b c' e *ᵥ x) i * (labelShift d b c c' *ᵥ y) i := by
  funext i
  set s : ℂ := ((fineCount d b : ℕ) : ℂ)
  have hs : s ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos e).ne'
  simp only [labelShift, Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.hadamard_apply,
    Matrix.transpose_apply, smul_eq_mul]
  calc ∑ j, s * (fineLabel d b e i j * fineLabel d b c j i) * (x j * y j)
      = ∑ j, ∑ k, s * s * x j * y k * fineLabel d b c k i *
          (fineLabel d b e i j * (if j = k then s⁻¹ else 0)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_eq_single j (fun k _ hk => by simp [Ne.symm hk]) (by simp), if_pos rfl]
        field_simp
    _ = ∑ j, ∑ k, s * s * x j * y k * fineLabel d b c k i *
          (fineLabel d b e i j * ∑ c', fineLabel d b c' j i * fineLabel d b c' i k) := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        rw [sum_fineLabel_pair]
    _ = ∑ j : fineWire d b, ∑ k : fineWire d b, ∑ c' : Fin (fineCount d b),
          (s * (fineLabel d b e i j * fineLabel d b c' j i) * x j) *
            (s * (fineLabel d b c' i k * fineLabel d b c k i) * y k) := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun c' _ => by ring
    _ = _ := by
        rw [sum3_rot_labels]
        refine Finset.sum_congr rfl fun c' _ => ?_
        rw [Finset.sum_mul_sum]

end SymPlGH.Paper.Section15Steps
