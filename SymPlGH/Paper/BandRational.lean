module

public import SymPlGH.Hardness.Ordinary.MomentBandAssembly

/-!
# The band over the bits has rational entries (Lemma 36.1(a))

The band over the bits (`bandChannel`) is read from its four-index tensor (`bandTensor`,
`bandChannel_eq_kernel`). In chart labels the tensor is `2^{-e} h^{-2}` times
`Σ_j U_g(k, j) conj U_g(k', j) conj U_g(k₁, j) U_g(k₂, j)` on its support, and the summand is a
character of the group law `*_g` in `j`, whose sum over the group is `h` or `0`
(`sum_character_eq`). Hence every entry of the tensor is rational (`bandTensor_rational`), and the
band of a real matrix is real (`bandChannel_ofReal`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Band

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Ordinary.Chart SymPlGH.Hardness.Ordinary.Moments
open scoped BigOperators ComplexConjugate Matrix

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}
  (C : SeparatedChart P L X)

/-- Translation by a fixed element is a bijection of the group law `*_i`. -/
theorem mul_bijective (i k : Fin C.h) : Function.Bijective (C.mul i k) := by
  refine Finite.injective_iff_bijective.mp fun j j' h => ?_
  obtain ⟨k', hk'⟩ := C.mul_inv i k
  have left : ∀ j, C.mul i k' (C.mul i k j) = j := by
    intro j
    rw [← C.mul_assoc, C.mul_comm i k' k, hk', C.mul_comm, C.mul_one]
  rw [← left j, h, left]

/-- **The sum of a character over the group is `h` or `0`.** -/
theorem sum_character_eq (i : Fin C.h) (χ : Fin C.h → ℂ)
    (hmul : ∀ j k, χ (C.mul i j k) = χ j * χ k) :
    ∑ j, χ j = 0 ∨ ∑ j, χ j = C.h := by
  by_cases hall : ∀ k, χ k = 1
  · right
    simp [hall]
  · left
    push Not at hall
    obtain ⟨k, hk⟩ := hall
    have hre : ∑ j, χ j = ∑ j, χ (C.mul i k j) :=
      (Equiv.sum_comp (Equiv.ofBijective _ (mul_bijective C i k)) χ).symm
    simp only [hmul, ← Finset.mul_sum] at hre
    have : (1 - χ k) * ∑ j, χ j = 0 := by linear_combination hre
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr (Ne.symm hk))

/-- The character `j ↦ U_i(k, j) conj U_i(k', j) conj U_i(c, j) U_i(c', j)` sums to `h` or `0`. -/
theorem sum_fourChar (i k k' c c' : Fin C.h) :
    (∑ j, C.U i k j * conj (C.U i k' j) * conj (C.U i c j) * C.U i c' j = 0) ∨
      ∑ j, C.U i k j * conj (C.U i k' j) * conj (C.U i c j) * C.U i c' j = C.h :=
  sum_character_eq C i _ fun j l => by
    simp only [C.U_mul, map_mul]
    ring

/-- The character sum is a rational number. -/
theorem sum_fourChar_rat (i k k' c c' : Fin C.h) :
    ∃ r : ℚ, ∑ j, C.U i k j * conj (C.U i k' j) * conj (C.U i c j) * C.U i c' j = r := by
  rcases sum_fourChar C i k k' c c' with h | h
  · exact ⟨0, by rw [h]; simp⟩
  · exact ⟨C.h, by rw [h]; simp⟩

/-- **The band over the bits has rational entries**: every entry of the four-index tensor of the
band is a rational number. -/
theorem bandTensor_rational (u v w z : Fin L.order) : ∃ r : ℚ, bandTensor C u v w z = r := by
  obtain ⟨⟨iu, pu, xu, au⟩, rfl⟩ : ∃ l, C.label.symm l = u := ⟨C.label u, by simp⟩
  obtain ⟨⟨iv, pv, xv, av⟩, rfl⟩ : ∃ l, C.label.symm l = v := ⟨C.label v, by simp⟩
  obtain ⟨⟨iw, pw, xw, aw⟩, rfl⟩ : ∃ l, C.label.symm l = w := ⟨C.label w, by simp⟩
  obtain ⟨⟨iz, pz, xz, az⟩, rfl⟩ : ∃ l, C.label.symm l = z := ⟨C.label z, by simp⟩
  have key := bandTensor_colour C iu pu xu au iv pv xv av iw pw xw aw iz pz xz az
  simp only [colour] at key
  rw [key]
  split_ifs
  · have hpos : (0 : ℝ) < C.h := by have := C.two_le_h; exact_mod_cast (by omega : 0 < C.h)
    have hsq : ((Real.sqrt C.h : ℝ) : ℂ) * (Real.sqrt C.h : ℂ) = C.h := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le]; simp
    have hne : ((Real.sqrt C.h : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
    have e : ∀ l, curVec C iu l au * conj (curVec C iu l av) * conj (curVec C iu l aw) *
        curVec C iu l az = (C.U iu au l * conj (C.U iu av l) * conj (C.U iu aw l) * C.U iu az l) /
          ((C.h : ℂ) ^ 2) := by
      intro l
      simp only [curVec, map_div₀, Complex.conj_ofReal]
      rw [← hsq]; field_simp
    simp only [e, ← Finset.sum_div]
    obtain ⟨r, hr⟩ := sum_fourChar_rat C iu au av aw az
    refine ⟨((2 : ℚ) ^ C.e)⁻¹ * (r / (C.h : ℚ) ^ 2), ?_⟩
    rw [hr]
    push_cast
    ring
  · exact ⟨0, by simp⟩

/-- **The band of a real matrix is real.** -/
theorem bandChannel_ofReal (Y : Matrix (Fin L.order) (Fin L.order) ℝ) (u v : Fin L.order) :
    bandChannel C (Y.map Complex.ofRealHom) u v =
      ((bandChannel C (Y.map Complex.ofRealHom) u v).re : ℂ) := by
  refine (Complex.conj_eq_iff_re.mp ?_).symm
  rw [bandChannel_eq_kernel, map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  obtain ⟨r, hr⟩ := bandTensor_rational C u v w z
  simp only [map_mul, hr, map_ratCast, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Complex.conj_ofReal]

end SymPlGH.Paper.Band
