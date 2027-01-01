module

public import SymPlGH.Problem.Odd.OddStarSliceNorms
public import SymPlGH.Problem.StarCubeMixedValue
public import SymPlGH.Problem.Odd.OddSweepCubeKernel

/-!
# Support localization of a bent Fourier star

The exact Fourier values on a cube already spend the entire
squared norm of each star slice. Nonnegativity then forces
zero entries outside the corresponding side.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped BigOperators Classical

private theorem eq_zero_of_full_slice_norm {V J : Type*} [Fintype V] [Fintype J]
    (row : J ↪ V) (f : V → ℂ) (total : (∑ v, ‖f v‖ ^ 2) = 1)
    (inside : (∑ j, ‖f (row j)‖ ^ 2) = 1) (v : V) (outside : v ∉ Set.range row) : f v = 0 := by
  let selected := Finset.univ.map row
  have missing : v ∉ selected := by
    intro hit
    obtain ⟨j, _, eq⟩ := Finset.mem_map.mp hit
    exact outside ⟨j, eq⟩
  have selectedNorm : (∑ j ∈ selected, ‖f j‖ ^ 2) = 1 := by
    simpa only [selected, Finset.sum_map] using inside
  have bound : (∑ j ∈ insert v selected, ‖f j‖ ^ 2) ≤ ∑ j, ‖f j‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => sq_nonneg ‖f j‖)
  rw [Finset.sum_insert missing, selectedNorm, total] at bound
  have zero : ‖f v‖ = 0 := by nlinarith [norm_nonneg (f v)]
  exact norm_eq_zero.mp zero

variable {A I : Type*} [AddCommGroup A] [Fintype A] [Fintype I]
variable {spectrum : I ↪ AddChar A ℂ}
variable {side₁ side₂ side₃ : AddSubgroup A}

/-- The three exact side values and bentness supply the full
star support restrictions of the physical cube. -/
theorem cubeStarSupport_of_bent_fourier {q : ℕ}
    (H : Matrix (Fin q) (Fin q) ℂ) (hadamard : H.IsHadamard) (period : ℕ) (odd : Odd period)
    (torsion : ∀ i j, H i j ^ period = 1)
    (row₁ : side₁ ↪ Fin q) (row₂ : side₂ ↪ Fin q) (row₃ : side₃ ↪ Fin q) (phase : I → ℂ)
    (values : ∀ a b c, universalStar H (row₁ a) (row₂ b) (row₃ c) =
      spectrumAverage spectrum phase (2 • b.val - a.val - c.val))
    (bent : ∀ u, ‖spectrumSum spectrum phase u‖ ^ 2 = (Fintype.card I : ℝ))
    (first : SpectrumChart spectrum (AddChar side₁ ℂ))
    (second : SpectrumChart spectrum (AddChar side₂ ℂ))
    (third : SpectrumChart spectrum (AddChar side₃ ℂ)) :
    StarCube.CubeStarSupport (universalStar H) row₁ row₂ row₃ := by
  let _ : Nonempty I := ⟨first.coords.symm 0⟩
  have positive : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos (α := I)
  have card₁ : Fintype.card side₁ = Fintype.card I := ((Fintype.card_congr first.coords).trans AddChar.card_eq).symm
  have card₂ : Fintype.card side₂ = Fintype.card I := ((Fintype.card_congr second.coords).trans AddChar.card_eq).symm
  have card₃ : Fintype.card side₃ = Fintype.card I := ((Fintype.card_congr third.coords).trans AddChar.card_eq).symm
  have average (u : A) : ‖spectrumAverage spectrum phase u‖ ^ 2 = (Fintype.card I : ℝ)⁻¹ := by
    rw [spectrumAverage, norm_div, Complex.norm_natCast, div_pow, bent]
    field_simp [positive.ne']
  have normAt (a : side₁) (b : side₂) (c : side₃) :
      ‖universalStar H (row₁ a) (row₂ b) (row₃ c)‖ ^ 2 = (Fintype.card I : ℝ)⁻¹ := by
    rw [values, average]
  have firstTotal (b c : Fin q) : (∑ a, ‖universalStar H a b c‖ ^ 2) = 1 := by
    simp only [universalStar_swap_outer H _ b c]
    exact sum_norm_sq_universalStar_last H hadamard period odd.pos torsion c b
  constructor
  · intro u b c
    apply eq_zero_of_full_slice_norm row₁ (fun a => universalStar H a (row₂ b) (row₃ c))
      (firstTotal _ _) _ u
    simp only [normAt, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card₁, mul_inv_cancel₀ positive.ne']
  · intro a v c
    apply eq_zero_of_full_slice_norm row₂ (fun b => universalStar H (row₁ a) b (row₃ c))
      (sum_norm_sq_universalStar_middle H hadamard period odd torsion _ _) _ v
    simp only [normAt, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card₂, mul_inv_cancel₀ positive.ne']
  · intro a b z
    apply eq_zero_of_full_slice_norm row₃ (fun c => universalStar H (row₁ a) (row₂ b) c)
      (sum_norm_sq_universalStar_last H hadamard period odd.pos torsion _ _) _ z
    simp only [normAt, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card₃, mul_inv_cancel₀ positive.ne']

end SymPlGH.TwoSorted
