module

public import SymPlGH.FiniteType.Overlap

/-!
# Closing ratios (Lemma 7.8)

Let `f` and `g` be tensors with `w` indices in a finite set. The tensor `f₀ = f ⊗ ḡ` has its
`2w` indices in the order `1, …, w, w', …, 1'`; it is `pairDisk f g`, whose entry at `(a, b)` has
`a` on the forward word and `b` on the reflected one. The tensor `f_{j+1}` is obtained from `f_j`
by summing the adjacent pair `(w - j, (w - j)')`, which is `capLast`, and `f_w` is the number
`⟨g, f⟩`. The closing ratio of a tensor `h` with a pair of indices to be closed is
`ρ(h) = ‖cl h‖² / ‖h‖²` (`closingRatio`), and `closingRatios w f₀ j = ρ(f_j)` for `j < w`.

Lemma 7.8: for nonzero `f` and `g` the normalised squared overlap
`|⟨g, f⟩|² / (‖f‖² ‖g‖²)` is `0` or the product `ρ(f₀) ρ(f₁) ⋯ ρ(f_{w-1})`
(`overlap_eq_zero_or_prod_closingRatios`). In fact it equals the product in every case
(`overlap_eq_prod_closingRatios`): when some `f_j` is zero, the overlap and `ρ(f_j)` are both
zero, the quotient `0 / 0` being `0`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.FiniteType

open scoped ComplexConjugate BigOperators

section ClosingRatios

variable {C : Type*} [Fintype C]

/-- The **closing ratio** `ρ(h) = ‖cl h‖² / ‖h‖²` of a tensor with a pair of indices to be closed:
the closing sums the last forward index against the first reflected one. -/
def closingRatio {m : ℕ} (X : Disk C (m + 1)) : ℝ := diskNorm (capLast X) / diskNorm X

/-- The closing ratios `ρ(X), ρ(cl X), ρ(cl cl X), …` of the successive closings of a tensor on a
word of length `m`; for `X = f₀` the entry `j` is `ρ(f_j)`. -/
def closingRatios : (m : ℕ) → Disk C m → Fin m → ℝ
  | 0, _ => Fin.elim0
  | m + 1, X => Fin.cons (closingRatio X) (closingRatios m (capLast X))

theorem closingRatios_zero {m : ℕ} (X : Disk C (m + 1)) :
    closingRatios (m + 1) X 0 = closingRatio X := rfl

theorem closingRatios_succ {m : ℕ} (X : Disk C (m + 1)) (j : Fin m) :
    closingRatios (m + 1) X j.succ = closingRatios m (capLast X) j := by
  simp [closingRatios]

/-- After all closings, the squared value over the squared norm is the product of the closing
ratios, for every nonzero tensor. -/
theorem normSq_capAll_div_eq_prod :
    ∀ (m : ℕ) (X : Disk C m), diskNorm X ≠ 0 →
      Complex.normSq (capAll m X) / diskNorm X = ∏ j, closingRatios m X j
  | 0, X, hX => by
    rw [diskNorm_zero_length] at hX ⊢
    rw [div_self hX, Finset.univ_eq_empty, Finset.prod_empty]
  | m + 1, X, hX => by
    rw [Fin.prod_univ_succ, closingRatios_zero]
    simp only [closingRatios_succ]
    rw [capAll]
    by_cases hY : diskNorm (capLast X) = 0
    · rw [closingRatio, hY, zero_div, zero_mul, (diskNorm_eq_zero_iff _).mp hY, capAll_zero]
      simp
    · rw [← normSq_capAll_div_eq_prod m (capLast X) hY, closingRatio]
      field_simp

/-- **The normalised squared overlap is the product of the closing ratios.** For nonzero tensors
`f` and `g` with `w` indices, `|⟨g, f⟩|² / (‖f‖² ‖g‖²) = ρ(f₀) ρ(f₁) ⋯ ρ(f_{w-1})`. -/
theorem overlap_eq_prod_closingRatios {w : ℕ} (F G : (Fin w → C) → ℂ) (hF : F ≠ 0) (hG : G ≠ 0) :
    overlap F G = ∏ j, closingRatios w (pairDisk F G) j := by
  have hne : diskNorm (pairDisk F G) ≠ 0 := by
    rw [diskNorm_pairDisk]
    exact mul_ne_zero (fun h => hF ((sqNorm_eq_zero_iff F).mp h))
      (fun h => hG ((sqNorm_eq_zero_iff G).mp h))
  have h := normSq_capAll_div_eq_prod w (pairDisk F G) hne
  rwa [capAll_pairDisk, diskNorm_pairDisk] at h

/-- **Lemma 7.8 (closing ratios).** For nonzero tensors `f` and `g` with `w` indices, the number
`|⟨g, f⟩|² / (‖f‖² ‖g‖²)` is `0` or the product `ρ(f₀) ρ(f₁) ⋯ ρ(f_{w-1})` of `w` closing
ratios. -/
theorem overlap_eq_zero_or_prod_closingRatios {w : ℕ} (F G : (Fin w → C) → ℂ) (hF : F ≠ 0)
    (hG : G ≠ 0) :
    overlap F G = 0 ∨ overlap F G = ∏ j, closingRatios w (pairDisk F G) j :=
  Or.inr (overlap_eq_prod_closingRatios F G hF hG)

end ClosingRatios

end SymPlGH.FiniteType
