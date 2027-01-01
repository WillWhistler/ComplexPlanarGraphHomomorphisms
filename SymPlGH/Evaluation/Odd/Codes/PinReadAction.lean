module

public import SymPlGH.Evaluation.Odd.Codes.OpenedLeftAction

/-!
# The action of the coordinates of an opened word read from a pin-diagonal map (Lemma 15.17)

Lemma 15.17 (the centre point acts on the pair word by the host product), Lemma 15.17 (the
turned action `κ = ρ c`).

A pin-diagonal matrix `G` on `P × W_out` and `P × Z_in`, with `Z_in` split as `H × W_in`, is read as an action of the
coordinates `(p, v)` (`v` a coordinate of `H` through `kp`) on the letter: `A_(p, v)(y', y) = a G((p, y'), (p, (v, y)))`
(`pinReadAct`). When `G` is fixed by a pin-diagonal projection `E` of `H` beside the identity of the letter, the range
`E` read on the coordinates fixes the action (`pinReadAct_range`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix

variable {P Wo Zi H Wi Vk O I : Type} [Fintype P] [DecidableEq P] [Fintype Zi] [Fintype H] [Fintype Wi]
  [DecidableEq Wi] [Fintype Vk]

/-- **The action of the coordinates read from a pin-diagonal map**: `A_(p, v)(y', y) = a G((p, y'), (p, (v, y)))`. -/
def pinReadAct (a : ℂ) (G : Matrix (P × Wo) (P × Zi) ℂ) (ap : Zi ≃ H × Wi) (kp : Vk ≃ H) (eo : O ≃ Wo)
    (ei : I ≃ Wi) (x : P × Vk) : Matrix O I ℂ :=
  fun y' y => a * G (x.1, eo y') (x.1, ap.symm (kp x.2, ei y))

/-- The projection `E` of `H` beside the identity of the letter, on `P × Zi`. -/
def besideLetter (E : Matrix (P × H) (P × H) ℂ) (ap : Zi ≃ H × Wi) : Matrix (P × Zi) (P × Zi) ℂ :=
  Matrix.of fun m n => E (m.1, (ap m.2).1) (n.1, (ap n.2).1) * if (ap m.2).2 = (ap n.2).2 then 1 else 0

omit [DecidableEq P] in
/-- **The range fixes the action read from a map fixed by it**: for `G` pin-diagonal and fixed by `E` beside the
letter, `Σ_w E(w, v) A_w = A_v`, with `E` read on the coordinates through `kp`. -/
theorem pinReadAct_range (a : ℂ) {G : Matrix (P × Wo) (P × Zi) ℂ} {E : Matrix (P × H) (P × H) ℂ}
    (ap : Zi ≃ H × Wi) (kp : Vk ≃ H) (eo : O ≃ Wo) (ei : I ≃ Wi)
    (hGd : ∀ p p' o z, p ≠ p' → G (p, o) (p', z) = 0) (hEd : ∀ p p' h h', p ≠ p' → E (p, h) (p', h') = 0)
    (hG : G = G * besideLetter E ap) (v : P × Vk) :
    ∑ w : P × Vk, E (w.1, kp w.2) (v.1, kp v.2) • pinReadAct a G ap kp eo ei w = pinReadAct a G ap kp eo ei v := by
  obtain ⟨t, v₀⟩ := v
  ext y' y
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, pinReadAct]
  -- the right side through the fixed form
  have hr : G (t, eo y') (t, ap.symm (kp v₀, ei y)) =
      ∑ h, G (t, eo y') (t, ap.symm (h, ei y)) * E (t, h) (t, kp v₀) := by
    conv_lhs => rw [hG]
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single t]
    · rw [← Equiv.sum_comp ap.symm, Fintype.sum_prod_type]
      refine (Finset.sum_congr rfl fun h _ => ?_)
      rw [Finset.sum_eq_single (ei y)]
      · simp [besideLetter]
      · intro w _ hw
        simp [besideLetter, hw]
      · intro hn; exact absurd (Finset.mem_univ _) hn
    · intro p _ hp
      exact Finset.sum_eq_zero fun z _ => by rw [hGd t p _ _ (Ne.symm hp), zero_mul]
    · intro hn; exact absurd (Finset.mem_univ _) hn
  rw [hr, Fintype.sum_prod_type, Finset.sum_eq_single t]
  · rw [Finset.mul_sum, ← Equiv.sum_comp kp.symm]
    refine Finset.sum_congr rfl fun h _ => ?_
    simp only [Equiv.apply_symm_apply]
    ring
  · intro p _ hp
    exact Finset.sum_eq_zero fun w _ => by rw [hEd p t _ _ hp, zero_mul]
  · intro hn; exact absurd (Finset.mem_univ _) hn

end SymPlGH.Evaluation.Odd.Codes
