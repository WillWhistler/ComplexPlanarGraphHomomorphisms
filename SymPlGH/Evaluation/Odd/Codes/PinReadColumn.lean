module

public import SymPlGH.Evaluation.Odd.Codes.PinReadAction

/-!
# A column fixed by the projection, read through a pin reading (Lemma 15.17)

Lemma 15.17 (the centre point acts on the pair word by the host product), Lemma 15.17 (the turned
action `κ = ρ c`).

For a map `G = G' (E beside the letter)` read at the pins, `E` pin-diagonal, and a column `χ` fixed by `E` at the pins,
the combination of the actions `A_(t, v) = a G((t, ·), (t, (v, ·)))` with the coefficients `χ(t, v)` at a pin `t` is
`a` times the combination of the blocks of `G'` with the same coefficients (`pinReadAct_column`): the projection
drops out on its range.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix

variable {P Wo Zi H Wi Vk O I : Type} [Fintype P] [DecidableEq P] [Fintype Zi] [Fintype H] [Fintype Wi]
  [DecidableEq Wi] [Fintype Vk]

/-- **A column fixed by the projection, read through a pin reading** (Lemma 15.17): for `G = G' (E beside the letter)`,
`E` pin-diagonal and `Σ_h E((t, h), (t, kp v)) χ(t, v)` summed over `v` reproducing `χ` at `h`,
`Σ_v χ(t, v) A_(t, v) = a Σ_v χ(t, v) G'((t, ·), (t, (kp v, ·)))`. -/
theorem pinReadAct_column (a : ℂ) {G G' : Matrix (P × Wo) (P × Zi) ℂ} {E : Matrix (P × H) (P × H) ℂ}
    (ap : Zi ≃ H × Wi) (kp : Vk ≃ H) (eo : O ≃ Wo) (ei : I ≃ Wi)
    (hEd : ∀ p p' h h', p ≠ p' → E (p, h) (p', h') = 0) (hG : G = G' * besideLetter E ap)
    (t : P) (χ : Vk → ℂ) (hχ : ∀ h, ∑ v, E (t, h) (t, kp v) * χ v = χ (kp.symm h)) :
    ∑ v, χ v • pinReadAct a G ap kp eo ei (t, v) =
      a • ∑ v, χ v • (Matrix.of fun y' y => G' (t, eo y') (t, ap.symm (kp v, ei y)) : Matrix O I ℂ) := by
  ext y' y
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, pinReadAct, Matrix.of_apply, Finset.mul_sum]
  have hGe : ∀ v, G (t, eo y') (t, ap.symm (kp v, ei y)) =
      ∑ h, G' (t, eo y') (t, ap.symm (h, ei y)) * E (t, h) (t, kp v) := by
    intro v
    rw [hG, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single t]
    · rw [← Equiv.sum_comp ap.symm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [Finset.sum_eq_single (ei y)]
      · simp [besideLetter]
      · intro w _ hw
        simp [besideLetter, hw]
      · intro hn; exact absurd (Finset.mem_univ _) hn
    · intro p _ hp
      refine Finset.sum_eq_zero fun z _ => ?_
      simp only [besideLetter, Matrix.of_apply, hEd p t _ _ hp, zero_mul, mul_zero]
    · intro hn; exact absurd (Finset.mem_univ _) hn
  simp only [hGe, Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [← Equiv.sum_comp kp.symm]
  refine Finset.sum_congr rfl fun h _ => ?_
  have e := hχ h
  calc ∑ v, χ v * (a * (G' (t, eo y') (t, ap.symm (h, ei y)) * E (t, h) (t, kp v)))
      = a * G' (t, eo y') (t, ap.symm (h, ei y)) * ∑ v, E (t, h) (t, kp v) * χ v := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by ring
    _ = χ (kp.symm h) * (a * G' (t, eo y') (t, ap.symm (kp (kp.symm h), ei y))) := by
        rw [e, Equiv.apply_symm_apply]; ring
    _ = _ := by ring

end SymPlGH.Evaluation.Odd.Codes
