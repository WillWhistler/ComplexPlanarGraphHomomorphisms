module

public import SymPlGH.Problem.Odd.OddSweepCubeBasis
public import SymPlGH.Problem.Odd.OddSweepTrace

/-!
# Translated cube phases and their squared-transfer trace

Evaluating the Fourier labels at a physical position translates
all spectrum phases by the same ambient coordinate. The trace then
keeps only the states fixed by the sweep when the returns are odd.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.SpectrumChart

open scoped BigOperators Matrix ComplexConjugate Classical

variable {A I : Type*} [AddCommGroup A] [Fintype A] [Fintype I]
variable {spectrum : I ↪ AddChar A ℂ}
variable {side₁ side₂ side₃ : AddSubgroup A}

/-- The translation of the Fourier phases at a prism position. -/
def cubePositionPhases (spectrum : I ↪ AddChar A ℂ) (phase : I → ℂ)
    (x : side₁ × side₂) (i : I) : ℂ :=
  phase i * spectrum i (2 • x.2.val - x.1.val)

private theorem cubeCharacterLabels_difference
    (first : SpectrumChart spectrum (AddChar side₁ ℂ))
    (second : SpectrumChart spectrum (AddChar side₂ ℂ))
    (third : SpectrumChart spectrum (AddChar side₃ ℂ))
    (restrict₁ : ∀ ψ, first.read ψ = ψ.compAddMonoidHom side₁.subtype)
    (restrict₂ : ∀ ψ, second.read ψ = ψ.compAddMonoidHom side₂.subtype)
    (odd : Odd (Nat.card (AddChar A ℂ))) (x : side₁ × side₂) (s : I × I) :
    let labels := first.cubeCharacterLabels second odd
    let step := first.sweep second third odd (first.odd_card odd) (second.odd_card odd)
    (labels (step s) - labels s) x = third.sweepDefect odd s (2 • x.2.val - x.1.val) := by
  dsimp only
  let δ := third.sweepDefect odd s
  let out := first.outputLabels second third odd s
  let inp := first.inputLabels second s
  rw [cubeCharacterLabels_sweep]
  change (pairCharacterEquiv out - pairCharacterEquiv inp) x = _
  have subtract : (pairCharacterEquiv out - pairCharacterEquiv inp) x = pairCharacterValue (out - inp) x := by
    simp only [AddChar.sub_apply, AddChar.map_neg_eq_conj, pairCharacterEquiv_apply, pairCharacterValue,
      Prod.fst_sub, Prod.snd_sub, map_mul]
    ring
  rw [subtract, show out - inp = (-first.read δ, (2 : ℕ) • second.read δ) from
    first.labels_change_by_defect second third odd s]
  simp only [pairCharacterValue, AddChar.neg_apply, AddChar.map_neg_eq_conj, AddChar.nsmul_apply,
    restrict₁, restrict₂, AddChar.compAddMonoidHom_apply, AddSubgroup.coe_subtype,
    sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_nsmul_eq_pow, mul_comm]
  rfl

omit [Fintype I] in
private theorem cubeSweepWeight_position_eq_mul_defect
    (third : SpectrumChart spectrum (AddChar side₃ ℂ))
    (odd : Odd (Nat.card (AddChar A ℂ))) (phase : I → ℂ) (x : side₁ × side₂) (s : I × I) :
    third.cubeSweepWeight odd (cubePositionPhases spectrum phase x) s =
      third.cubeSweepWeight odd phase s * third.sweepDefect odd s (2 • x.2.val - x.1.val) := by
  simp only [cubeSweepWeight, cubePositionPhases, sweepDefect, AddChar.sub_apply, AddChar.add_apply,
    AddChar.nsmul_apply, AddChar.map_neg_eq_conj, map_mul]
  ring

/-- Each position in the physical cube reads the sweep with the
spectrum phases translated by that position. -/
theorem cubeKernel_square_diagonal_eq_sweepDiagonal
    (first : SpectrumChart spectrum (AddChar side₁ ℂ))
    (second : SpectrumChart spectrum (AddChar side₂ ℂ))
    (third : SpectrumChart spectrum (AddChar side₃ ℂ))
    (restrict₁ : ∀ ψ, first.read ψ = ψ.compAddMonoidHom side₁.subtype)
    (restrict₂ : ∀ ψ, second.read ψ = ψ.compAddMonoidHom side₂.subtype)
    (restrict₃ : ∀ ψ, third.read ψ = ψ.compAddMonoidHom side₃.subtype)
    (odd : Odd (Nat.card (AddChar A ℂ))) (phase : I → ℂ) (x : side₁ × side₂) :
    let step := first.sweep second third odd (first.odd_card odd) (second.odd_card odd)
    ((cubeKernel spectrum phase side₁ side₂ side₃ : Matrix (side₁ × side₂) (side₁ × side₂) ℂ) ^ 2) x x =
      sweepDiagonal step (third.cubeSweepWeight odd (cubePositionPhases spectrum phase x)) := by
  let _ : Nonempty I := ⟨first.coords.symm 0⟩
  let labels := first.cubeCharacterLabels second odd
  let step := first.sweep second third odd (first.odd_card odd) (second.odd_card odd)
  have translated (y : side₁ × side₂) (s : I × I) :
      third.cubeSweepWeight odd (cubePositionPhases spectrum phase y) s =
        (Fintype.card (I × I) : ℂ) *
          (normalizedCharacterMatrix labels y (step s) * conj (normalizedCharacterMatrix labels y s) *
            third.cubeSweepWeight odd phase s) := by
    rw [cubeSweepWeight_position_eq_mul_defect, ← cubeCharacterLabels_difference first second third
      restrict₁ restrict₂ odd y s, normalizedCharacterMatrix_phase labels step]
    exact mul_comm _ _
  have value := square_diagonal_eq_sweepDiagonal _ (normalizedCharacterMatrix labels) step
    (third.cubeSweepWeight odd phase) (fun y => third.cubeSweepWeight odd (cubePositionPhases spectrum phase y))
    (normalizedCharacterMatrix_conjTranspose_mul labels) (normalizedCharacterMatrix_flat labels)
    (cubeKernel_eq_character_conjugation side₁ side₂ side₃ first second third restrict₁ restrict₂ restrict₃ odd phase)
    translated x
  simpa only [pow_two] using value

/-- The trace of the squared cube transfer is the sum of the squared
weights at its fixed states. -/
theorem sum_cubeSweepDiagonal_eq_fixed_weights
    (first : SpectrumChart spectrum (AddChar side₁ ℂ))
    (second : SpectrumChart spectrum (AddChar side₂ ℂ))
    (third : SpectrumChart spectrum (AddChar side₃ ℂ))
    (restrict₁ : ∀ ψ, first.read ψ = ψ.compAddMonoidHom side₁.subtype)
    (restrict₂ : ∀ ψ, second.read ψ = ψ.compAddMonoidHom side₂.subtype)
    (odd : Odd (Nat.card (AddChar A ℂ))) (phase : I → ℂ)
    (returns : ∀ t, ∃ k : ℕ, ((first.sweep second third odd (first.odd_card odd)
      (second.odd_card odd))^[2 * k + 1]) t = t) :
    let step := first.sweep second third odd (first.odd_card odd) (second.odd_card odd)
    (∑ x : side₁ × side₂, sweepDiagonal step (third.cubeSweepWeight odd (cubePositionPhases spectrum phase x))) =
      ∑ t : I × I, if step t = t then third.cubeSweepWeight odd phase t ^ 2 else 0 := by
  let _ : Nonempty I := ⟨first.coords.symm 0⟩
  let labels := first.cubeCharacterLabels second odd
  let step := first.sweep second third odd (first.odd_card odd) (second.odd_card odd)
  let base := third.cubeSweepWeight odd phase
  let positions (x : side₁ × side₂) := third.cubeSweepWeight odd (cubePositionPhases spectrum phase x)
  let χ (s : I × I) : AddChar (side₁ × side₂) ℂ := labels (step (step s)) - labels s
  have factor (x : side₁ × side₂) (t : I × I) :
      positions x t * positions x (step t) = (base t * base (step t)) * χ t x := by
    simp only [positions, cubeSweepWeight_position_eq_mul_defect, χ, base]
    rw [← cubeCharacterLabels_difference first second third restrict₁ restrict₂ odd x t,
      ← cubeCharacterLabels_difference first second third restrict₁ restrict₂ odd x (step t)]
    change base t * (labels (step t) - labels t) x *
      (base (step t) * (labels (step (step t)) - labels (step t)) x) = _
    have sum : labels (step t) - labels t + (labels (step (step t)) - labels (step t)) =
        labels (step (step t)) - labels t := by abel
    rw [← sum, AddChar.add_apply]
    ring
  have orthogonal (t : I × I) : (∑ x : side₁ × side₂, χ t x) =
      if step (step t) = t then (Fintype.card (I × I) : ℂ) else 0 := by
    rw [AddChar.sum_eq_ite]
    have card : Fintype.card (side₁ × side₂) = Fintype.card (I × I) :=
      AddChar.card_eq.symm.trans (Fintype.card_congr labels).symm
    have fixed : χ t = 0 ↔ step (step t) = t := by
      dsimp only [χ]
      rw [sub_eq_zero, labels.injective.eq_iff]
    by_cases h : step (step t) = t
    · rw [ite_eq_left (fixed.mpr h), ite_eq_left h, card]
    · have live : χ t ≠ 0 := fun zero => h (fixed.mp zero)
      rw [ite_eq_right live, ite_eq_right h]
  have value := sum_sweepDiagonal_eq_fixedPhases step returns positions base (fun s x => χ s x)
    factor (fun t => by
      rw [orthogonal]
      by_cases h : step (step t) = t <;> simp only [h, ite_true, ite_false])
  dsimp only
  rw [show (∑ x : side₁ × side₂, sweepDiagonal step (third.cubeSweepWeight odd
    (cubePositionPhases spectrum phase x))) = _ from value]
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : first.sweep second third odd (first.odd_card odd) (second.odd_card odd) t = t <;>
    simp only [step, h, ite_true, ite_false, base]

end SymPlGH.TwoSorted.SpectrumChart
