module

public import SymPlGH.Problem.Odd.OddSweepCubeKernel
public import SymPlGH.Problem.Odd.OddSweepCharacterBasis

/-!
# The cube transfer in the paired character basis

The pair of restrictions gives one character of the position group.
The two labels of each state become the source and destination of
one term of a weighted permutation matrix.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped BigOperators Matrix ComplexConjugate Classical

section ProductCharacters

variable {B C : Type*} [AddCommGroup B] [AddCommGroup C]

/-- Pairs of additive characters of `B` and `C` correspond to additive characters of `B × C`. -/
def pairCharacterEquiv : (AddChar B ℂ × AddChar C ℂ) ≃ AddChar (B × C) ℂ where
  toFun p := p.1.compAddMonoidHom (AddMonoidHom.fst B C) +
    p.2.compAddMonoidHom (AddMonoidHom.snd B C)
  invFun χ := (χ.compAddMonoidHom (AddMonoidHom.inl B C), χ.compAddMonoidHom (AddMonoidHom.inr B C))
  left_inv p := by
    apply Prod.ext <;> apply AddChar.ext _ _ <;> intro a <;>
      simp [AddChar.add_apply, AddChar.compAddMonoidHom_apply]
  right_inv χ := by
    apply AddChar.ext _ _
    intro x
    change χ (x.1, 0) * χ (0, x.2) = χ x
    rw [← AddChar.map_add_eq_mul]
    congr 1
    exact Prod.ext (add_zero _) (zero_add _)

/-- The pair character equivalence evaluates a pair of characters as their pair character value. -/
@[simp] theorem pairCharacterEquiv_apply (χ : AddChar B ℂ × AddChar C ℂ) (x : B × C) :
    pairCharacterEquiv χ x = pairCharacterValue χ x := rfl

end ProductCharacters

private theorem normalizedCharacterMatrix_cross {S X : Type*} [Fintype S] [AddCommGroup X] [Fintype X]
    (labels : S ≃ AddChar X ℂ) (x y : X) (r s : S) :
    normalizedCharacterMatrix labels x r * conj (normalizedCharacterMatrix labels y s) =
      (Fintype.card S : ℂ)⁻¹ * (labels r x * conj (labels s y)) := by
  have read (z : X) (s : S) : normalizedCharacterMatrix labels z s =
      normalizedCharacterMatrix labels 0 s * labels s z := by
    simp only [normalizedCharacterMatrix, AddChar.map_zero_eq_one, mul_one]
  have same : normalizedCharacterMatrix labels 0 r = normalizedCharacterMatrix labels 0 s := by
    simp only [normalizedCharacterMatrix, AddChar.map_zero_eq_one]
  calc
    _ = (normalizedCharacterMatrix labels 0 s * conj (normalizedCharacterMatrix labels 0 s)) *
        (labels r x * conj (labels s y)) := by rw [read x r, read y s, same, map_mul]; ring
    _ = _ := by rw [normalizedCharacterMatrix_flat]

/-- Matrix multiplication in the normalized character basis reads
the weighted sum of destination characters against source characters. -/
theorem normalizedCharacterMatrix_weighted_sweep_entry {S X : Type*}
    [Fintype S] [DecidableEq S] [Fintype X] [AddCommGroup X] (labels : S ≃ AddChar X ℂ) (step : S → S)
    (weight : S → ℂ) (x y : X) :
    (normalizedCharacterMatrix labels * weightedSweepMatrix step weight *
      (normalizedCharacterMatrix labels)ᴴ) x y = (Fintype.card S : ℂ)⁻¹ *
        ∑ s, weight s * (labels (step s) x * conj (labels s y)) := by
  rw [Matrix.mul_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [mul_weightedSweepMatrix_apply]
  simp only [Matrix.conjTranspose_apply, Complex.star_def]
  rw [mul_comm _ (weight s), mul_assoc, normalizedCharacterMatrix_cross]
  ring

namespace SpectrumChart

variable {A I : Type*} [AddCommGroup A] [Fintype A] [Fintype I]
variable {spectrum : I ↪ AddChar A ℂ}

/-- The state labels give the full dual of the two-position chart. -/
def cubeCharacterLabels {side₁ side₂ : AddSubgroup A}
    (first : SpectrumChart spectrum (AddChar side₁ ℂ))
    (second : SpectrumChart spectrum (AddChar side₂ ℂ))
    (odd : Odd (Nat.card (AddChar A ℂ))) : I × I ≃ AddChar (side₁ × side₂) ℂ :=
  (first.inputLabelEquiv second (second.odd_card odd)).trans pairCharacterEquiv

/-- The cube character labels of a swept pair are the pair character of the output labels. -/
theorem cubeCharacterLabels_sweep {side₁ side₂ side₃ : AddSubgroup A}
    (first : SpectrumChart spectrum (AddChar side₁ ℂ))
    (second : SpectrumChart spectrum (AddChar side₂ ℂ))
    (third : SpectrumChart spectrum (AddChar side₃ ℂ))
    (odd : Odd (Nat.card (AddChar A ℂ))) (s : I × I) :
    first.cubeCharacterLabels second odd (first.sweep second third odd (first.odd_card odd)
      (second.odd_card odd) s) = pairCharacterEquiv (first.outputLabels second third odd s) := by
  change pairCharacterEquiv (first.inputLabelEquiv second (second.odd_card odd)
    ((first.inputLabelEquiv second (second.odd_card odd)).symm
      (first.outputLabelEquiv second third odd (first.odd_card odd) (second.odd_card odd) s))) = _
  rw [Equiv.apply_symm_apply]
  rfl

/-- The concrete kernel is the weighted sweep in its orthonormal
character basis, with the destination label on its first index. -/
theorem cubeKernel_eq_character_conjugation (side₁ side₂ side₃ : AddSubgroup A)
    (first : SpectrumChart spectrum (AddChar side₁ ℂ))
    (second : SpectrumChart spectrum (AddChar side₂ ℂ))
    (third : SpectrumChart spectrum (AddChar side₃ ℂ))
    (restrict₁ : ∀ ψ, first.read ψ = ψ.compAddMonoidHom side₁.subtype)
    (restrict₂ : ∀ ψ, second.read ψ = ψ.compAddMonoidHom side₂.subtype)
    (restrict₃ : ∀ ψ, third.read ψ = ψ.compAddMonoidHom side₃.subtype)
    (odd : Odd (Nat.card (AddChar A ℂ))) (phase : I → ℂ) :
    let Q := normalizedCharacterMatrix (first.cubeCharacterLabels second odd)
    let step := first.sweep second third odd (first.odd_card odd) (second.odd_card odd)
    (cubeKernel spectrum phase side₁ side₂ side₃ : Matrix (side₁ × side₂) (side₁ × side₂) ℂ) =
      Q * weightedSweepMatrix step (third.cubeSweepWeight odd phase) * Qᴴ := by
  let labels := first.cubeCharacterLabels second odd
  let step := first.sweep second third odd (first.odd_card odd) (second.odd_card odd)
  let weight := third.cubeSweepWeight odd phase
  apply Matrix.ext
  intro x y
  calc
    _ = (Fintype.card (I × I) : ℂ)⁻¹ * ∑ s : I × I,
        weight s * (pairCharacterValue (first.outputLabels second third odd s) x *
          conj (pairCharacterValue (first.inputLabels second s) y)) :=
      cubeKernel_eq_sum_labels side₁ side₂ side₃ first second third restrict₁ restrict₂ restrict₃ odd phase x y
    _ = (Fintype.card (I × I) : ℂ)⁻¹ * ∑ s : I × I,
        weight s * (labels (step s) x * conj (labels s y)) := by
      refine congrArg (fun t : ℂ => (Fintype.card (I × I) : ℂ)⁻¹ * t) ?_
      apply Finset.sum_congr rfl
      intro s _
      rw [show labels (step s) = pairCharacterEquiv (first.outputLabels second third odd s) from
        cubeCharacterLabels_sweep first second third odd s, pairCharacterEquiv_apply]
      rfl
    _ = (normalizedCharacterMatrix labels * weightedSweepMatrix step weight *
      (normalizedCharacterMatrix labels)ᴴ) x y :=
      (normalizedCharacterMatrix_weighted_sweep_entry labels step weight x y).symm
    _ = _ := rfl

end SpectrumChart
end SymPlGH.TwoSorted
