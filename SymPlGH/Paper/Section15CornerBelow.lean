module

public import SymPlGH.Evaluation.Odd.Fine.PassingComponentBelow
public import SymPlGH.Evaluation.Odd.Fine.OpenedUnit

@[expose] public section

attribute [local simp] Function.swap

/-!
# A minimal passing corner below passing projections

* `exists_cornerBelow`: below a nonzero projection passing a family of passages there is a corner `V'` of positive
  rank whose projection passes them and is minimal among the projections passing them;
* `exists_cornerBelow_two`: the same below the product of two passing projections, with `V' V'ᴴ` under each of
  them (in the application: the image of the old corner and the numbering).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure

/-! ### A minimal passing corner below passing projections -/

section Corner

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
  {laws : SpecialDaggerFrobeniusMatrix m η 1}
  {J : Type} {Y : J → Type} [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)]
  {c : ∀ j, Matrix (Y j × X) (X × Y j) ℂ}

/-- **A minimal passing corner below a passing projection**: below a nonzero projection `e` of the reference passing
the passages `c j` there is a corner `V'` of positive rank, with `V' V'ᴴ e = V' V'ᴴ`, whose projection passes the
`c j`, below which every passing projection is `0` or `V' V'ᴴ`. -/
theorem exists_cornerBelow (cu' : ∀ j, c j * (c j)ᴴ = 1) {e : Matrix X X ℂ} (he : PassingProj m η laws c e)
    (he0 : e ≠ 0) :
    ∃ (r' : ℕ) (V' : Matrix X (Fin r') ℂ) (hV' : CornerData (regularAlg m laws) V')
      (_ : V' * V'ᴴ ∈ regularAlg m laws),
      0 < (cornerRefFrobenius hV').k ∧ V' * V'ᴴ * e = V' * V'ᴴ ∧ PassingProj m η laws c (V' * V'ᴴ) ∧
      ∀ z, PassingProj m η laws c z → z * (V' * V'ᴴ) = V' * V'ᴴ ∨ z * (V' * V'ᴴ) = 0 := by
  obtain ⟨z, hz, hz0, hze, hmin⟩ := exists_passingComponent_le cu' he he0
  obtain ⟨r', V', hV', hVz⟩ := exists_cornerData hz.idem hz.adj hz.central
  have hp' : V' * V'ᴴ ∈ regularAlg m laws := hVz ▸ hz.mem
  have hne : V' * V'ᴴ ≠ 0 := hVz ▸ hz0
  refine ⟨r', V', hV', hp', ?_, hVz ▸ hze, hVz ▸ hz, fun q hq => hVz ▸ hmin q hq⟩
  rw [cornerRefFrobenius_k (laws := laws) (hp := hp')]
  rcases Nat.eq_zero_or_pos r' with hr | hr
  · subst hr
    exact absurd (by ext i j; simp [Matrix.mul_apply]) hne
  · exact hr

/-- **A minimal passing corner under two passing projections**: if `e₁ e₂ ≠ 0` for two projections passing the
`c j`, there is a minimal passing corner `V'` of positive rank with `V' V'ᴴ` under `e₁` and under `e₂`. -/
theorem exists_cornerBelow_two (cu' : ∀ j, c j * (c j)ᴴ = 1) {e₁ e₂ : Matrix X X ℂ}
    (h₁ : PassingProj m η laws c e₁) (h₂ : PassingProj m η laws c e₂) (h0 : e₁ * e₂ ≠ 0) :
    ∃ (r' : ℕ) (V' : Matrix X (Fin r') ℂ) (hV' : CornerData (regularAlg m laws) V')
      (_ : V' * V'ᴴ ∈ regularAlg m laws),
      0 < (cornerRefFrobenius hV').k ∧ V' * V'ᴴ * e₁ = V' * V'ᴴ ∧ V' * V'ᴴ * e₂ = V' * V'ᴴ ∧
      PassingProj m η laws c (V' * V'ᴴ) ∧
      ∀ z, PassingProj m η laws c z → z * (V' * V'ᴴ) = V' * V'ᴴ ∨ z * (V' * V'ᴴ) = 0 := by
  obtain ⟨r', V', hV', hp', hk, hle, hpass, hmin⟩ := exists_cornerBelow cu' (h₁.mul cu' h₂) h0
  have c21 : e₂ * e₁ = e₁ * e₂ := (h₂.central e₁ h₁.mem)
  refine ⟨r', V', hV', hp', hk, ?_, ?_, hpass, hmin⟩
  · calc V' * V'ᴴ * e₁ = V' * V'ᴴ * (e₁ * e₂) * e₁ := by rw [hle]
      _ = V' * V'ᴴ * (e₁ * (e₂ * e₁)) := by simp only [Matrix.mul_assoc]
      _ = V' * V'ᴴ * (e₁ * e₂) := by rw [c21, ← Matrix.mul_assoc e₁, h₁.idem]
      _ = V' * V'ᴴ := hle
  · calc V' * V'ᴴ * e₂ = V' * V'ᴴ * (e₁ * e₂) * e₂ := by rw [hle]
      _ = V' * V'ᴴ * (e₁ * e₂) := by rw [Matrix.mul_assoc, Matrix.mul_assoc e₁, h₂.idem]
      _ = V' * V'ᴴ := hle

end Corner

end SymPlGH.Paper.Section15
