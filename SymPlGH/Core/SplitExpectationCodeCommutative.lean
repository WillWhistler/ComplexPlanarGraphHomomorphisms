module

public import SymPlGH.Core.SplitExpectationCodeAtoms

/-!
# Commutation on a multiplicity-one code

The occupied orthogonal atoms span the commutant channel range.
Any two fixed matrices therefore commute.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.SplitExpectationModel

open ChannelProjection (entries)
open scoped Classical Matrix

variable {I : Type} [Fintype I] [DecidableEq I]
  {E : Matrix (I × I) (I × I) ℂ} (D : SplitExpectationModel I E)

/-- Multiplicity one makes the ordinary code commutative. -/
theorem commute_of_codeFixed (one : ∀ a, D.multiplicity a = 1) (X Y : Matrix I I ℂ)
    (xFixed : D.commutantChannel *ᵥ entries X = entries X)
    (yFixed : D.commutantChannel *ᵥ entries Y = entries Y) :
    Commute X Y := by
  obtain ⟨c,hc⟩ := D.coefficients_of_code_fixed one X xFixed
  obtain ⟨f,hf⟩ := D.coefficients_of_code_fixed one Y yFixed
  rw [hc,hf]
  apply Commute.sum_left
  intro a _
  apply Commute.sum_right
  intro b _
  change (c a • D.codeAtom a) * (f b • D.codeAtom b) =
    (f b • D.codeAtom b) * (c a • D.codeAtom a)
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,D.codeAtom_mul]
  by_cases same : a = b
  · subst b
    simp [mul_comm]
  · simp [same,Ne.symm same]

end SymPlGH.SplitExpectationModel
