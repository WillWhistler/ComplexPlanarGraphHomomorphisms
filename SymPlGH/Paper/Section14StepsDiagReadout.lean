module

public import SymPlGH.Paper.Section14StepsDisplacementType
public import SymPlGH.Paper.Section14StepsReadout

/-!
# The diagonal of a displacement wire is a readout (Section 14.6, Lemma 14.17, law (B2))

For a displacement wire `𝕄` of the left side, with the passage of the right colour formed with the exponents
`1, 1`, the diagonal `k_x(Z) = Z(x, x)` is a readout of the left side on the wire type `dispType 𝕄 C 1 1`
(`diag_isReadoutL`): it absorbs its own colour (`StepsReadout.diagReadout_own`) and lets the other colour
slide (`StepsReadout.kap_diag_apply`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsWireSystem

open Matrix SymPlGH.Paper.StepsRuns SymPlGH.Paper.StepsDisplacement SymPlGH.Paper.StepsOtherColour
  SymPlGH.Paper.StepsOtherPassage SymPlGH.Paper.StepsReadout

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r d : ℕ} [NeZero r] {A : SideAlgebra ι r d}

/-- The diagonal readout in the basis `X_g`: `k_x = (X_g(x, x))_g`. -/
def diagForm (N : DisplacementWire A) (x : ι) : Fin r → ℂ := fun g => basis N g x x

theorem diag_absorbs (N : DisplacementWire A) (z x : ι) :
    diagForm N z ᵥ* StepsDisplacement.pass N z x = if x = z then diagForm N x else 0 := by
  funext g'
  have e := diagReadout_own N z x (Pi.single g' 1)
  simp only [diagReadout, SymPlGH.Paper.StepsDisplacementRuns.elt_apply, mulVec, dotProduct,
    Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at e
  simp only [vecMul, dotProduct, diagForm]
  rw [show (∑ g, basis N g z z * StepsDisplacement.pass N z x g g') =
    ∑ g, StepsDisplacement.pass N z x g g' * basis N g z z from Finset.sum_congr rfl fun _ _ => mul_comm _ _, e]
  by_cases h : z = x
  · subst h; simp [diagForm]
  · simp [h, Ne.symm h]

theorem diag_slides [Nonempty ι] {C : Matrix ι ι ℂ} (h1 : (pw C 1).IsHadamard) (N : DisplacementWire A)
    (hmem : ∀ yh y g, kap C 1 1 yh y (basis N g) ∈ Submodule.span ℂ (Set.range (basis N))) (yh y : ι) :
    Pp C 1 1 yh y * Matrix.of (diagForm N) = Matrix.of (diagForm N) * compression N C 1 1 yh y := by
  ext x g
  have e := congrFun (kap_diag_apply h1 yh y (basis N g)) x
  rw [elt_of_mem N (hmem yh y g), SymPlGH.Paper.StepsDisplacementRuns.elt_apply] at e
  simp only [mulVec, dotProduct] at e
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.of_apply, diagForm]
  rw [← e]
  simp only [compression]
  exact Finset.sum_congr rfl fun g' _ => mul_comm _ _

theorem diag_isReadoutL [Nonempty ι] {C : Matrix ι ι ℂ} (h1 : (pw C 1).IsHadamard) (N : DisplacementWire A)
    (hmem : ∀ yh y g, kap C 1 1 yh y (basis N g) ∈ Submodule.span ℂ (Set.range (basis N))) :
    IsReadoutL C (dispType N C 1 1) (diagForm N) :=
  ⟨diag_absorbs N, diag_slides h1 N hmem⟩

end SymPlGH.Paper.StepsWireSystem
