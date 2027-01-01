module

public import SymPlGH.Evaluation.Odd.Codes.FrobOpenedPlaces

/-!
# The block units of the centre from its slices, and the cut units on a part refined by a centre slot
(Lemma 15.17)

Lemma 15.17 (the block units `p_i` of the vacuum are the points of the centre code `Z`,
orthogonal central idempotents; reading the diagonal at the common reference:
`κ(j_i ⊗ x) = x p_i`).

For an action of a code by places with slices `ρ_h`, a combination `Z_c = Σ_h c_h ρ_h` multiplies by the product of the
code (`FrobCode.PlaceAction.sliceComb_mul`, `FrobCode.PlaceAction.sliceComb_mul_placeSlice`): idempotent coordinates
`c_i` (`c_i c_j = [i = j] c_i` in the code) give orthogonal idempotents `Z_i`, and a coordinate `x` lying under `c_b` in
the code (`c_b e_x = e_x`) gives `Z_b ρ_x = ρ_x`: the slice of a centre slot lies under the block unit of its block.
If the turned actions of the cut units are block units, `T_k = Z_(τ k)`, they act on a part refined by the slice of
the slot `x` by the indicator `[τ k = b]` (`centrePart_dichotomy`), the dichotomy of the cut units at the landing of a
part with its centre point.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix

namespace FrobCode

variable {K : FrobCode} {Y : Type} [Fintype Y] [DecidableEq Y] {ρ : Matrix Y (K.H × Y) ℂ}

/-- **The combination of the slices of an action with coordinates `c`**: `Z_c = Σ_h c_h ρ_h`. -/
def sliceComb (ρ : Matrix Y (K.H × Y) ℂ) (c : K.H → ℂ) : Matrix Y Y ℂ := ∑ h, c h • placeSlice ρ h

/-- **Combinations of slices multiply by the product of the code**: `Z_c ρ_x = Σ_g (Σ_h c_h m(g | h, x)) ρ_g`. -/
theorem PlaceAction.sliceComb_mul_placeSlice (hρ : K.PlaceAction ρ) (c : K.H → ℂ) (x : K.H) :
    sliceComb ρ c * placeSlice ρ x = ∑ g, (∑ h, c h * K.m g (h, x)) • placeSlice ρ g := by
  unfold sliceComb
  rw [Finset.sum_mul]
  simp only [Matrix.smul_mul, hρ.mul, Finset.smul_sum, smul_smul, Finset.sum_smul]
  exact Finset.sum_comm

end FrobCode

end SymPlGH.Evaluation.Odd.Codes
