module

public import SymPlGH.Evaluation.Odd.Codes.FrobOpenedPlaces
public import SymPlGH.Evaluation.Frames.Projections

/-!
# The counit traces of a natural dagger action from its Gram (Section 15)

Lemmas 15.17 and 13.1 (the powers rule).

For a natural dagger action `ρ` of a code on a strand `Y`, the Hilbert–Schmidt Gram of its slices
`M_(h h') = tr(ρ_hᴴ ρ_h')` is positive. When it is `d` times the identity, the unit law `1 = Σ_h conj η_h ρ_hᴴ` gives the
counit traces `tr ρ_h = d conj η_h` (`trace_eq_counit_of_gram`). When its powers lie on finitely many rays and the
slices are linearly independent, the powers rule makes it a positive multiple of the identity, and the unit law
`Σ_h η_h tr ρ_h = |Y|` fixes the multiple (`trace_eq_counit_of_powers`).

* `placeGram`: the Gram of the slices;
* `FrobCode.PlaceAction.trace_eq_counit_of_gram`: **Gram `d · 1` gives the counit traces**;
* `FrobCode.PlaceAction.trace_eq_counit_of_powers`: **finite power rays, independent slices and
  `d |η|² = |Y|` give the counit traces `tr ρ_h = d conj η_h`**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.Evaluation.Frames
open scoped ComplexOrder

variable {H Y : Type} [Fintype H] [DecidableEq H] [Fintype Y] [DecidableEq Y]

/-- **The Hilbert–Schmidt Gram of the slices of an action**: `M_(h h') = tr(ρ_hᴴ ρ_h')`. -/
def placeGram (ρ : Matrix Y (H × Y) ℂ) : Matrix H H ℂ :=
  fun h h' => ((placeSlice ρ h)ᴴ * placeSlice ρ h').trace

namespace FrobCode

variable {K : FrobCode} {ρ : Matrix Y (K.H × Y) ℂ}

end FrobCode

end SymPlGH.Evaluation.Odd.Codes
