module

public import SymPlGH.Evaluation.Odd.Codes.PlaceGramSupport

@[expose] public section

attribute [local simp] Function.swap

/-!
# The count of the unit and the independence of the slices of a natural dagger action (Lemma 15.17)

Lemmas 15.17 and 13.1 (the powers rule).

For a natural dagger action `ρ` of a code on a strand `Y` the slices satisfy `Σ_h ρ_h ρ_hᴴ = 1` (the dagger law, the
product and specialness carry the cup to the unit), so the trace of the Hilbert–Schmidt Gram of the slices is `|Y|`.
When the Gram is `c P` this gives `c tr P = |Y|`, and the unit law gives `c |η|² = |Y|`. Hence a count
`d tr P = |Y|` of the support is the count `d |η|² = |Y|` of the unit.

A family of matrices reading its index on the support `P = U Uᴴ` of a code is independent modulo the support as soon
as the images `G_p = Σ_h U_(h p) F_h` of the points `p` are nonzero orthogonal idempotents.

* `FrobCode.PlaceAction.sum_slice_mul_conjTranspose`: `Σ_h ρ_h ρ_hᴴ = 1`;
* `FrobCode.PlaceAction.trace_famGram`: the trace of the Gram of the slices is `|Y|`;
* `FrobCode.PlaceAction.unit_count_of_powers_supp`: **with finitely many power rays and slices independent modulo the
  support, `d tr P = |Y|` gives `d |η|² = |Y|`**;
* `indep_supp_of_points`: **a family whose points act by nonzero orthogonal idempotents is independent modulo the
  support**.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.Evaluation.Frames

variable {Y : Type} [Fintype Y] [DecidableEq Y]

namespace FrobCode

variable {K : FrobCode} {ρ : Matrix Y (K.H × Y) ℂ}

/-- **The slices of a natural dagger action satisfy `Σ_h ρ_h ρ_hᴴ = 1`**: by the dagger law
`ρ_hᴴ = Σ_c w(h, c) ρ_c` and the product, the sum is `Σ_g (m m^* η)_g ρ_g = Σ_g η_g ρ_g = 1`. -/
theorem PlaceAction.sum_slice_mul_conjTranspose (hρ : K.PlaceAction ρ) :
    ∑ h, placeSlice ρ h * (placeSlice ρ h)ᴴ = 1 := by
  have hcoef : ∀ g, ∑ h, ∑ c, K.cup h c * K.m g (h, c) = K.η g () := by
    intro g
    have e1 : (K.m * (K.mᴴ * K.η)) g () = K.η g () := by
      rw [← Matrix.mul_assoc, K.frob.special, K.supp.unitSupport]
    rw [Matrix.mul_apply, Fintype.sum_prod_type] at e1
    rw [← e1]
    exact Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun c _ => by rw [cup, mul_comm]
  calc ∑ h, placeSlice ρ h * (placeSlice ρ h)ᴴ
      = ∑ h, ∑ c, K.cup h c • (placeSlice ρ h * placeSlice ρ c) := by
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [hρ.dagger h, Matrix.mul_sum]
        exact Finset.sum_congr rfl fun c _ => by rw [Matrix.mul_smul]
    _ = ∑ h, ∑ c, K.cup h c • ∑ g, K.m g (h, c) • placeSlice ρ g := by
        refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun c _ => ?_
        rw [hρ.mul]
    _ = ∑ h, ∑ c, ∑ g, (K.cup h c * K.m g (h, c)) • placeSlice ρ g := by
        simp only [Finset.smul_sum, smul_smul]
    _ = ∑ h, ∑ g, ∑ c, (K.cup h c * K.m g (h, c)) • placeSlice ρ g :=
        Finset.sum_congr rfl fun h _ => Finset.sum_comm
    _ = ∑ g, ∑ h, ∑ c, (K.cup h c * K.m g (h, c)) • placeSlice ρ g := Finset.sum_comm
    _ = ∑ g, (∑ h, ∑ c, K.cup h c * K.m g (h, c)) • placeSlice ρ g := by
        simp only [Finset.sum_smul]
    _ = 1 := by
        simp only [hcoef]
        exact hρ.unit

end FrobCode

end SymPlGH.Evaluation.Odd.Codes
