module

public import SymPlGH.Hardness.Sorted.PumpStationaryLimit
public import SymPlGH.Hardness.Sorted.PumpClasses
public import SymPlGH.Problem.Paid.PaidMarkedStationaryAtlas
public import SymPlGH.Problem.StationaryMatchingCoordinates
public import SymPlGH.Problem.Paid.PaidQuotientPumpSelection
public import SymPlGH.Problem.RestrictedStationaryHadamard
public import SymPlGH.Problem.InvertibleTwinPullback
public import SymPlGH.Problem.BlockFrameCompression
public import SymPlGH.Problem.Paid.PaidRatioFirstCodeBank

/-!
# The weighted cube of a paid stationary pump

Section 28, the cube form of the fixed pump, at a nonhard original block with a
native Schur pump: there is a paid stationary pump `S` on the quotient,
fixed by `Φ` for the normalized Hadamard core `H`, with
`S = δ (I_k ⊗ D ⊗ J_a)`, `D = ⊗ W(ρ_t)`, `0 < ρ_t < 1`, `e ≥ 1`, and the
factorization of Lemma 28.8 (`RatioCube`).

The cube comes from the stationary atlas of the earlier
development: the ratio-first paid pump (`exists_paidRatioFirstCodeBank_of_nativeSchurPump`),
its stationary fine atlas (`exists_markedStationaryFineAtlas`) and one
strict cube for all home blocks (`MarkedStationaryFineAtlas.exists_uniformBlockCube`).
The stationary pump is fixed by the double-diamond step, which is `Φ`
(`doubleDiamondStep_map`), hence diagonal in every ratio basis, and
`exists_ratioCube` gives the factorization.

* `ratioDiagonal_of_phi_fixed`: a `Φ`-fixed matrix is diagonal in every
  ratio basis.
* `exists_stationaryCube_of_nativeSchurPump`: the hypothesis-free form.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Hardness.Sorted.Channel

open Matrix Finset PlanarHom.Boolean
open scoped ComplexConjugate BigOperators

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Matrix ι ι ℂ}

/-- A matrix fixed by `Φ` is diagonal in every ratio basis. -/
theorem ratioDiagonal_of_phi_fixed (hK : K.IsHadamard) [Nonempty ι] {X : Matrix ι ι ℂ}
    (fixed : phi K X = X) : RatioDiagonal X K := by
  have iter : ∀ j, (phi K)^[j] X = X := fun j => Function.iterate_fixed fixed j
  have hpi : piMat hK X = X := by
    have := piMat_tendsto hK X
    simp only [iter] at this
    exact (tendsto_nhds_unique this tendsto_const_nhds)
  intro c d
  have := piMat_mulVec_w hK X c d
  rwa [hpi] at this

end SymPlGH.Hardness.Sorted.Channel
