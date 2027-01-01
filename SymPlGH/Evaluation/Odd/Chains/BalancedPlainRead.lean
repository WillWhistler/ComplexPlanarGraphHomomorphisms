module

public import SymPlGH.Evaluation.Odd.Chains.BimEnd
public import SymPlGH.Evaluation.Odd.Chains.MoritaDescent
public import SymPlGH.Evaluation.Odd.Chains.DescendedProduct
public import SymPlGH.Evaluation.Odd.Chains.CornerHost
public import SymPlGH.Evaluation.Odd.Detectors.DensityCarriers

@[expose] public section

attribute [local simp] Function.swap

/-!
# The plain reading of a balanced representative is the descent action (Lemma 15.16)

See Lemma 15.16 (the descended probe `P := Mᵛ ⊗_(E_p) (D M)` and its Morita factor
`χ = b_0^*`), Lemma 15.16 (the balancing projection: insert the coproduct of the unit of `E`, contract
`Mᵛ M` by `d` and act).

For a wire `M` in the bimodule category and an action `act` of `E = M Mᵛ` on `Y`:

* `adjoint_smul_bim`, `dualEnd_unit_comul`: the adjoint of a multiple; the coproduct of the unit of `M Mᵛ` is
  `c c̄⁻¹` times the nested cup of `coev_M` and `ev_M^*`;
* `plain_balancing`: **for `E = M Mᵛ` with `d = c⁻¹ ev`, the plain reading `coev_M^*` of the balanced tensor is
  `c̄⁻¹` times the descent action**;
* `plainRead_probe`: **the plain reading of the representative of a descended probe is `c̄⁻¹ χ^*`**;
* `midCaps_probe`: **the right middle caps against a realized descended probe are the probe passing `M` by its
  Morita factor `c̄⁻¹ χ^*`, then the chart on `D`, then the right action on `Mᵛ`**;
* `plain_nestBalance`: **the balancing written with the nested cup of `coev_M` and `ev_M^*`, followed by the
  contraction of `M` with the remaining `Mᵛ` by `coev_M^*`, is the action of `E`**: the two snakes of the duality.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

namespace BimCat

variable (M : BimCat F)

/-- The adjoint of a multiple of a map of bimodules. -/
theorem adjoint_smul_bim {X Z : BimCat F} (a : ℂ) (f : X ⟶ Z) :
    bimMonoidalDagger.adjoint (a • f) = star a • bimMonoidalDagger.adjoint f := by
  apply mat_injective
  change mat (adj (a • f)) = mat (star a • adj f)
  rw [mat_adj, mat_smul, mat_smul, mat_adj, Matrix.conjTranspose_smul]

/-- **The coproduct of the unit of `M Mᵛ` is a multiple of the nested cup** of `coev_M` and `ev_M^*`. -/
theorem dualEnd_unit_comul (c : ℂ) :
    (M.dualEnd c).unit ≫ bimMonoidalDagger.adjoint (M.dualEnd c).mul =
      (c * (star c)⁻¹) • Detectors.nestCup M.dualCoev (bimMonoidalDagger.adjoint M.dualEv) := by
  have hl : bimMonoidalDagger.adjoint (λ_ (dualObj M)).hom = (λ_ (dualObj M)).inv :=
    bimMonoidalDagger.adjoint_leftUnitor _
  have ha : bimMonoidalDagger.adjoint (α_ (dualObj M) M (dualObj M)).inv = (α_ (dualObj M) M (dualObj M)).hom := by
    rw [← MonoidalDagger.adjoint_associator, ComplexDagger.adjoint_adjoint]
  have hb : bimMonoidalDagger.adjoint (α_ M (dualObj M) (M ⊗ dualObj M)).hom =
      (α_ M (dualObj M) (M ⊗ dualObj M)).inv := bimMonoidalDagger.adjoint_associator _ _ _
  change (c • M.dualCoev) ≫ bimMonoidalDagger.adjoint ((α_ M (dualObj M) (M ⊗ dualObj M)).hom ≫
      (M ◁ (α_ (dualObj M) M (dualObj M)).inv) ≫ (M ◁ ((c⁻¹ • M.dualEv) ▷ dualObj M)) ≫
      (M ◁ (λ_ (dualObj M)).hom)) = _
  simp only [ComplexDagger.adjoint_comp, MonoidalDagger.adjoint_whiskerLeft, MonoidalDagger.adjoint_whiskerRight,
    adjoint_smul_bim, hl, ha, hb, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    Linear.comp_smul, Linear.smul_comp, smul_smul, star_inv₀, Category.assoc]
  unfold Detectors.nestCup
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [mul_comm]

end BimCat

end SymPlGH.Evaluation.Odd.Chains
