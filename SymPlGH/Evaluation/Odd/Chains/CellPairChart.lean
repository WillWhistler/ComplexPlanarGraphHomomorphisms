module

public import SymPlGH.Evaluation.Odd.Chains.CutPairRestrict
public import SymPlGH.Evaluation.Odd.Chains.ShoreRealize

@[expose] public section

attribute [local simp] Function.swap

/-!
# The chart of a host on the double cut of the pad through the S-host of a shore (Lemma 15.16)

See Lemma 15.16 (with the product `X ∘ Y := m^(-1/2) X Y` and the unit `m^(1/2) I_V`, `G` is an algebra
isomorphism from the fine host `C := D_R ⊗ D_L` onto `Z`; `S := eF_A(V)` and `C := S Sᵛ = e F_A(V) F_A(V)ᵛ e`, with
the product contracting the adjacent `Sᵛ S` by `m^(-1/2) ev`, is the fine host `C_0` with its product; the S-host of a
shore and the source identification of the wires).

For the packages `S` of a shore on a wire `W'` at a position `p`, a unitary `u : W' → W` of wires, a central projection
`e ≤ p` of the corner with the pad `eW` (`cutObj`), and a map `ι₀ : H → Z` of a host `(H, μ, η)` on which `e` acts
equally on both sides into the S-host, isometric and carrying `μ`, `η` to `α` times the product and unit of `Z`, the
chart `ι = ι₀ G (u ⊗ ū) (j ⊗ j̄)^*` (`padChart`, `G` the host chart, `j` the inclusion of the pad):

* carries `μ` to the product of the pad algebra `(eW).dualEnd (α c)` (`padChart_mul`) and `η` to its unit
  (`padChart_unit`), `c` the normalisation of the shore;
* is a partial isometry with initial projection the action of `e` on `H` (`padChart_iso`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains.BimCat

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Spaces.Pair

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- The product of the cut-wire algebra at the scale `a c` is `a⁻¹` times that at the scale `c`. -/
theorem dualEnd_mul_mul (M : BimCat F) (a c : ℂ) :
    (M.dualEnd (a * c)).mul = a⁻¹ • (M.dualEnd c).mul := by
  unfold EndAlgebra.mul dualEnd
  simp only [mul_inv, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
    Linear.comp_smul, smul_smul]

/-- **A unitary of wires carries the coevaluation**: `coev_W' (u ⊗ ū) = coev_W`. -/
theorem dualCoev_unitary {W' W : BimCat F} (u : W' ⟶ W) (hu : u ≫ adj u = 𝟙 W') (hu' : adj u ≫ u = 𝟙 W) :
    W'.dualCoev ≫ (u ⊗ₘ conjHom u) = W.dualCoev := by
  rw [← dualCoev_conj u hu, Category.assoc, tensorHom_comp_tensorHom, hu', adj_conjHom,
    ← conjHom_comp, hu', conjHom_id, MonoidalCategory.id_tensorHom_id, Category.comp_id]

/-- **A composite through a multiplicative map is multiplicative up to the same scalar.** -/
theorem endMul_comp_of_mul_smul {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {H X : C} {μ : H ⊗ H ⟶ H}
    {μX : X ⊗ X ⟶ X} {E : EndAlgebra d} (g : H ⟶ X) (I : X ⟶ E.M ⊗ E.Md) {α : ℂ}
    (hg : (g ⊗ₘ g) ≫ μX = α • (μ ≫ g)) (hI : (I ⊗ₘ I) ≫ E.mul = μX ≫ I) :
    ((g ≫ I) ⊗ₘ (g ≫ I)) ≫ E.mul = α • (μ ≫ g ≫ I) := by
  rw [← tensorHom_comp_tensorHom, Category.assoc, hI, ← Category.assoc, hg, Linear.smul_comp, Category.assoc]

/-- **A map multiplicative up to `α` into `W.dualEnd c` is multiplicative into `W.dualEnd (α c)`.** -/
theorem mul_dualEnd_rescale {W H : BimCat F} {μ : H ⊗ H ⟶ H} (f : H ⟶ W ⊗ dualObj W) {α c : ℂ} (hα : α ≠ 0)
    (hf : (f ⊗ₘ f) ≫ (W.dualEnd c).mul = α • (μ ≫ f)) : (f ⊗ₘ f) ≫ (W.dualEnd (α * c)).mul = μ ≫ f := by
  have e := dualEnd_mul_mul W α c
  erw [e, Linear.comp_smul]
  erw [hf]
  have h2 : α⁻¹ • α • (μ ≫ f) = μ ≫ f := by rw [smul_smul, inv_mul_cancel₀ hα, one_smul]
  exact h2

/-- The pair of a unitary of wires is unitary. -/
theorem pairUnitary_iso {W' W : BimCat F} (u : W' ⟶ W) (hu : u ≫ adj u = 𝟙 W') :
    (u ⊗ₘ conjHom u) ≫ adj (u ⊗ₘ conjHom u) = 𝟙 _ := by
  rw [adj_tensorHom_bim, tensorHom_comp_tensorHom, hu, conjHom_iso _ hu, MonoidalCategory.id_tensorHom_id]

/-- The two-sided cut by `p` followed by the two-sided cut by `e` with `p e = e` is the cut by `e`. -/
theorem cut_cut_of_le {X : BimCat F} {p e : 𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F)} (hpe : p ≫ e = e) :
    lact p X ≫ ract p X ≫ lact e X ≫ ract e X = lact e X ≫ ract e X := by
  rw [← Category.assoc (ract p X) (lact e X), ← lact_natural e (ract p X), Category.assoc,
    ← Category.assoc (lact p X), lact_comp, hpe, ract_comp, hpe]

namespace ShorePackages

variable {z : K} {hz : ∀ a, z * a = a * z} {W' : BimCat F} {hidem : z * z = z} {hstar : star z = z}
  {c : ℂ} {seed : 𝟙_ (BimCat F) ⟶ W'} {dim : DimData (bimMonoidalDagger (F := F))} {ho hq : ℕ}
  {own : Fin ho → (𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F))} {opp : Fin hq → (𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F))}
  (S : ShorePackages z hz W' hidem hstar c seed dim own opp)
  {W : BimCat F} (u : W' ⟶ W) (hu : u ≫ adj u = 𝟙 W') (hu' : adj u ≫ u = 𝟙 W)
  (z₀ : K) (hz₀ : ∀ a, z₀ * a = a * z₀) (hidem₀ : z₀ * z₀ = z₀) (hstar₀ : star z₀ = z₀)
  {H : BimCat F} (ι₀ : H ⟶ S.H.Z.obj)

/-- **The chart of a host on the double cut of the pad** `eW` through the S-host: `ι₀ G (u ⊗ ū) (j ⊗ j̄)^*`. -/
def padChart : H ⟶ cutObj z₀ hz₀ W hidem₀ hstar₀ ⊗ dualObj (cutObj z₀ hz₀ W hidem₀ hstar₀) :=
  ((ι₀ ≫ S.hostChart) ≫ (u ⊗ₘ conjHom u)) ≫ adj (cutPairIncl z₀ hz₀ W hidem₀ hstar₀)

include hu in
/-- The chart before the cut is multiplicative into `W.dualEnd (α c)`. -/
theorem padChart_pre_mul {μ : H ⊗ H ⟶ H} {α : ℂ} (hα : α ≠ 0)
    (hmul₀ : (ι₀ ⊗ₘ ι₀) ≫ S.H.Z.mul = α • (μ ≫ ι₀)) :
    (((ι₀ ≫ S.hostChart) ≫ (u ⊗ₘ conjHom u)) ⊗ₘ ((ι₀ ≫ S.hostChart) ≫ (u ⊗ₘ conjHom u))) ≫
        (W.dualEnd (α * c)).mul = μ ≫ (ι₀ ≫ S.hostChart) ≫ (u ⊗ₘ conjHom u) := by
  have hg := endMul_comp_of_mul_smul (E := W'.dualEnd c) ι₀ S.hostChart hmul₀ S.hostChart_mul
  have hf := endMul_comp_of_mul_smul (E := W.dualEnd c) (μX := (W'.dualEnd c).mul) (ι₀ ≫ S.hostChart)
    (u ⊗ₘ conjHom u) hg (pairIncl_mul u hu c)
  exact mul_dualEnd_rescale ((ι₀ ≫ S.hostChart) ≫ (u ⊗ₘ conjHom u)) hα hf

include hu in
/-- **The chart of a host on the double cut of the pad is multiplicative** into `(eW).dualEnd (α c)`. -/
theorem padChart_mul {μ : H ⊗ H ⟶ H} {α : ℂ} (hα : α ≠ 0)
    (hH : UnitCommutes (centralUnit z₀ hz₀) H) (hmul₀ : (ι₀ ⊗ₘ ι₀) ≫ S.H.Z.mul = α • (μ ≫ ι₀)) :
    (S.padChart u z₀ hz₀ hidem₀ hstar₀ ι₀ ⊗ₘ S.padChart u z₀ hz₀ hidem₀ hstar₀ ι₀) ≫
        (cutEnd z₀ hz₀ W hidem₀ hstar₀ (α * c)).mul = μ ≫ S.padChart u z₀ hz₀ hidem₀ hstar₀ ι₀ :=
  endCutRestrict_mul (A := W.dualEnd (α * c)) (E := cutEnd z₀ hz₀ W hidem₀ hstar₀ (α * c))
    (cutPairIncl z₀ hz₀ W hidem₀ hstar₀) (cutPairIncl_iso z₀ hz₀ W hidem₀ hstar₀)
    (pairIncl_mul (cutι z₀ hz₀ W hidem₀ hstar₀) (cutι_iso z₀ hz₀ W hidem₀ hstar₀) (α * c))
    (centralUnit_idem z₀ hz₀ hidem₀) (cutPairIncl_range z₀ hz₀ W hidem₀ hstar₀) hH μ
    ((ι₀ ≫ S.hostChart) ≫ (u ⊗ₘ conjHom u)) (S.padChart_pre_mul u hu ι₀ hα hmul₀)

include hu hu' in
/-- **The chart of a host on the double cut of the pad carries the unit** of the host to the unit of
`(eW).dualEnd (α c)`, for `e ≤ p`. -/
theorem padChart_unit {η : 𝟙_ (BimCat F) ⟶ H} {α : ℂ} (hunit₀ : η ≫ ι₀ = α • S.H.Z.unit)
    (hpe : centralUnit (F := F) z hz ≫ centralUnit (F := F) z₀ hz₀ = centralUnit (F := F) z₀ hz₀) :
    η ≫ S.padChart u z₀ hz₀ hidem₀ hstar₀ ι₀ = (cutEnd z₀ hz₀ W hidem₀ hstar₀ (α * c)).unit := by
  have hEu := cutPairIncl_unit z₀ hz₀ W hidem₀ hstar₀ (α * c)
  refine endCutRestrict_unit (A := W.dualEnd (α * c)) (E := cutEnd z₀ hz₀ W hidem₀ hstar₀ (α * c))
    (cutPairIncl z₀ hz₀ W hidem₀ hstar₀) (cutPairIncl_iso z₀ hz₀ W hidem₀ hstar₀)
    (cutPairIncl_range z₀ hz₀ W hidem₀ hstar₀) hEu η ((ι₀ ≫ S.hostChart) ≫ (u ⊗ₘ conjHom u)) ?_
  have hc := S.hostChart_unit
  rw [S.hpH] at hc
  change η ≫ ((ι₀ ≫ S.hostChart) ≫ (u ⊗ₘ conjHom u)) ≫ lact (centralUnit z₀ hz₀) (W ⊗ dualObj W) ≫
      ract (centralUnit z₀ hz₀) (W ⊗ dualObj W) =
    ((α * c) • W.dualCoev) ≫ lact (centralUnit z₀ hz₀) (W ⊗ dualObj W) ≫ ract (centralUnit z₀ hz₀) (W ⊗ dualObj W)
  have n1 : lact (centralUnit z hz) (W' ⊗ dualObj W') ≫ ract (centralUnit z hz) (W' ⊗ dualObj W') ≫
      (u ⊗ₘ conjHom u) = (u ⊗ₘ conjHom u) ≫ lact (centralUnit z hz) (W ⊗ dualObj W) ≫
        ract (centralUnit z hz) (W ⊗ dualObj W) := by
    rw [ract_natural, ← Category.assoc, lact_natural, Category.assoc]
  have key : (W'.dualCoev ≫ lact (centralUnit z hz) (W' ⊗ dualObj W') ≫ ract (centralUnit z hz) (W' ⊗ dualObj W')) ≫
      (u ⊗ₘ conjHom u) ≫ lact (centralUnit z₀ hz₀) (W ⊗ dualObj W) ≫ ract (centralUnit z₀ hz₀) (W ⊗ dualObj W) =
      W.dualCoev ≫ lact (centralUnit z₀ hz₀) (W ⊗ dualObj W) ≫ ract (centralUnit z₀ hz₀) (W ⊗ dualObj W) := by
    calc _ = W'.dualCoev ≫ (lact (centralUnit z hz) (W' ⊗ dualObj W') ≫ ract (centralUnit z hz) (W' ⊗ dualObj W') ≫
          (u ⊗ₘ conjHom u)) ≫ lact (centralUnit z₀ hz₀) (W ⊗ dualObj W) ≫
            ract (centralUnit z₀ hz₀) (W ⊗ dualObj W) := by simp only [Category.assoc]
      _ = (W'.dualCoev ≫ (u ⊗ₘ conjHom u)) ≫ lact (centralUnit z hz) (W ⊗ dualObj W) ≫
          ract (centralUnit z hz) (W ⊗ dualObj W) ≫ lact (centralUnit z₀ hz₀) (W ⊗ dualObj W) ≫
            ract (centralUnit z₀ hz₀) (W ⊗ dualObj W) := by rw [n1]; simp only [Category.assoc]
      _ = _ := by rw [cut_cut_of_le hpe, dualCoev_unitary u hu hu']
  calc η ≫ ((ι₀ ≫ S.hostChart) ≫ (u ⊗ₘ conjHom u)) ≫ lact (centralUnit z₀ hz₀) (W ⊗ dualObj W) ≫
        ract (centralUnit z₀ hz₀) (W ⊗ dualObj W)
      = (((η ≫ ι₀) ≫ S.hostChart) ≫ (u ⊗ₘ conjHom u)) ≫ lact (centralUnit z₀ hz₀) (W ⊗ dualObj W) ≫
        ract (centralUnit z₀ hz₀) (W ⊗ dualObj W) := by simp only [Category.assoc]
    _ = (α * c) • ((W'.dualCoev ≫ lact (centralUnit z hz) (W' ⊗ dualObj W') ≫
          ract (centralUnit z hz) (W' ⊗ dualObj W')) ≫ (u ⊗ₘ conjHom u) ≫
            lact (centralUnit z₀ hz₀) (W ⊗ dualObj W) ≫ ract (centralUnit z₀ hz₀) (W ⊗ dualObj W)) := by
        rw [hunit₀, Linear.smul_comp, hc]
        simp only [Linear.smul_comp, smul_smul, Category.assoc]
    _ = ((α * c) • W.dualCoev) ≫ lact (centralUnit z₀ hz₀) (W ⊗ dualObj W) ≫
          ract (centralUnit z₀ hz₀) (W ⊗ dualObj W) := by rw [key, Linear.smul_comp]

include hu in
/-- **The chart of a host on the double cut of the pad is a partial isometry** with initial projection the action of
`e` on the host, for `e ≤ p` and `ι₀` isometric. -/
theorem padChart_iso (hH : UnitCommutes (centralUnit z₀ hz₀) H) (hiso₀ : ι₀ ≫ adj ι₀ = 𝟙 H)
    (hpe : centralUnit (F := F) z hz ≫ centralUnit (F := F) z₀ hz₀ = centralUnit (F := F) z₀ hz₀) :
    S.padChart u z₀ hz₀ hidem₀ hstar₀ ι₀ ≫ adj (S.padChart u z₀ hz₀ hidem₀ hstar₀ ι₀) =
      unitLeft (centralUnit z₀ hz₀) H := by
  set f := (ι₀ ≫ S.hostChart) ≫ (u ⊗ₘ conjHom u) with hfdef
  have hff : f ≫ adj f = unitLeft (centralUnit z hz) H := by
    rw [hfdef, adj_comp_bim', adj_comp_bim', Category.assoc, ← Category.assoc (u ⊗ₘ conjHom u),
      pairUnitary_iso u hu, Category.id_comp, Category.assoc, ← Category.assoc S.hostChart, S.hostChart_iso, S.hpH,
      unitLeft_natural, ← Category.assoc, ← unitLeft_natural, hiso₀, Category.comp_id]
  have hcut : f ≫ lact (centralUnit z₀ hz₀) (W ⊗ dualObj W) ≫ ract (centralUnit z₀ hz₀) (W ⊗ dualObj W) =
      unitLeft (centralUnit z₀ hz₀) H ≫ f := by
    rw [← Category.assoc, ← lact_natural, Category.assoc, ← ract_natural]
    change unitLeft (centralUnit z₀ hz₀) H ≫ unitRight (centralUnit z₀ hz₀) H ≫ f = _
    rw [← unitLeft_eq_unitRight hH, ← Category.assoc, unitLeft_idem' (centralUnit_idem z₀ hz₀ hidem₀)]
  unfold padChart
  rw [← hfdef, adj_comp_bim', adj_adj_host, Category.assoc, ← Category.assoc (adj (cutPairIncl _ _ _ _ _)),
    cutPairIncl_range, ← Category.assoc, hcut, Category.assoc, hff, unitLeft_comp,
    ChainData.unit_scalar_comm, hpe]

end ShorePackages

end SymPlGH.Evaluation.Odd.Chains.BimCat
