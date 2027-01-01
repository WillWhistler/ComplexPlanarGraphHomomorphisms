module

public import SymPlGH.Evaluation.Odd.Chains.ShoreRealize
public import SymPlGH.Evaluation.Odd.Chains.ShoreCorner

/-!
# The unit of the probe through the host chart of a shore (Section 15)

See Section 15.

For the packages `S` of one shore, a unitary `ζ : calA ⊗ B → Z` and a normalized unit of `B`:

* `ShorePackages.unitP_adj_gauge`: the adjoint seed gauge carries the unit of the descended probe to the unit of the
  corner probe;
* `ShorePackages.unit_hostChart`: **the host chart carried into `Y Yᵛ` by an isometry `j` onto the cut `zY` carries
  the unit of the corner probe to a multiple of the coevaluation of `Y` cut by the position**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains.BimCat.ShorePackages

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  {z : K} {hz : ∀ a, z * a = a * z} {W : BimCat F} {hidem : z * z = z} {hstar : star z = z}
  {c : ℂ} {seed : 𝟙_ (BimCat F) ⟶ W} {dim : DimData (bimMonoidalDagger (F := F))} {ho hq : ℕ}
  {own : Fin ho → (𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F))} {opp : Fin hq → (𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F))}
  (S : ShorePackages z hz W hidem hstar c seed dim own opp)

/-- **The adjoint seed gauge carries the unit of the descended probe to the unit of the corner probe.** -/
theorem unitP_adj_gauge : S.probe.unitP ≫ adj S.seedData.gauge = S.probe.DF.unit := by
  have he : S.A.EvNorm := cutEnd_evNorm S.htr S.hca S.hc
  have hgu : S.probe.DF.unit ≫ S.seedData.gauge = S.probe.unitP ≫ unitLeft S.H.p S.probe.P :=
    S.seedData.gauge_unit he
  have hgi : S.seedData.gauge ≫ adj S.seedData.gauge = 𝟙 _ := S.seedData.gauge_isometry
  have hgr : adj S.seedData.gauge ≫ S.seedData.gauge = unitLeft S.H.p S.probe.P := S.seedData.gauge_range
  have e : unitLeft S.H.p S.probe.P ≫ adj S.seedData.gauge = adj S.seedData.gauge := by
    rw [← hgr, Category.assoc, hgi, Category.comp_id]
  rw [← e, ← Category.assoc, ← hgu, Category.assoc, hgi, Category.comp_id]

/-- **The host chart carried into `Y Yᵛ` carries the unit of the corner probe to a multiple of the cut
coevaluation of `Y`** (Section 15): for `ζ` scaling the units by `σ` and an isometry `j` onto the cut `zY`, the unit
goes to `σ c` times `coev_Y` cut by `z` on `Y`. -/
theorem unit_hostChart {B : BimCat F} {ζ : S.H.cA.obj ⊗ B ⟶ S.H.Z.obj} {uB : 𝟙_ (BimCat F) ⟶ B} {σ : ℂ}
    (hζu : (λ_ (𝟙_ (BimCat F))).inv ≫ (S.H.cA.unit ⊗ₘ uB) ≫ ζ = σ • S.H.Z.unit) {Y : BimCat F}
    (j : S.A.M ⟶ Y) (hj : j ≫ adj j = 𝟙 _) (hP : adj j ≫ j = unitLeft (centralUnit z hz) Y) :
    S.probe.DF.unit ≫ S.actChart ζ uB ≫ (j ⊗ₘ conjHom j) =
      (σ * c) • (Y.dualCoev ≫ (unitLeft (centralUnit z hz) Y ▷ dualObj Y)) := by
  rw [← Category.assoc, S.actChart_unit ζ uB hζu, Linear.smul_comp]
  change σ • ((c • (cutObj z hz W hidem hstar).dualCoev) ≫ (j ⊗ₘ conjHom j)) = _
  have hc : (cutObj z hz W hidem hstar).dualCoev ≫ (j ⊗ₘ conjHom j) =
      Y.dualCoev ≫ (unitLeft (centralUnit z hz) Y ▷ dualObj Y) := dualCoev_carry hz hidem hstar j hj hP
  rw [Linear.smul_comp, hc, smul_smul]

/-- **The host chart carried into `Y Yᵛ` by an isometry is an isometry** (Section 15). -/
theorem hostActChart_iso {B : BimCat F} {ζ : S.H.cA.obj ⊗ B ⟶ S.H.Z.obj} {uB : 𝟙_ (BimCat F) ⟶ B}
    (hζ : ζ ≫ adj ζ = 𝟙 _) (huB : uB ≫ adj uB = 𝟙 _) {Y : BimCat F} (j : S.A.M ⟶ Y) (hj : j ≫ adj j = 𝟙 _) :
    (S.actChart ζ uB ≫ (j ⊗ₘ conjHom j)) ≫ adj (S.actChart ζ uB ≫ (j ⊗ₘ conjHom j)) = 𝟙 _ := by
  have hc : (j ⊗ₘ conjHom j) ≫ adj (j ⊗ₘ conjHom j) = 𝟙 _ := by
    rw [adj_tensorHom_bim, MonoidalCategory.tensorHom_comp_tensorHom, hj, conjHom_iso j hj,
      MonoidalCategory.id_tensorHom_id]
  rw [adj_comp_bim', Category.assoc]
  erw [reassoc_of% hc]
  exact S.actChart_iso ζ uB hζ huB

/-- **The position of the shore acts trivially on the corner probe** `D = p calA`. -/
theorem unitLeft_DF : unitLeft S.H.p S.H.E = 𝟙 _ := by
  have hki : S.H.k ≫ adj S.H.k = 𝟙 _ := S.H.kiso
  have hkr : adj S.H.k ≫ S.H.k = unitLeft S.H.p S.H.cA.obj := S.H.krange
  have hk : S.H.k ≫ unitLeft S.H.p S.H.cA.obj = S.H.k := by
    rw [← hkr, ← Category.assoc, hki, Category.id_comp]
  calc unitLeft S.H.p S.H.E = unitLeft S.H.p S.H.E ≫ S.H.k ≫ adj S.H.k := by
        rw [hki, Category.comp_id]
    _ = 𝟙 _ := by
        rw [← Category.assoc, unitLeft_natural, hk, hki]

/-- **The host chart absorbs the right action of the position on `Yᵛ`**: for an isometry `j` onto the cut `zY`,
`(1 ⊗ z) (j ⊗ jᵛ) = j ⊗ jᵛ`. -/
theorem carry_unitRight {Y : BimCat F} (j : S.A.M ⟶ Y) (hj : j ≫ adj j = 𝟙 _)
    (hP : adj j ≫ j = unitLeft (centralUnit z hz) Y) :
    (j ⊗ₘ conjHom j) ≫ (Y ◁ unitRight (centralUnit z hz) (dualObj Y)) = j ⊗ₘ conjHom j := by
  have h1 : j ≫ unitLeft (centralUnit z hz) Y = j := by rw [← hP, ← Category.assoc, hj, Category.id_comp]
  have h2 : conjHom j ≫ unitRight (centralUnit z hz) (dualObj Y) = conjHom j := by
    rw [← conjHom_unitLeft z hz hstar Y, ← conjHom_comp, h1]
  rw [← id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id, h2]

/-- A unitary `ζ` carrying the product of the units to the unit carries the scaled unit to the scaled unit. -/
theorem zeta_unit_smul {B : BimCat F} {ζ : S.H.cA.obj ⊗ B ⟶ S.H.Z.obj} {uB : 𝟙_ (BimCat F) ⟶ B}
    (hζu : (λ_ (𝟙_ (BimCat F))).inv ≫ (S.H.cA.unit ⊗ₘ uB) ≫ ζ = S.H.Z.unit) (s : ℂ) :
    (λ_ (𝟙_ (BimCat F))).inv ≫ (S.H.cA.unit ⊗ₘ (s • uB)) ≫ ζ = s • S.H.Z.unit := by
  have e : (S.H.cA.unit ⊗ₘ (s • uB)) = s • (S.H.cA.unit ⊗ₘ uB) := by
    rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def, MonoidalLinear.whiskerLeft_smul,
      Linear.comp_smul]
  rw [e, Linear.smul_comp, Linear.comp_smul, hζu]

end SymPlGH.Evaluation.Odd.Chains.BimCat.ShorePackages
