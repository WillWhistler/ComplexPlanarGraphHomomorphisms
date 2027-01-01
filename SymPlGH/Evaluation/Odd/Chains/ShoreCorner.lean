module

public import SymPlGH.Evaluation.Odd.Chains.CornerHost
public import SymPlGH.Evaluation.Odd.Chains.ShoreTransport

@[expose] public section

attribute [local simp] Function.swap

/-!
# The corner chart at the support pair from the S-host of the left shore (Section 15)

Section 15: `F(Z_R)` is the sum over the right positions `j` of the `E_(z^R_j)`, and the `p`-corner
of `F(c^S)` is a passage of `P_p := p calA` through `E_p`; the seed gauge `u : D → pP` is an
isomorphism of special dagger Frobenius algebras, and in it `pP = Pp = P_p`;
moreover `eP = Pe = e calA`. By Section 44, `z_c Y Yᵛ z_c` is the image under the chart of the product of the
two matching fine corners.

In the bimodules over the reference, for the packages of one shore at a right position `p`:

* `ShorePackages.cornerMap`: **the matching corner of the descended probe**, the inverse seed gauge `P → D` followed
  by the splitting `D → calA` of `p calA`: isometric from `pP` onto `p calA`, carrying the unit of `P` to the cut
  unit of `calA` (`cornerMap_iso`, `cornerMap_range`, `cornerMap_unit`);
* `ShorePackages.hostChart`: **the chart of the host on the corner of the wire**, the adjoint of the host map
  `s : M Mᵛ → Z` followed by the inclusion of `M Mᵛ` into `W Wᵛ`: a partial isometry from `pZ` onto `p W Wᵛ p`,
  carrying the unit of the host to the cut coevaluation scaled by the normalization `c` of `E_p`
  (`hostChart_iso`, `hostChart_range`, `hostChart_unit`);
* `pairPreT_cornerChart`: **the corner chart at the support pair with the mirror shore**, at the position of the
  right position of the left shore and of a left position: the matching corner of the left shore, a unitary
  `ζ : calA ⊗ B → Z` of the host onto the product of `calA` and an object `B` with a unit, a map `j_Q` of the mirror
  probe into `B` isometric from its corner `lQ` with the `p`-cut of its range the corner `e B e`, the host chart on
  `W Wᵛ` and a partial isometry from `pZ` onto `p Wᵛ W p` for the realization through `Wᵛ W`;
* `pairPreT_psiData`: **the maps `Ψ` at the support pair** from that corner chart and self-adjoint positions.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains.BimCat

open CategoryTheory MonoidalCategory MulOpposite SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Spaces.Pair
open EndAlgebra EndAlgebra.FrobeniusProbe

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- **The range of the conjugate of the cut inclusion** is the right action of the position on the dual. -/
theorem conjHom_cutι_range (z : K) (hz : ∀ a, z * a = a * z) (W : BimCat F) (hidem : z * z = z)
    (hstar : star z = z) :
    adj (conjHom (cutι z hz W hidem hstar)) ≫ conjHom (cutι z hz W hidem hstar) =
      unitRight (centralUnit z hz) (dualObj W) := by
  apply mat_injective
  rw [mat_conjHom_range, cutι_range, mat_unitLeft, mat_unitRight]
  rfl

namespace ShorePackages

variable {z : K} {hz : ∀ a, z * a = a * z} {W : BimCat F} {hidem : z * z = z} {hstar : star z = z}
  {c : ℂ} {seed : 𝟙_ (BimCat F) ⟶ W} {dim : DimData (bimMonoidalDagger (F := F))} {ho hq : ℕ}
  {own : Fin ho → (𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F))} {opp : Fin hq → (𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F))}
  (S : ShorePackages z hz W hidem hstar c seed dim own opp)

/-- The splitting `D → calA` of `p calA`, on the corner of the descended probe. -/
def kD : S.probe.DF.obj ⟶ S.H.cA.obj := S.H.k

/-- The inclusion `kD` of the probe into the host is an isometry. -/
theorem kD_iso : S.kD ≫ adj S.kD = 𝟙 _ := S.H.kiso

/-- The range projection of `kD` is the left action of the shore projection on the host. -/
theorem kD_range : adj S.kD ≫ S.kD = unitLeft S.H.p S.H.cA.obj := S.H.krange

/-- The unit of the probe followed by `kD` is the cut unit of the host. -/
theorem kD_unit : S.probe.DF.unit ≫ S.kD = S.H.cA.unit ≫ unitLeft S.H.p S.H.cA.obj := by
  rw [← S.kD_range]
  exact S.H.corner.kunit

/-- **The matching corner of the descended probe** (Section 15): the inverse seed gauge `P → D` followed by the
splitting `D → calA` of `p calA`. -/
def cornerMap : S.probe.P ⟶ S.H.cA.obj := adj S.seedData.gauge ≫ S.kD

/-- The corner map followed by its adjoint is the shore projection on the probe. -/
theorem cornerMap_iso : S.cornerMap ≫ adj S.cornerMap = unitLeft S.H.p S.probe.P := by
  have hgr : adj S.seedData.gauge ≫ S.seedData.gauge = unitLeft S.H.p S.probe.P := S.seedData.gauge_range
  unfold cornerMap
  rw [adj_comp_bim', adj_adj_host]
  simp only [Category.assoc]
  rw [← Category.assoc S.kD, S.kD_iso, Category.id_comp, hgr]

/-- The range of the corner map is the shore projection on the host. -/
theorem cornerMap_range : adj S.cornerMap ≫ S.cornerMap = unitLeft S.H.p S.H.cA.obj := by
  have hgi : S.seedData.gauge ≫ adj S.seedData.gauge = 𝟙 _ := S.seedData.gauge_isometry
  unfold cornerMap
  rw [adj_comp_bim', adj_adj_host]
  simp only [Category.assoc]
  rw [← Category.assoc S.seedData.gauge, hgi, Category.id_comp, S.kD_range]

/-- **The matching corner carries the unit of the probe to the cut unit of `calA`.** -/
theorem cornerMap_unit : S.probe.unitP ≫ S.cornerMap = S.H.p ≫ S.H.cA.unit := by
  have he : S.A.EvNorm := cutEnd_evNorm S.htr S.hca S.hc
  have hgu : S.probe.DF.unit ≫ S.seedData.gauge = S.probe.unitP ≫ unitLeft S.H.p S.probe.P :=
    S.seedData.gauge_unit he
  have hgi : S.seedData.gauge ≫ adj S.seedData.gauge = 𝟙 _ := S.seedData.gauge_isometry
  have hgr : adj S.seedData.gauge ≫ S.seedData.gauge = unitLeft S.H.p S.probe.P := S.seedData.gauge_range
  have e : unitLeft S.H.p S.probe.P ≫ adj S.seedData.gauge = adj S.seedData.gauge := by
    rw [← hgr, Category.assoc, hgi, Category.comp_id]
  have h1 : S.probe.unitP ≫ adj S.seedData.gauge = S.probe.DF.unit := by
    rw [← e, ← Category.assoc, ← hgu, Category.assoc, hgi, Category.comp_id]
  unfold cornerMap
  rw [← Category.assoc, h1, S.kD_unit]
  exact comp_lact_of_unit _ _

/-- The inclusion of `M Mᵛ` into `W Wᵛ`: the cut inclusion and its conjugate. -/
def wireIncl : S.A.M ⊗ S.A.Md ⟶ W ⊗ dualObj W :=
  cutι z hz W hidem hstar ⊗ₘ conjHom (cutι z hz W hidem hstar)

/-- The wire inclusion is an isometry. -/
theorem wireIncl_iso : S.wireIncl ≫ adj S.wireIncl = 𝟙 _ := by
  change (cutι z hz W hidem hstar ⊗ₘ conjHom (cutι z hz W hidem hstar)) ≫
    adj (cutι z hz W hidem hstar ⊗ₘ conjHom (cutι z hz W hidem hstar)) =
      𝟙 (cutObj z hz W hidem hstar ⊗ dualObj (cutObj z hz W hidem hstar))
  rw [adj_tensorHom_bim, tensorHom_comp_tensorHom, cutι_iso, conjHom_iso _ (cutι_iso z hz W hidem hstar),
    MonoidalCategory.id_tensorHom_id]

/-- The range projection of the wire inclusion is the two-sided cut of `W ⊗ Wᵛ`. -/
theorem wireIncl_range :
    adj S.wireIncl ≫ S.wireIncl = lact (centralUnit z hz) (W ⊗ dualObj W) ≫ ract (centralUnit z hz) (W ⊗ dualObj W) := by
  change adj (cutι z hz W hidem hstar ⊗ₘ conjHom (cutι z hz W hidem hstar)) ≫
    (cutι z hz W hidem hstar ⊗ₘ conjHom (cutι z hz W hidem hstar)) = _
  rw [adj_tensorHom_bim, tensorHom_comp_tensorHom, cutι_range, conjHom_cutι_range, MonoidalCategory.tensorHom_def,
    lact_tensor, ract_tensor]
  rfl

/-- The unit of the endomorphism algebra followed by the wire inclusion is `c` times the cut
    coevaluation. -/
theorem wireIncl_unit : S.A.unit ≫ S.wireIncl =
    c • (W.dualCoev ≫ lact (centralUnit z hz) (W ⊗ dualObj W) ≫ ract (centralUnit z hz) (W ⊗ dualObj W)) := by
  change (c • (cutObj z hz W hidem hstar).dualCoev) ≫
    (cutι z hz W hidem hstar ⊗ₘ conjHom (cutι z hz W hidem hstar)) = _
  rw [Linear.smul_comp, ← dualCoev_conj (cutι z hz W hidem hstar) (cutι_iso z hz W hidem hstar), Category.assoc,
    tensorHom_comp_tensorHom, cutι_range, conjHom_cutι_range, MonoidalCategory.tensorHom_def, lact_tensor,
    ract_tensor]
  rfl

/-- **The chart of the host on the corner of the wire** (Section 15): the adjoint of the host map `s: M Mᵛ → Z`
followed by the inclusion of `M Mᵛ` into `W Wᵛ`. -/
def hostChart : S.H.Z.obj ⟶ W ⊗ dualObj W := adj S.H.s ≫ S.wireIncl

/-- The host chart followed by its adjoint is the left action of the shore projection. -/
theorem hostChart_iso : S.hostChart ≫ adj S.hostChart = unitLeft S.H.p S.H.Z.obj := by
  have hsg : adj S.H.s ≫ S.H.s = unitLeft S.H.p S.H.Z.obj := S.H.srange
  unfold hostChart
  rw [adj_comp_bim', adj_adj_host]
  simp only [Category.assoc]
  rw [← Category.assoc S.wireIncl, S.wireIncl_iso, Category.id_comp, hsg]

/-- The range of the host chart is the two-sided cut of `W Wᵛ`. -/
theorem hostChart_range :
    adj S.hostChart ≫ S.hostChart = lact S.H.p (W ⊗ dualObj W) ≫ ract S.H.p (W ⊗ dualObj W) := by
  have hsr : S.H.s ≫ adj S.H.s = 𝟙 _ := S.H.sr
  unfold hostChart
  rw [adj_comp_bim', adj_adj_host]
  simp only [Category.assoc]
  rw [← Category.assoc S.H.s, hsr, Category.id_comp, S.wireIncl_range, S.hpH]

/-- **The host chart carries the unit of the host to the cut coevaluation** scaled by the normalization `c` of
`E_p = M Mᵛ`. -/
theorem hostChart_unit :
    S.H.Z.unit ≫ S.hostChart = c • (W.dualCoev ≫ lact S.H.p (W ⊗ dualObj W) ≫ ract S.H.p (W ⊗ dualObj W)) := by
  have hsu : S.H.Z.unit ≫ adj S.H.s = S.A.unit := S.H.sunit
  unfold hostChart
  rw [← Category.assoc, hsu, S.wireIncl_unit, S.hpH]

/-- The matching corner followed by an isometry `J` of `calA` is isometric from the corner `pP`. -/
theorem cornerMap_comp_iso {B : BimCat F} (J : S.H.cA.obj ⟶ B) (hJ : J ≫ adj J = 𝟙 _) :
    (S.cornerMap ≫ J) ≫ adj (S.cornerMap ≫ J) = unitLeft S.H.p S.probe.P := by
  rw [adj_comp_bim', Category.assoc, ← Category.assoc J, hJ, Category.id_comp]
  exact S.cornerMap_iso

/-- **The range of the matching corner followed by an isometry `J`** is the two-sided cut by `p` when `J` carries
the corner of `calA` onto that cut (Section 15 in bimodule form, `OuterOpening.corner_projection_letter`). -/
theorem cornerMap_comp_range {B : BimCat F} (J : S.H.cA.obj ⟶ B)
    (hJc : adj J ≫ J ≫ lact S.H.p B = lact S.H.p B ≫ ract S.H.p B) :
    adj (S.cornerMap ≫ J) ≫ (S.cornerMap ≫ J) = lact S.H.p B ≫ ract S.H.p B := by
  rw [adj_comp_bim', Category.assoc, ← Category.assoc (adj S.cornerMap), S.cornerMap_range,
    show unitLeft S.H.p S.H.cA.obj ≫ J = J ≫ lact S.H.p B from lact_natural _ J]
  exact hJc

/-- The unit of the probe followed by the corner map and `J` is the shore projection times the unit
    of the target. -/
theorem cornerMap_comp_unit {B : BimCat F} (J : S.H.cA.obj ⟶ B) {uB : 𝟙_ (BimCat F) ⟶ B}
    (hJu : S.H.cA.unit ≫ J = uB) : S.probe.unitP ≫ (S.cornerMap ≫ J) = S.H.p ≫ uB := by
  rw [← Category.assoc, S.cornerMap_unit, Category.assoc, hJu]

end ShorePackages

section Pair

variable {W W' : BimCat F} {seed : 𝟙_ (BimCat F) ⟶ W} {seed' : 𝟙_ (BimCat F) ⟶ W'}
  {dim : DimData (bimMonoidalDagger (F := F))}
  {hL hR : ℕ} {zL : Fin hL → (𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F))} {zR : Fin hR → (𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F))}
  {xR : K} {hxR : ∀ a, xR * a = a * xR} {iR : xR * xR = xR} {sR : star xR = xR} {cL : ℂ}
  {xL : K} {hxL : ∀ a, xL * a = a * xL} {iL : xL * xL = xL} {sL : star xL = xL} {cR : ℂ}
  (SL : ShorePackages xR hxR W iR sR cL seed dim zL zR) (QL : ShoreSquares SL)
  (SR : ShorePackages xL hxL W' iL sL cR seed' dim zR zL) (QR : ShoreSquares SR)
  (u : W' ⟶ W) (hu : u ≫ adj u = 𝟙 W') (hu' : adj u ≫ u = 𝟙 W) (hseed : seed' ≫ u = seed)
  (zL_idem : ∀ i j, zL i ≫ zL j = if i = j then zL i else 0)
  (zR_idem : ∀ i j, zR i ≫ zR j = if i = j then zR i else 0)
  (zL_sum : ∑ i, zL i = 𝟙 (𝟙_ (BimCat F))) (zR_sum : ∑ j, zR j = 𝟙 (𝟙_ (BimCat F)))

open ReadWords in
/-- **The corner chart at the support pair with the mirror shore** (Sections 15 and 44): at a
position `c₀` whose right position is the position `p` of the left shore, from the matching corner of
the left shore, a unitary `ζ: calA ⊗ B → Z` of the host carrying the product of the units to a nonzero multiple
`σ` of the unit of the host, a map `j_Q` of the mirror probe into `B` isometric from its corner `lQ` and with the
`p`-cut of its range the corner `e B e`, carrying the unit of the probe to the unit of `B` cut by `l`, the host chart
on `W Wᵛ`, and a partial isometry `G'` from `pZ` onto the corner `p Wᵛ W p` carrying the unit of the host to a nonzero
multiple of the cut cup. -/
def pairPreT_cornerChart (c₀ : Fin hL × Fin hR) (hcR : zR c₀.2 = SL.H.p)
    {B : BimCat F} (ζ : SL.H.cA.obj ⊗ B ⟶ SL.H.Z.obj) (hζ : ζ ≫ adj ζ = 𝟙 _) (hζ' : adj ζ ≫ ζ = 𝟙 _)
    (uB : 𝟙_ (BimCat F) ⟶ B) (σ : ℂ) (hσ : σ ≠ 0)
    (hζu : (λ_ (𝟙_ (BimCat F))).inv ≫ (SL.H.cA.unit ⊗ₘ uB) ≫ ζ = σ • SL.H.Z.unit)
    (jQ : SR.probe.P ⟶ B) (hjQ : jQ ≫ adj jQ = lact (zL c₀.1) _)
    (hjQ' : lact (zR c₀.2) _ ≫ adj jQ ≫ jQ = cut2 (zL c₀.1 ≫ zR c₀.2) (zL c₀.1 ≫ zR c₀.2) _)
    (hjQu : SR.probe.unitP ≫ jQ = zL c₀.1 ≫ uB)
    (G' : SL.H.Z.obj ⟶ dualObj W ⊗ W) (hG : G' ≫ adj G' = lact (zR c₀.2) _)
    (hG' : adj G' ≫ G' = lact (zR c₀.2) _ ≫ ract (zR c₀.2) _) (t' : ℂ) (ht' : t' ≠ 0)
    (hGu : SL.H.Z.unit ≫ G' = t' • (adj W.dualEv ≫ lact (zR c₀.2) _ ≫ ract (zR c₀.2) _)) :
    (pairPreT SL QL SR QR u hu hu' hseed zL_idem zR_idem zL_sum zR_sum).CornerChart c₀ :=
  have hpA : UnitCommutes (zR c₀.2) SL.H.cA.obj := by rw [hcR]; exact SL.H.hpA
  have hjP : SL.cornerMap ≫ adj SL.cornerMap = lact (zR c₀.2) _ := by rw [hcR]; exact SL.cornerMap_iso
  have hjP' : adj SL.cornerMap ≫ SL.cornerMap = lact (zR c₀.2) _ := by rw [hcR]; exact SL.cornerMap_range
  have hjPu : SL.probe.unitP ≫ SL.cornerMap = zR c₀.2 ≫ SL.H.cA.unit := by rw [hcR]; exact SL.cornerMap_unit
  have hGf : SL.hostChart ≫ adj SL.hostChart = lact (zR c₀.2) _ := by rw [hcR]; exact SL.hostChart_iso
  have hGf' : adj SL.hostChart ≫ SL.hostChart = lact (zR c₀.2) _ ≫ ract (zR c₀.2) _ := by
    rw [hcR]; exact SL.hostChart_range
  have hGfu : SL.H.Z.unit ≫ SL.hostChart =
      cL • (adj (adj W.dualCoev) ≫ lact (zR c₀.2) _ ≫ ract (zR c₀.2) _) := by
    rw [adj_adj_host, hcR]; exact SL.hostChart_unit
  SupportPairPre.CornerChart.ofHost (I := pairPreT SL QL SR QR u hu hu' hseed zL_idem zR_idem zL_sum zR_sum) c₀ ζ hζ hζ'
    SL.H.cA.unit uB hpA (QL.own_A c₀.1) SL.cornerMap hjP hjP' hjPu jQ hjQ hjQ' hjQu
    (fun b => match b with
      | false => SL.hostChart
      | true => G')
    (fun b => match b with
      | false => hGf
      | true => hG)
    (fun b => match b with
      | false => hGf'
      | true => hG')
    (fun b => match b with
      | false => σ * cL
      | true => σ * t')
    (fun b => match b with
      | false => mul_ne_zero hσ SL.hc
      | true => mul_ne_zero hσ ht')
    (fun b => match b with
      | false => by
        rw [hζu, Linear.smul_comp]
        exact (congrArg (fun x => σ • x) hGfu).trans (smul_smul σ cL _)
      | true => by
        rw [hζu, Linear.smul_comp]
        exact (congrArg (fun x => σ • x) hGu).trans (smul_smul σ t' _))

/-- The position projections are self-adjoint when the left and right ones are. -/
theorem pos_adj_of (zL_sa : ∀ i, adj (zL i) = zL i) (zR_sa : ∀ j, adj (zR j) = zR j) (c : Fin hL × Fin hR) :
    adj (zL c.1 ≫ zR c.2) = zL c.1 ≫ zR c.2 := by
  rw [adj_comp_bim', zL_sa, zR_sa]
  exact ChainData.unit_scalar_comm _ _

end Pair

end SymPlGH.Evaluation.Odd.Chains.BimCat
