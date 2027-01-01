module

public import SymPlGH.Evaluation.Odd.Chains.ShoreCorner
public import SymPlGH.Evaluation.Odd.Fine.ShoreHostMul

@[expose] public section

attribute [local simp] Function.swap

/-!
# Products of the cut wire and of the S-host through the host chart (Section 15)

See Lemma 15.16, (c) (`E_p = M Mᵛ`
with `d = c⁻¹ ev_M`), (Lemma 15.16).

* `pairIncl_mul`: for an isometry `j : S → W` of bimodules, `j ⊗ j̄ : S Sᵛ → W Wᵛ` carries the product of
  `S.dualEnd c` to that of `W.dualEnd c` (the evaluation of `W` restricts to that of `S`, `dualEv_conj`);
* `cutPairIncl_iso`, `cutPairIncl_range`, `cutPairIncl_unit`: for the cut `S = zW` of a central self-adjoint
  idempotent, `j ⊗ j̄` is an isometry with range the two-sided cut by `z`, whose adjoint carries the unit of
  `W.dualEnd c` to that of `S.dualEnd c`;
* `endCutRestrict_mul`, `endCutRestrict_unit`: **the restriction to a cut of a multiplicative map** `f : H → A` from
  a host on which `e` acts equally on both sides, through an isometry of endomorphism algebras with range the
  two-sided cut by `e`, is multiplicative and carries a unit whose cut image is the cut unit to the unit
  (`C = e W Wᵛ e`, Lemma 15.16);
  `endMul_comp_of_mul`: composites of multiplicative maps;
* `ShoreHost.adj_s_mul`: the adjoint of the host map `s` of an S-host carries the product of the host to that of
  `E = M Mᵛ` (the host map is a multiplicative isometry onto `pZ`, `p` acting equally on both sides of `Z`);
* `ShorePackages.hostChart_mul`: **the host chart of a shore carries the product of the S-host to that of the wire
  algebra** `W.dualEnd c`, `c` the normalisation of `E_p`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Spaces.Pair

universe u v

section Generic

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- For an endomorphism `z` of the unit acting equally on both sides of `X`, its actions on both factors of `X ⊗ X`
are its two-sided action on `X ⊗ X`. -/
theorem unitLeft_tensorHom_self {z : 𝟙_ C ⟶ 𝟙_ C} {X : C} (hX : UnitCommutes z X) :
    unitLeft z X ⊗ₘ unitLeft z X = unitLeft z (X ⊗ X) ≫ unitRight z (X ⊗ X) := by
  rw [MonoidalCategory.tensorHom_def, unitLeft_whiskerRight, unitLeft_eq_unitRight hX,
    ← MoritaWire.unitRight_tensor]

/-- **A product passes the action of an idempotent `z` acting equally on both sides.** -/
theorem unitLeft_tensorHom_mul {z : 𝟙_ C ⟶ 𝟙_ C} {X : C} (hX : UnitCommutes z X)
    (hXi : unitLeft z X ≫ unitLeft z X = unitLeft z X) (μ : X ⊗ X ⟶ X) :
    (unitLeft z X ⊗ₘ unitLeft z X) ≫ μ = μ ≫ unitLeft z X := by
  rw [unitLeft_tensorHom_self hX, Category.assoc, unitRight_natural, ← Category.assoc, unitLeft_natural,
    Category.assoc, ← unitLeft_eq_unitRight hX, hXi]

/-- **A composite of multiplicative maps is multiplicative.** -/
theorem endMul_comp_of_mul {H : C} {μ : H ⊗ H ⟶ H} {A E : EndAlgebra d} (g : H ⟶ A.M ⊗ A.Md)
    (I : A.M ⊗ A.Md ⟶ E.M ⊗ E.Md) (hg : (g ⊗ₘ g) ≫ A.mul = μ ≫ g) (hI : (I ⊗ₘ I) ≫ E.mul = A.mul ≫ I) :
    ((g ≫ I) ⊗ₘ (g ≫ I)) ≫ E.mul = μ ≫ g ≫ I := by
  rw [← tensorHom_comp_tensorHom, Category.assoc, hI, ← Category.assoc, hg, Category.assoc]

/-- **The restriction of a multiplicative map to a cut is multiplicative** (Lemma 15.16: `C = e W Wᵛ e` with the product
contracting `Sᵛ S`): for an isometry `I : E → A` of endomorphism algebras carrying the product, with range the two-sided
cut by an idempotent `e`, and `f : H → A` carrying a product `μ` of a host on which `e` acts equally on both sides to
the product of `A`, the map `f I^*` carries `μ` to the product of `E`. -/
theorem endCutRestrict_mul {A E : EndAlgebra d} (I : E.M ⊗ E.Md ⟶ A.M ⊗ A.Md) (hI : I ≫ d.adjoint I = 𝟙 _)
    (hm : (I ⊗ₘ I) ≫ A.mul = E.mul ≫ I) {e : 𝟙_ C ⟶ 𝟙_ C} (he : e ≫ e = e)
    (hR : d.adjoint I ≫ I = unitLeft e (A.M ⊗ A.Md) ≫ unitRight e (A.M ⊗ A.Md))
    {H : C} (hH : UnitCommutes e H) (μ : H ⊗ H ⟶ H) (f : H ⟶ A.M ⊗ A.Md) (hf : (f ⊗ₘ f) ≫ A.mul = μ ≫ f) :
    ((f ≫ d.adjoint I) ⊗ₘ (f ≫ d.adjoint I)) ≫ E.mul = μ ≫ f ≫ d.adjoint I := by
  have hfc : f ≫ d.adjoint I ≫ I = unitLeft e H ≫ f := by
    rw [hR, ← Category.assoc, ← unitLeft_natural, Category.assoc, ← unitRight_natural,
      ← unitLeft_eq_unitRight hH, ← Category.assoc, unitLeft_idem' he]
  have key : (((f ≫ d.adjoint I) ⊗ₘ (f ≫ d.adjoint I)) ≫ E.mul) ≫ I = (μ ≫ f ≫ d.adjoint I) ≫ I := by
    rw [Category.assoc, ← hm, ← Category.assoc, tensorHom_comp_tensorHom]
    simp only [Category.assoc]
    rw [hfc, ← tensorHom_comp_tensorHom, Category.assoc, hf, ← Category.assoc,
      unitLeft_tensorHom_mul hH (unitLeft_idem' he H), Category.assoc, ← hfc]
  have := congrArg (· ≫ d.adjoint I) key
  simpa only [Category.assoc, hI, Category.comp_id] using this

/-- **The restriction of a map to a cut carries a unit whose cut image is the cut unit to the unit**, when the adjoint
of the isometry carries the unit of `A` to that of `E`. -/
theorem endCutRestrict_unit {A E : EndAlgebra d} (I : E.M ⊗ E.Md ⟶ A.M ⊗ A.Md) (hI : I ≫ d.adjoint I = 𝟙 _)
    {e : 𝟙_ C ⟶ 𝟙_ C} (hR : d.adjoint I ≫ I = unitLeft e (A.M ⊗ A.Md) ≫ unitRight e (A.M ⊗ A.Md))
    (hEu : A.unit ≫ d.adjoint I = E.unit) {H : C} (u : 𝟙_ C ⟶ H) (f : H ⟶ A.M ⊗ A.Md)
    (hu : u ≫ f ≫ unitLeft e (A.M ⊗ A.Md) ≫ unitRight e (A.M ⊗ A.Md) =
      A.unit ≫ unitLeft e (A.M ⊗ A.Md) ≫ unitRight e (A.M ⊗ A.Md)) :
    u ≫ f ≫ d.adjoint I = E.unit := by
  calc u ≫ f ≫ d.adjoint I = u ≫ f ≫ (d.adjoint I ≫ I) ≫ d.adjoint I := by
        rw [Category.assoc, hI, Category.comp_id]
    _ = A.unit ≫ (d.adjoint I ≫ I) ≫ d.adjoint I := by
        rw [hR]
        simp only [Category.assoc] at hu ⊢
        rw [reassoc_of% hu]
    _ = E.unit := by rw [Category.assoc, hI, Category.comp_id, hEu]

namespace ShoreHost

variable {A : EndAlgebra d} (H : ShoreHost A)

/-- The action of the position on the host is idempotent. -/
theorem unitLeft_p_idem : unitLeft H.p H.Z.obj ≫ unitLeft H.p H.Z.obj = unitLeft H.p H.Z.obj := by
  rw [← H.srange]
  simp only [Category.assoc]
  rw [← Category.assoc H.s, H.sr, Category.id_comp]

/-- The adjoint structure map of the S-host is fixed by the host projection. -/
theorem unitLeft_p_adj_s : unitLeft H.p H.Z.obj ≫ d.adjoint H.s = d.adjoint H.s := by
  rw [← H.srange, Category.assoc, H.sr, Category.comp_id]

/-- The product of `E = M Mᵛ` read through the host map. -/
theorem mul_eq_s : A.mul = (H.s ⊗ₘ H.s) ≫ H.Z.mul ≫ d.adjoint H.s := by
  have h := congrArg (· ≫ d.adjoint H.s) H.smul
  simp only [Category.assoc, H.sr, Category.comp_id] at h
  rw [MonoidalCategory.tensorHom_def]
  simp only [Category.assoc]
  exact h.symm

/-- **The adjoint of the host map carries the product of the host to that of `E = M Mᵛ`** (Lemma 15.16:
`s` is a multiplicative isometry onto `pZ`, and `p` acts equally on both sides of `Z`). -/
theorem adj_s_mul : (d.adjoint H.s ⊗ₘ d.adjoint H.s) ≫ A.mul = H.Z.mul ≫ d.adjoint H.s := by
  rw [H.mul_eq_s, ← Category.assoc, tensorHom_comp_tensorHom, H.srange, ← Category.assoc,
    unitLeft_tensorHom_mul H.hpZ H.unitLeft_p_idem, Category.assoc, H.unitLeft_p_adj_s]

end ShoreHost

end Generic

namespace BimCat

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- **An isometry of wires carries the product of the cut-wire algebra**: for `j : S → W` with `j j^* = 1`,
`(j ⊗ j̄) ⊗ (j ⊗ j̄)` followed by the product of `W.dualEnd c` is the product of `S.dualEnd c` followed by `j ⊗ j̄`. -/
theorem pairIncl_mul {S W : BimCat F} (j : S ⟶ W) (hj : j ≫ adj j = 𝟙 S) (c : ℂ) :
    ((j ⊗ₘ conjHom j) ⊗ₘ (j ⊗ₘ conjHom j)) ≫ (W.dualEnd c).mul = (S.dualEnd c).mul ≫ (j ⊗ₘ conjHom j) := by
  have h := tensor_endMul j (conjHom j) ((c⁻¹ : ℂ) • W.dualEv)
  rw [Linear.comp_smul, dualEv_conj j hj] at h
  change ((j ⊗ₘ conjHom j) ⊗ₘ (j ⊗ₘ conjHom j)) ≫ (α_ W (dualObj W) (W ⊗ dualObj W)).hom ≫
      (W ◁ (α_ (dualObj W) W (dualObj W)).inv) ≫ (W ◁ (((c⁻¹ : ℂ) • W.dualEv) ▷ dualObj W)) ≫
        (W ◁ (λ_ (dualObj W)).hom) =
    ((α_ S (dualObj S) (S ⊗ dualObj S)).hom ≫ (S ◁ (α_ (dualObj S) S (dualObj S)).inv) ≫
      (S ◁ (((c⁻¹ : ℂ) • S.dualEv) ▷ dualObj S)) ≫ (S ◁ (λ_ (dualObj S)).hom)) ≫ (j ⊗ₘ conjHom j)
  simp only [Category.assoc]
  exact h

variable (z : K) (hz : ∀ a, z * a = a * z) (W : BimCat F) (hidem : z * z = z) (hstar : star z = z)

/-- The inclusion `S Sᵛ → W Wᵛ` of the cut by `z`. -/
abbrev cutPairIncl : cutObj z hz W hidem hstar ⊗ dualObj (cutObj z hz W hidem hstar) ⟶ W ⊗ dualObj W :=
  cutι z hz W hidem hstar ⊗ₘ conjHom (cutι z hz W hidem hstar)

/-- The inclusion of the cut pair into `W ⊗ Wᵛ` is an isometry. -/
theorem cutPairIncl_iso : cutPairIncl z hz W hidem hstar ≫ adj (cutPairIncl z hz W hidem hstar) = 𝟙 _ := by
  rw [adj_tensorHom_bim, tensorHom_comp_tensorHom, cutι_iso, conjHom_iso _ (cutι_iso z hz W hidem hstar),
    MonoidalCategory.id_tensorHom_id]

/-- The range projection of the cut pair inclusion is the two-sided cut of `W ⊗ Wᵛ`. -/
theorem cutPairIncl_range :
    adj (cutPairIncl z hz W hidem hstar) ≫ cutPairIncl z hz W hidem hstar =
      lact (centralUnit z hz) (W ⊗ dualObj W) ≫ ract (centralUnit z hz) (W ⊗ dualObj W) := by
  rw [adj_tensorHom_bim, tensorHom_comp_tensorHom, cutι_range, conjHom_cutι_range z hz W hidem hstar,
    MonoidalCategory.tensorHom_def, lact_tensor, ract_tensor]
  rfl

/-- The unit of the dual endomorphism algebra of `W` restricts to the unit of the cut endomorphism
    algebra. -/
theorem cutPairIncl_unit (c : ℂ) :
    (W.dualEnd c).unit ≫ adj (cutPairIncl z hz W hidem hstar) = (cutEnd z hz W hidem hstar c).unit := by
  change (c • W.dualCoev) ≫ adj (cutPairIncl z hz W hidem hstar) = c • (cutObj z hz W hidem hstar).dualCoev
  rw [Linear.smul_comp, adj_tensorHom_bim, dualCoev_conj _ (cutι_iso z hz W hidem hstar)]

end BimCat

namespace BimCat.ShorePackages

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  {z : K} {hz : ∀ a, z * a = a * z} {W : BimCat F} {hidem : z * z = z} {hstar : star z = z}
  {c : ℂ} {seed : 𝟙_ (BimCat F) ⟶ W} {dim : DimData (bimMonoidalDagger (F := F))} {ho hq : ℕ}
  {own : Fin ho → (𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F))} {opp : Fin hq → (𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F))}
  (S : ShorePackages z hz W hidem hstar c seed dim own opp)

/-- **The host chart carries the product of the S-host to the product of the wire algebra** `W.dualEnd c`
(Lemma 15.16): the adjoint of the host map is multiplicative into `E_p = M Mᵛ`, and the inclusion of
`M Mᵛ` into `W Wᵛ` carries its product. -/
theorem hostChart_mul :
    (S.hostChart ⊗ₘ S.hostChart) ≫ (W.dualEnd c).mul = S.H.Z.mul ≫ S.hostChart :=
  endMul_comp_of_mul (A := cutEnd z hz W hidem hstar c) (E := W.dualEnd c) (adj S.H.s) S.wireIncl
    S.H.adj_s_mul (pairIncl_mul (cutι z hz W hidem hstar) (cutι_iso z hz W hidem hstar) c)

end BimCat.ShorePackages

end SymPlGH.Evaluation.Odd.Chains
