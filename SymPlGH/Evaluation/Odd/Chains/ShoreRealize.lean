module

public import SymPlGH.Evaluation.Odd.Chains.ShoreCorner
public import SymPlGH.Evaluation.Odd.Chains.JointCorner

@[expose] public section

attribute [local simp] Function.swap

/-!
# The realization of a descended probe in the words of the wire (Section 15)

See Section 15.

* `FrobeniusProbe.unitP_ι`: **the unit of the descended probe on its representative** in `Mᵛ ⊗ (D ⊗ M)` is `d^*`
  with the unit of `D` inserted;
* `ShorePackages.actChart`: **the left action of the corner probe in the S-host chart**, `D → calA → calA ⊗ B → Z →
  M Mᵛ` through a unitary `ζ : calA ⊗ B → Z` and a normalized unit of `B`: an isometry carrying the unit of `D` to the
  unit of `E = M Mᵛ` up to the scalar `σ` of `ζ` on the units (`actChart_iso`, `actChart_unit`);
* `ShorePackages.realize`: **the realization of the descended probe** in `(Yᵛ Y)(Yᵛ Y)` for an isometry
  `j : M → Y` of the cut wire, an isometry (`realize_iso`) carrying the unit of the probe to `σ` times the nested cup,
  the nested cup (`nestCup`) of `d^*` and the unit of `E` carried into `Y` by `j` (`ShorePackages.nestedCup`,
  `realize_unit`);
* `dualEv_carry`, `dualCoev_carry`, `carryNestCup_eq`, `ShorePackages.nestedCup_eq`: **the carried nested cup is
  `c̄⁻¹ c` times the nested cup of the cup of `Yᵛ Y` and the coevaluation of `Y Yᵛ` cut by the position**, for an
  isometry `j` onto the cut `z Y`; `nestCup_gram`, `cutNestCup_gram`: its Gram is the scalar `q a`, from the Grams
  `q z` of the coevaluation and `a` of the evaluation of the cut wire (the constant multiplicity);
* `conjHom_comp`, `conjHom_id`, `conjHom_unitLeft`, `conjHom_mate`: the conjugate of maps, of a central cut, and its
  expression through the duality.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- **The Gram of a nested cup**: the outer cup with the Gram of the inner cup acting on its inner leg. -/
theorem nestCup_gram {X₁ Y₁ X₂ Y₂ : C} (η₁ : 𝟙_ C ⟶ X₁ ⊗ Y₁) (η₂ : 𝟙_ C ⟶ X₂ ⊗ Y₂) :
    Detectors.nestCup η₁ η₂ ≫ d.adjoint (Detectors.nestCup η₁ η₂) =
      η₁ ≫ (X₁ ◁ unitLeft (η₂ ≫ d.adjoint η₂) Y₁) ≫ d.adjoint η₁ := by
  have hl : d.adjoint (λ_ Y₁).inv = (λ_ Y₁).hom := adjoint_leftUnitor_inv_of (d := d) Y₁
  have ha : d.adjoint (α_ X₁ X₂ (Y₂ ⊗ Y₁)).inv = (α_ X₁ X₂ (Y₂ ⊗ Y₁)).hom := adjoint_associator_inv_of (d := d) _ _ _
  unfold Detectors.nestCup unitLeft
  simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_associator, hl, ha,
    Category.assoc, Iso.inv_hom_id_assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc (X₁) (α_ X₂ Y₂ Y₁).hom, Iso.hom_inv_id,
    MonoidalCategory.whiskerLeft_id, Category.id_comp]
  simp only [← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc, ← MonoidalCategory.comp_whiskerRight_assoc]

namespace EndAlgebra.FrobeniusProbe

variable {A : EndAlgebra d} {hl : A.Laws} {hs : A.Snake} (X : A.FrobeniusProbe hl hs)

/-- **The Morita factor followed by the representative is the adjoint of the descent action**: the descent action
of `D M` is a coisometry whose range projection is the balancing. -/
theorem chi_ι : X.chi ≫ (A.M ◁ X.ιT) = d.adjoint (descentAction X.T1) := by
  have hp : descentAction X.T1 ≫ d.adjoint (descentAction X.T1) = A.M ◁ balancing X.T1 := by
    unfold descentAction
    rw [d.adjoint_comp, adjoint_associator_inv, Category.assoc, ← Category.assoc X.T1.act, X.T1.act_projection,
      regBalancing_eq]
    simp
  have hc : d.adjoint (descentAction X.T1) ≫ descentAction X.T1 = 𝟙 _ := by
    unfold descentAction
    rw [d.adjoint_comp, adjoint_associator_inv, Category.assoc, Iso.hom_inv_id_assoc]
    exact X.T1.act_coisometry
  have hr : d.adjoint X.ιT ≫ X.ιT = balancing X.T1 := X.range
  unfold chi
  rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hr, ← hp, ← Category.assoc, hc, Category.id_comp]

/-- The adjoint of the descent action of `D M`, through the passage of `E` and the action of `E` on the wire. -/
theorem descentAction_adjoint : d.adjoint (descentAction X.T1) =
    (X.DF.obj ◁ ((ρ_ A.M).inv ≫ (A.M ◁ d.adjoint A.ev) ≫ (α_ A.M A.Md A.M).inv)) ≫
      (α_ X.DF.obj (A.M ⊗ A.Md) A.M).inv ≫ (d.adjoint X.c.map ▷ A.M) ≫ (α_ (A.M ⊗ A.Md) X.DF.obj A.M).hom ≫
        (α_ A.M A.Md (X.DF.obj ⊗ A.M)).hom := by
  unfold descentAction
  change d.adjoint ((α_ A.M A.Md (X.DF.obj ⊗ A.M)).inv ≫ (α_ (A.M ⊗ A.Md) X.DF.obj A.M).inv ≫
    (X.c.map ▷ A.M) ≫ (α_ X.DF.obj (A.M ⊗ A.Md) A.M).hom ≫
      (X.DF.obj ◁ ((α_ A.M A.Md A.M).hom ≫ (A.M ◁ A.ev) ≫ (ρ_ A.M).hom))) = _
  simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_associator,
    adjoint_associator_inv, d.adjoint_rightUnitor, Category.assoc]

/-- The unit of `D` inserted beside the wire, then the adjoint action of `E` on `D M` written out, is the wire with
`d^*` and the unit of `D` inserted (the unit flip of the host passage). -/
theorem unitT_descentAdj_raw (w : A.M ⊗ 𝟙_ C ⟶ X.DF.obj ⊗ A.M)
    (hw : w = (ρ_ A.M).hom ≫ (λ_ A.M).inv ≫ (X.DF.unit ▷ A.M)) :
    w ≫ (X.DF.obj ◁ ((ρ_ A.M).inv ≫ (A.M ◁ d.adjoint A.ev) ≫ (α_ A.M A.Md A.M).inv)) ≫
        (α_ X.DF.obj (A.M ⊗ A.Md) A.M).inv ≫ (d.adjoint X.c.map ▷ A.M) ≫ (α_ (A.M ⊗ A.Md) X.DF.obj A.M).hom ≫
        (α_ A.M A.Md (X.DF.obj ⊗ A.M)).hom =
      A.M ◁ (d.adjoint A.ev ≫ (A.Md ◁ ((λ_ A.M).inv ≫ (X.DF.unit ▷ A.M)))) := by
  subst hw
  simp only [Category.assoc]
  have hflip : (λ_ (A.M ⊗ A.Md)).inv ≫ (X.DF.unit ▷ (A.M ⊗ A.Md)) ≫ d.adjoint X.c.map =
      (ρ_ (A.M ⊗ A.Md)).inv ≫ ((A.M ⊗ A.Md) ◁ X.DF.unit) := by
    rw [← Category.assoc, ← X.c_Dunit, Category.assoc, Category.assoc, X.c.unitary_left, Category.comp_id]
  have hx : (X.DF.unit ▷ A.M) ≫ (X.DF.obj ◁ ((ρ_ A.M).inv ≫ (A.M ◁ d.adjoint A.ev) ≫
      (α_ A.M A.Md A.M).inv)) = (𝟙_ C ◁ ((ρ_ A.M).inv ≫ (A.M ◁ d.adjoint A.ev) ≫ (α_ A.M A.Md A.M).inv)) ≫
      (X.DF.unit ▷ ((A.M ⊗ A.Md) ⊗ A.M)) :=
    (MonoidalCategory.whisker_exchange _ _).symm
  have hz : (λ_ ((A.M ⊗ A.Md) ⊗ A.M)).inv ≫ (α_ (𝟙_ C) (A.M ⊗ A.Md) A.M).inv ≫
      (((X.DF.unit ▷ (A.M ⊗ A.Md)) ≫ d.adjoint X.c.map) ▷ A.M) =
      ((ρ_ (A.M ⊗ A.Md)).inv ≫ ((A.M ⊗ A.Md) ◁ X.DF.unit)) ▷ A.M := by
    rw [← hflip]
    monoidal
  rw [reassoc_of% hx, MonoidalCategory.associator_inv_naturality_left_assoc,
    ← MonoidalCategory.comp_whiskerRight_assoc, ← MonoidalCategory.leftUnitor_inv_naturality_assoc,
    reassoc_of% hz]
  monoidal

/-- The unit of `D` inserted beside the wire, followed by the adjoint of the descent action, is the wire with
`d^*` and the unit of `D` inserted. -/
theorem unitT_descentAdj :
    X.unitT ≫ d.adjoint (descentAction X.T1) =
      A.M ◁ (d.adjoint A.ev ≫ (A.Md ◁ ((λ_ A.M).inv ≫ (X.DF.unit ▷ A.M)))) := by
  rw [X.descentAction_adjoint]
  exact X.unitT_descentAdj_raw X.unitT rfl

/-- **The unit of the descended probe on its representative** (Section 15): in `Mᵛ ⊗ (D ⊗ M)` it is `d^*` with the
unit of `D` inserted. -/
theorem unitP_ι (he : A.EvNorm) :
    X.unitP ≫ X.ι = d.adjoint A.ev ≫ (A.Md ◁ ((λ_ A.M).inv ≫ (X.DF.unit ▷ A.M))) := by
  have h : A.M ◁ (X.unitP ≫ X.ι) = A.M ◁ (d.adjoint A.ev ≫ (A.Md ◁ ((λ_ A.M).inv ≫ (X.DF.unit ▷ A.M)))) := by
    rw [MonoidalCategory.whiskerLeft_comp, X.whiskerLeft_unitP he, ← X.unitT_descentAdj, ← X.chi_ι,
      show X.unitPhi = X.unitT ≫ X.chi from rfl, Category.assoc]
    rfl
  rw [← A.cancel_whiskerLeft he (X.unitP ≫ X.ι), h, A.cancel_whiskerLeft he]

end EndAlgebra.FrobeniusProbe

namespace BimCat

open MulOpposite

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-! ### Conjugates, and the cups of a cut wire carried into a wire -/

/-- Conjugation of bimodule maps preserves composites. -/
theorem conjHom_comp {X Y Z : BimCat F} (f : X ⟶ Y) (g : Y ⟶ Z) :
    conjHom (f ≫ g) = conjHom f ≫ conjHom g := by
  apply mat_injective
  rw [mat_comp, mat_conjHom, mat_conjHom, mat_conjHom, mat_comp, Matrix.conjTranspose_mul, Matrix.transpose_mul]
  rfl

/-- Conjugation of the identity is the identity of the dual. -/
theorem conjHom_id (X : BimCat F) : conjHom (𝟙 X) = 𝟙 (dualObj X) := by
  apply mat_injective
  rw [mat_conjHom, mat_id, Matrix.conjTranspose_one, Matrix.transpose_one]
  rfl

/-- **The conjugate of the projection onto a central cut** is the right action of the central element on the
dual. -/
theorem conjHom_unitLeft (z : K) (hz : ∀ a, z * a = a * z) (hstar : star z = z) (W : BimCat F) :
    conjHom (unitLeft (centralUnit z hz) W) = unitRight (centralUnit z hz) (dualObj W) := by
  apply mat_injective
  rw [mat_conjHom, mat_unitLeft, mat_unitRight, ← W.bim.left_star, hstar]
  rfl

/-- **The conjugate of a map through the duality**: `f̄ = (ev_X (1 ⊗ f^*) ⊗ 1)(1 ⊗ coev_Y)`. -/
theorem conjHom_mate {X Y : BimCat F} (f : X ⟶ Y) :
    conjHom f = (ρ_ (dualObj X)).inv ≫ (dualObj X ◁ Y.dualCoev) ≫ (α_ (dualObj X) Y (dualObj Y)).inv ≫
      (((dualObj X ◁ adj f) ≫ X.dualEv) ▷ dualObj Y) ≫ (λ_ (dualObj Y)).hom := by
  rw [← conjHom_dualEv f]
  calc conjHom f
      = conjHom f ≫ ((ρ_ (dualObj Y)).inv ≫ (dualObj Y ◁ Y.dualCoev) ≫
          (α_ (dualObj Y) Y (dualObj Y)).inv ≫ (Y.dualEv ▷ dualObj Y) ≫ (λ_ (dualObj Y)).hom) := by
        rw [Y.dual_snakeD, Category.comp_id]
    _ = _ := by
        rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, associator_inv_naturality_left_assoc,
          ← comp_whiskerRight_assoc]

section CutCups

variable {z : K} (hz : ∀ a, z * a = a * z) (hidem : z * z = z) (hstar : star z = z)

include hidem hstar in
/-- **The cup of a cut wire carried by its inclusion**: for an isometry `j : M → Y` with range projection the cut
`z Y` of a central self-adjoint idempotent, `(j̄ ⊗ j) ev_M^* = (1 ⊗ z) ev_Y^*`. -/
theorem dualEv_carry {M Y : BimCat F} (j : M ⟶ Y) (hj : j ≫ adj j = 𝟙 M)
    (hP : adj j ≫ j = unitLeft (centralUnit z hz) Y) :
    adj M.dualEv ≫ (conjHom j ⊗ₘ j) = adj Y.dualEv ≫ (dualObj Y ◁ unitLeft (centralUnit z hz) Y) := by
  have h := congrArg adj (dualEv_conj j hj)
  rw [adj_comp_bim', adj_tensorHom_bim] at h
  rw [← h, Category.assoc, tensorHom_comp_tensorHom, adj_conjHom, ← conjHom_comp, hP, conjHom_unitLeft z hz hstar,
    MonoidalCategory.tensorHom_def, MoritaWire.unitRight_whisker, ← MonoidalCategory.whiskerLeft_comp, unitLeft_comp,
    centralUnit_idem z hz hidem]

include hidem hstar in
/-- **The unit of a cut wire carried by its inclusion**: for an isometry `j : M → Y` with range projection the cut
`z Y` of a central self-adjoint idempotent, `(j ⊗ j̄) coev_M = (z ⊗ 1) coev_Y`. -/
theorem dualCoev_carry {M Y : BimCat F} (j : M ⟶ Y) (hj : j ≫ adj j = 𝟙 M)
    (hP : adj j ≫ j = unitLeft (centralUnit z hz) Y) :
    M.dualCoev ≫ (j ⊗ₘ conjHom j) = Y.dualCoev ≫ (unitLeft (centralUnit z hz) Y ▷ dualObj Y) := by
  have hl : ∀ {X : BimCat F} (f : 𝟙_ (BimCat F) ⟶ X), f ≫ unitLeft (centralUnit z hz) X = centralUnit z hz ≫ f :=
    fun f => comp_lact_of_unit f _
  have hr : ∀ {X : BimCat F} (f : 𝟙_ (BimCat F) ⟶ X), f ≫ unitRight (centralUnit z hz) X = centralUnit z hz ≫ f :=
    fun f => comp_ract_of_unit f _
  rw [← dualCoev_conj j hj, Category.assoc, tensorHom_comp_tensorHom, adj_conjHom, ← conjHom_comp, hP,
    conjHom_unitLeft z hz hstar, MonoidalCategory.tensorHom_def, ← MoritaWire.unitLeft_tensor,
    ← MoritaWire.unitRight_tensor,
    ← Category.assoc, hl, Category.assoc, hr, ← Category.assoc, centralUnit_idem z hz hidem]

include hidem hstar in
/-- **The Gram of the nested cup of the cut cups** (Lemma 15.16: it has positive scalar squared norm on `K` by
the constant multiplicity of Section 15): for an isometry `j : M → Y` onto the cut `z Y`, the nested
cup of the cup of `Yᵛ Y` and
the coevaluation of `Y Yᵛ`, each cut by `z`, has Gram `q a` when the coevaluation of `M` has Gram `q z` and its
evaluation Gram `a`. -/
theorem cutNestCup_gram {M Y : BimCat F} (j : M ⟶ Y) (hj : j ≫ adj j = 𝟙 M)
    (hP : adj j ≫ j = unitLeft (centralUnit z hz) Y) {q a : ℂ}
    (hMl : M.dualCoev ≫ adj M.dualCoev = q • centralUnit z hz) (hMr : adj M.dualEv ≫ M.dualEv = a • 𝟙 _) :
    Detectors.nestCup (adj Y.dualEv ≫ (dualObj Y ◁ unitLeft (centralUnit z hz) Y))
        (Y.dualCoev ≫ (unitLeft (centralUnit z hz) Y ▷ dualObj Y)) ≫
      adj (Detectors.nestCup (adj Y.dualEv ≫ (dualObj Y ◁ unitLeft (centralUnit z hz) Y))
        (Y.dualCoev ≫ (unitLeft (centralUnit z hz) Y ▷ dualObj Y))) = (q * a) • 𝟙 _ := by
  have hcj : conjHom j ≫ adj (conjHom j) = 𝟙 _ := conjHom_iso j hj
  have h1 : (conjHom j ⊗ₘ j) ≫ adj (conjHom j ⊗ₘ j) = 𝟙 _ := by
    rw [adj_tensorHom_bim, tensorHom_comp_tensorHom, hcj, hj, MonoidalCategory.id_tensorHom_id]
  have h2 : (j ⊗ₘ conjHom j) ≫ adj (j ⊗ₘ conjHom j) = 𝟙 _ := by
    rw [adj_tensorHom_bim, tensorHom_comp_tensorHom, hcj, hj, MonoidalCategory.id_tensorHom_id]
  have hin : (Y.dualCoev ≫ (unitLeft (centralUnit z hz) Y ▷ dualObj Y)) ≫
      adj (Y.dualCoev ≫ (unitLeft (centralUnit z hz) Y ▷ dualObj Y)) = q • centralUnit z hz := by
    rw [← dualCoev_carry hz hidem hstar j hj hP, adj_comp_bim', Category.assoc, reassoc_of% h2, hMl]
  have hout : (adj Y.dualEv ≫ (dualObj Y ◁ unitLeft (centralUnit z hz) Y)) ≫
      adj (adj Y.dualEv ≫ (dualObj Y ◁ unitLeft (centralUnit z hz) Y)) = a • 𝟙 _ := by
    rw [← dualEv_carry hz hidem hstar j hj hP, adj_comp_bim', Category.assoc, reassoc_of% h1, adj_adj_host, hMr]
  have hidm : (adj Y.dualEv ≫ (dualObj Y ◁ unitLeft (centralUnit z hz) Y)) ≫
      (dualObj Y ◁ unitLeft (centralUnit z hz) Y) = adj Y.dualEv ≫ (dualObj Y ◁ unitLeft (centralUnit z hz) Y) := by
    rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, unitLeft_comp, centralUnit_idem z hz hidem]
  have hsm : unitLeft (q • centralUnit z hz) Y = q • unitLeft (centralUnit z hz) Y := by
    unfold unitLeft
    rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]
  have hg := nestCup_gram (d := bimMonoidalDagger (F := F))
    (adj Y.dualEv ≫ (dualObj Y ◁ unitLeft (centralUnit z hz) Y))
    (Y.dualCoev ≫ (unitLeft (centralUnit z hz) Y ▷ dualObj Y))
  refine hg.trans ?_
  change (adj Y.dualEv ≫ (dualObj Y ◁ unitLeft (centralUnit z hz) Y)) ≫
      (dualObj Y ◁ unitLeft ((Y.dualCoev ≫ (unitLeft (centralUnit z hz) Y ▷ dualObj Y)) ≫
        adj (Y.dualCoev ≫ (unitLeft (centralUnit z hz) Y ▷ dualObj Y))) Y) ≫
      adj (adj Y.dualEv ≫ (dualObj Y ◁ unitLeft (centralUnit z hz) Y)) = _
  rw [hin, hsm, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, ← Category.assoc, hidm, hout,
    smul_smul]

include hidem hstar in
/-- **The nested cup of a cut wire carried into `Y`** (Section 15): for an isometry `j : M → Y` with range projection
the cut `z Y`, the nested cup of `(c⁻¹ ev_M)^*` and `c coev_M` carried by `j` is `c̄⁻¹ c` times the nested cup of the
cup of `Yᵛ Y` and the coevaluation of `Y Yᵛ`, each cut by `z` on its letter `Y`. -/
theorem carryNestCup_eq {M Y : BimCat F} (c : ℂ) (j : M ⟶ Y) (hj : j ≫ adj j = 𝟙 M)
    (hP : adj j ≫ j = unitLeft (centralUnit z hz) Y) :
    Detectors.nestCup (adj (c⁻¹ • M.dualEv)) (c • M.dualCoev) ≫ ((conjHom j ⊗ₘ j) ⊗ₘ (conjHom j ⊗ₘ j)) =
      ((star c)⁻¹ * c) • Detectors.nestCup (adj Y.dualEv ≫ (dualObj Y ◁ unitLeft (centralUnit z hz) Y))
        (Y.dualCoev ≫ (unitLeft (centralUnit z hz) Y ▷ dualObj Y)) := by
  have hev : adj (c⁻¹ • M.dualEv) = (star c)⁻¹ • adj M.dualEv := by
    apply mat_injective
    rw [mat_adj, mat_smul_bim, mat_smul_bim, mat_adj, Matrix.conjTranspose_smul, star_inv₀]
  rw [CornerCross.nestCup_comp, hev, Linear.smul_comp, Linear.smul_comp, dualEv_carry hz hidem hstar j hj hP,
    dualCoev_carry hz hidem hstar j hj hP]
  unfold Detectors.nestCup
  simp only [MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight, Linear.comp_smul, Linear.smul_comp,
    smul_smul]
  rw [mul_comm]

end CutCups

namespace ShorePackages

variable {z : K} {hz : ∀ a, z * a = a * z} {W : BimCat F} {hidem : z * z = z} {hstar : star z = z}
  {c : ℂ} {seed : 𝟙_ (BimCat F) ⟶ W} {dim : DimData (bimMonoidalDagger (F := F))} {ho hq : ℕ}
  {own : Fin ho → (𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F))} {opp : Fin hq → (𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F))}
  (S : ShorePackages z hz W hidem hstar c seed dim own opp)
  {B : BimCat F} (ζ : S.H.cA.obj ⊗ B ⟶ S.H.Z.obj) (uB : 𝟙_ (BimCat F) ⟶ B)

/-- **The left action of the corner probe in the S-host chart** (Section 15 and Lemma 15.16): the corner `D` in the
letter algebra `calA`, beside the unit of `B`, through the unitary `ζ: calA ⊗ B → Z` and the adjoint of the host
map `s: M Mᵛ → Z`. -/
def actChart : S.probe.DF.obj ⟶ S.A.M ⊗ S.A.Md :=
  S.kD ≫ (ρ_ S.H.cA.obj).inv ≫ (S.H.cA.obj ◁ uB) ≫ ζ ≫ adj S.H.s

/-- The left action of the corner probe in the S-host chart is an isometry, for a unitary `ζ` and a normalized
unit of `B`. -/
theorem actChart_iso (hζ : ζ ≫ adj ζ = 𝟙 _) (huB : uB ≫ adj uB = 𝟙 _) :
    S.actChart ζ uB ≫ adj (S.actChart ζ uB) = 𝟙 _ := by
  have hρ : adj (ρ_ S.H.cA.obj).inv = (ρ_ S.H.cA.obj).hom := by
    rw [← (bimMonoidalDagger (F := F)).adjoint_rightUnitor S.H.cA.obj]
    exact adj_adj_host _
  have hs : adj S.H.s ≫ S.H.s = unitLeft S.H.p S.H.Z.obj := S.H.srange
  have hk : unitLeft S.H.p S.H.cA.obj = adj S.kD ≫ S.kD := S.kD_range.symm
  have hkk : S.kD ≫ adj S.kD = 𝟙 _ := S.kD_iso
  unfold actChart
  simp only [adj_comp_bim', adj_adj_host, adj_whiskerLeft_bim, hρ, Category.assoc]
  rw [reassoc_of% hs, ← reassoc_of% (unitLeft_natural S.H.p ζ), reassoc_of% hζ,
    ← reassoc_of% (unitLeft_natural S.H.p (S.H.cA.obj ◁ uB)),
    ← reassoc_of% (unitLeft_natural S.H.p (ρ_ S.H.cA.obj).inv), hk]
  simp only [Category.assoc]
  rw [reassoc_of% hkk, ← MonoidalCategory.whiskerLeft_comp_assoc, huB, MonoidalCategory.whiskerLeft_id,
    Category.id_comp, Iso.inv_hom_id_assoc, hkk]

/-- **The left action carries the unit of the corner probe to the unit of `E = M Mᵛ`** (Section 15), up to the
scalar `σ` of `ζ` on the units. -/
theorem actChart_unit {σ : ℂ} (hζu : (λ_ (𝟙_ (BimCat F))).inv ≫ (S.H.cA.unit ⊗ₘ uB) ≫ ζ = σ • S.H.Z.unit) :
    S.probe.DF.unit ≫ S.actChart ζ uB = σ • S.A.unit := by
  have hM : unitLeft S.H.p S.A.M = 𝟙 _ := by
    rw [S.hpH]
    exact unitLeft_cutObj z hz W hidem hstar
  have hu : S.H.cA.unit ≫ (ρ_ S.H.cA.obj).inv ≫ (S.H.cA.obj ◁ uB) =
      (λ_ (𝟙_ (BimCat F))).inv ≫ (S.H.cA.unit ⊗ₘ uB) := by
    rw [MonoidalCategory.tensorHom_def]
    monoidal
  have hsu : S.H.Z.unit ≫ adj S.H.s = S.A.unit := S.H.sunit
  unfold actChart
  rw [← Category.assoc, S.kD_unit, ← unitLeft_natural, unitLeft_unit]
  simp only [Category.assoc]
  rw [reassoc_of% hu, reassoc_of% hζu, Linear.smul_comp, hsu, Linear.comp_smul, ← unitLeft_unit S.H.p,
    unitLeft_natural, ← unitLeft_whiskerRight, hM, MonoidalCategory.id_whiskerRight, Category.comp_id]

variable {Y : BimCat F} (j : S.A.M ⟶ Y)

/-- The conjugate of a map of the cut wire, on the dual of the cut wire. -/
def wireDual : S.A.Md ⟶ dualObj Y := conjHom j

/-- For an isometric `j`, the dual wire map is an isometry. -/
theorem wireDual_iso (hj : j ≫ adj j = 𝟙 _) : S.wireDual j ≫ adj (S.wireDual j) = 𝟙 S.A.Md :=
  conjHom_iso j hj

/-- The cut wire and its dual carried into the word `Yᵛ Y` by `j`, on both factors of `(Mᵛ M)(Mᵛ M)`. -/
def carry : (S.A.Md ⊗ S.A.M) ⊗ (S.A.Md ⊗ S.A.M) ⟶ (dualObj Y ⊗ Y) ⊗ (dualObj Y ⊗ Y) :=
  (S.wireDual j ⊗ₘ j) ⊗ₘ (S.wireDual j ⊗ₘ j)

/-- For an isometric `j`, the carry map is an isometry. -/
theorem carry_iso (hj : j ≫ adj j = 𝟙 _) : S.carry j ≫ adj (S.carry j) = 𝟙 _ := by
  have hjd := S.wireDual_iso j hj
  unfold carry
  rw [adj_tensorHom_bim, adj_tensorHom_bim, MonoidalCategory.tensorHom_comp_tensorHom,
    MonoidalCategory.tensorHom_comp_tensorHom, hjd, hj, MonoidalCategory.id_tensorHom_id,
    MonoidalCategory.id_tensorHom_id]

/-- **The coevaluation `d^*` of the cut wire with the unit of `E = M Mᵛ` inserted in the middle** (Section 15): the
nested cup (`nestCup`) of `d^*` and the unit of `E`, carried into the words of `Y` by `j`. -/
def nestedCup : 𝟙_ (BimCat F) ⟶ (dualObj Y ⊗ Y) ⊗ (dualObj Y ⊗ Y) :=
  Detectors.nestCup (adj S.A.ev) S.A.unit ≫ S.carry j

/-- **The realization of the descended probe** (Section 15): its representative in `Mᵛ ⊗ (D ⊗ M)`, the corner probe
`D` embedded into `M Mᵛ` by the left action in the S-host chart, read in `(Mᵛ M)(Mᵛ M)`, and the cut wire carried
into `Y` by `j`. -/
def realize : S.probe.P ⟶ (dualObj Y ⊗ Y) ⊗ (dualObj Y ⊗ Y) :=
  S.probe.ι ≫ (S.A.Md ◁ (S.actChart ζ uB ▷ S.A.M)) ≫ (S.A.Md ◁ (α_ S.A.M S.A.Md S.A.M).hom) ≫
    (α_ S.A.Md S.A.M (S.A.Md ⊗ S.A.M)).inv ≫ S.carry j

/-- **The realization is an isometry** (Section 15), for a unitary `ζ`, a normalized unit of `B` and an isometry
`j`. -/
theorem realize_iso (hζ : ζ ≫ adj ζ = 𝟙 _) (huB : uB ≫ adj uB = 𝟙 _) (hj : j ≫ adj j = 𝟙 _) :
    S.realize ζ uB j ≫ adj (S.realize ζ uB j) = 𝟙 S.probe.P := by
  have ha : adj (α_ S.A.Md S.A.M (S.A.Md ⊗ S.A.M)).inv = (α_ S.A.Md S.A.M (S.A.Md ⊗ S.A.M)).hom :=
    adjoint_associator_inv (d := bimMonoidalDagger (F := F)) _ _ _
  have hb : adj (α_ S.A.M S.A.Md S.A.M).hom = (α_ S.A.M S.A.Md S.A.M).inv :=
    (bimMonoidalDagger (F := F)).adjoint_associator _ _ _
  have hc : (S.A.Md ◁ (S.actChart ζ uB ▷ S.A.M)) ≫ (S.A.Md ◁ (adj (S.actChart ζ uB) ▷ S.A.M)) = 𝟙 _ := by
    rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.comp_whiskerRight, S.actChart_iso ζ uB hζ huB,
      MonoidalCategory.id_whiskerRight, MonoidalCategory.whiskerLeft_id]
  have hd : (S.A.Md ◁ (α_ S.A.M S.A.Md S.A.M).hom) ≫ (S.A.Md ◁ (α_ S.A.M S.A.Md S.A.M).inv) = 𝟙 _ := by
    rw [← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id]
  have hι : S.probe.ι ≫ adj S.probe.ι = 𝟙 S.probe.P := S.probe.iso
  unfold realize
  simp only [adj_comp_bim', adj_whiskerLeft_bim, adj_whiskerRight_bim, ha, hb, Category.assoc]
  rw [reassoc_of% (S.carry_iso j hj), Iso.inv_hom_id_assoc, reassoc_of% hd, reassoc_of% hc, hι]

/-- **The unit of the realized probe is a multiple of the nested cup** (Lemma 15.16: the unit goes, up to the
fixed normalisation, to the coevaluation `K → M_b^v M_b` with the unit of `M_b M_b^v` inserted in the middle): the
scalar `σ` of `ζ` on the units. -/
theorem realize_unit {σ : ℂ} (hζu : (λ_ (𝟙_ (BimCat F))).inv ≫ (S.H.cA.unit ⊗ₘ uB) ≫ ζ = σ • S.H.Z.unit) :
    S.probe.unitP ≫ S.realize ζ uB j = σ • S.nestedCup j := by
  have he : S.A.EvNorm := cutEnd_evNorm S.htr S.hca S.hc
  have hι : S.probe.unitP ≫ S.probe.ι =
      adj S.A.ev ≫ (S.A.Md ◁ ((λ_ S.A.M).inv ≫ (S.probe.DF.unit ▷ S.A.M))) := S.probe.unitP_ι he
  have h2 : (S.A.Md ◁ ((λ_ S.A.M).inv ≫ (S.probe.DF.unit ▷ S.A.M))) ≫ (S.A.Md ◁ (S.actChart ζ uB ▷ S.A.M)) =
      σ • (S.A.Md ◁ ((λ_ S.A.M).inv ≫ (S.A.unit ▷ S.A.M))) := by
    rw [← MonoidalCategory.whiskerLeft_comp, Category.assoc, ← MonoidalCategory.comp_whiskerRight,
      S.actChart_unit ζ uB hζu, MonoidalLinear.smul_whiskerRight, Linear.comp_smul, MonoidalLinear.whiskerLeft_smul]
  unfold realize nestedCup Detectors.nestCup
  rw [reassoc_of% hι, reassoc_of% h2, Linear.smul_comp, Linear.comp_smul]
  simp only [Category.assoc]

/-- **The nested cup carried into `Y` is a multiple of the nested cup of the cut cups of `Y`** (Section 15): for an
isometry `j` with range projection the cut `z Y`, it is `c̄⁻¹ c` times the nested cup of the cup of `Yᵛ Y` and the
coevaluation of `Y Yᵛ`, each cut by `z` on its letter `Y`. -/
theorem nestedCup_eq (hj : j ≫ adj j = 𝟙 _) (hP : adj j ≫ j = unitLeft (centralUnit z hz) Y) :
    S.nestedCup j = ((star c)⁻¹ * c) •
      Detectors.nestCup (adj Y.dualEv ≫ (dualObj Y ◁ unitLeft (centralUnit z hz) Y))
        (Y.dualCoev ≫ (unitLeft (centralUnit z hz) Y ▷ dualObj Y)) :=
  carryNestCup_eq hz hidem hstar c j hj hP

end ShorePackages

end BimCat

end SymPlGH.Evaluation.Odd.Chains
