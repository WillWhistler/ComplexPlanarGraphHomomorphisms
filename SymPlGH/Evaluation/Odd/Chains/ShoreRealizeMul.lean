module

public import SymPlGH.Evaluation.Odd.Chains.ShoreRealize
public import SymPlGH.Evaluation.Odd.Chains.ProbeRealizeMul

@[expose] public section

attribute [local simp] Function.swap

/-!
# The realized product of the probe of a shore in the words of a wire (Section 15)

Lemma 15.16 (the probe realized in `(Yᵛ Y)(Yᵛ Y)`; the middle caps of two realized words).

* `midKOf`, `midKOf_natural`: the contraction of the middle legs `B ⊗ B'` of `(A ⊗ B) ⊗ (B' ⊗ A')` by a map
  `B ⊗ B' → 1`, natural in all four legs;
* `nestCup_adjoint_eq`, `midKOf_reb`: the adjoint of a nested cup, and the nested cap of `E` read on two words
  `Mᵛ E M` as the middle contraction `midK`;
* `ShorePackages.carry_midCaps`: the middle caps of two words `(Yᵛ Y)(Yᵛ Y)` carried from the cut wire are
  `c c̄⁻¹` times the nested cap of `E`;
* `ShorePackages.realize_midCaps`: **the middle caps of two realized elements of the probe of a shore**, the inner
  cap `coev_Y^*` and the outer evaluation `ev_Y`, give `c c̄⁻¹ τ` times the realization of their product, when the
  left action carries the product of the corner probe to `τ` times the product of `E`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

universe u v

section Generic

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The contraction of the middle legs `B ⊗ B'` of `(A ⊗ B) ⊗ (B' ⊗ A')` by `mid : B ⊗ B' → 1`. -/
def midKOf {A B B' A' : C} (mid : B ⊗ B' ⟶ 𝟙_ C) : (A ⊗ B) ⊗ (B' ⊗ A') ⟶ A ⊗ A' :=
  (α_ A B (B' ⊗ A')).hom ≫ (A ◁ (α_ B B' A').inv) ≫ (A ◁ (mid ▷ A')) ≫ (A ◁ (λ_ A').hom)

/-- The inner part of the middle contraction: `B ⊗ (B' ⊗ A') → A'`. -/
def midKIn {B B' A' : C} (mid : B ⊗ B' ⟶ 𝟙_ C) : B ⊗ (B' ⊗ A') ⟶ A' :=
  (α_ B B' A').inv ≫ (mid ▷ A') ≫ (λ_ A').hom

/-- The middle contraction is the associator followed by the middle insertion on the second factor. -/
theorem midKOf_eq {A B B' A' : C} (mid : B ⊗ B' ⟶ 𝟙_ C) :
    midKOf (A := A) (A' := A') mid = (α_ A B (B' ⊗ A')).hom ≫ (A ◁ midKIn mid) := by
  unfold midKOf midKIn
  simp only [MonoidalCategory.whiskerLeft_comp]

/-- The middle insertion is natural. -/
theorem midKIn_natural {B B' A' B₀ B₀' A₀' : C} (mid : B ⊗ B' ⟶ 𝟙_ C) (fB : B₀ ⟶ B) (fB' : B₀' ⟶ B')
    (fA' : A₀' ⟶ A') :
    (fB ⊗ₘ (fB' ⊗ₘ fA')) ≫ midKIn mid = midKIn ((fB ⊗ₘ fB') ≫ mid) ≫ fA' := by
  unfold midKIn
  rw [MonoidalCategory.associator_inv_naturality_assoc, ← MonoidalCategory.tensorHom_id,
    MonoidalCategory.tensorHom_comp_tensorHom_assoc, Category.comp_id, MonoidalCategory.tensorHom_def,
    Category.assoc, MonoidalCategory.leftUnitor_naturality]
  simp only [Category.assoc]

/-- **The middle contraction is natural in its four legs.** -/
theorem midKOf_natural {A B B' A' A₀ B₀ B₀' A₀' : C} (mid : B ⊗ B' ⟶ 𝟙_ C) (fA : A₀ ⟶ A) (fB : B₀ ⟶ B)
    (fB' : B₀' ⟶ B') (fA' : A₀' ⟶ A') :
    ((fA ⊗ₘ fB) ⊗ₘ (fB' ⊗ₘ fA')) ≫ midKOf mid = midKOf ((fB ⊗ₘ fB') ≫ mid) ≫ (fA ⊗ₘ fA') := by
  rw [midKOf_eq, midKOf_eq, MonoidalCategory.associator_naturality_assoc, MonoidalCategory.tensorHom_def',
    Category.assoc, ← MonoidalCategory.whisker_exchange, ← MonoidalCategory.whiskerLeft_comp_assoc,
    midKIn_natural, MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc, MonoidalCategory.tensorHom_def']

end Generic

section Dagger

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- The adjoint of a nested cup, written through associators and the adjoints of the two cups. -/
theorem nestCup_adjoint_eq {X₁ Y₁ X₂ Y₂ : C} (η₁ : 𝟙_ C ⟶ X₁ ⊗ Y₁) (η₂ : 𝟙_ C ⟶ X₂ ⊗ Y₂) :
    d.adjoint (Detectors.nestCup η₁ η₂) = (α_ X₁ X₂ (Y₂ ⊗ Y₁)).hom ≫ (X₁ ◁ (α_ X₂ Y₂ Y₁).inv) ≫
      (X₁ ◁ (d.adjoint η₂ ▷ Y₁)) ≫ (X₁ ◁ (λ_ Y₁).hom) ≫ d.adjoint η₁ := by
  have hl : d.adjoint (λ_ Y₁).inv = (λ_ Y₁).hom := by rw [← d.adjoint_leftUnitor, d.adjoint_adjoint]
  have ha : d.adjoint (α_ X₁ X₂ (Y₂ ⊗ Y₁)).inv = (α_ X₁ X₂ (Y₂ ⊗ Y₁)).hom := by
    rw [← d.adjoint_associator, d.adjoint_adjoint]
  unfold Detectors.nestCup
  simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_associator, hl, ha,
    Category.assoc, MonoidalCategory.whiskerLeft_comp]

/-- **The middle contraction by the nested cap of `E` on two words `Mᵛ E M`** is the middle contraction `midK`. -/
theorem midKOf_reb (A : EndAlgebra d) :
    (((A.Md ◁ (α_ A.M A.Md A.M).hom) ≫ (α_ A.Md A.M (A.Md ⊗ A.M)).inv) ⊗ₘ
        ((A.Md ◁ (α_ A.M A.Md A.M).hom) ≫ (α_ A.Md A.M (A.Md ⊗ A.M)).inv)) ≫
      midKOf (d.adjoint (Detectors.nestCup (d.adjoint A.ev) A.unit)) =
      EndAlgebra.FrobeniusProbe.midK A ≫ (A.Md ◁ (α_ A.M A.Md A.M).hom) ≫ (α_ A.Md A.M (A.Md ⊗ A.M)).inv := by
  rw [nestCup_adjoint_eq, d.adjoint_adjoint]
  unfold midKOf EndAlgebra.FrobeniusProbe.midK EndAlgebra.contr EndAlgebra.mul
  monoidal

end Dagger

section NestSmul

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- Nested cups of scaled cups are scaled by the product. -/
theorem nestCup_smul_smul {X₁ Y₁ X₂ Y₂ : C} (a b : ℂ) (η₁ : 𝟙_ C ⟶ X₁ ⊗ Y₁) (η₂ : 𝟙_ C ⟶ X₂ ⊗ Y₂) :
    Detectors.nestCup (a • η₁) (b • η₂) = (a * b) • Detectors.nestCup η₁ η₂ := by
  unfold Detectors.nestCup
  simp only [MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight, Linear.comp_smul,
    Linear.smul_comp, smul_smul]
  rw [mul_comm]

end NestSmul

namespace BimCat

open MulOpposite

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

namespace ShorePackages

variable {z : K} {hz : ∀ a, z * a = a * z} {W : BimCat F} {hidem : z * z = z} {hstar : star z = z}
  {c : ℂ} {seed : 𝟙_ (BimCat F) ⟶ W} {dim : DimData (bimMonoidalDagger (F := F))} {ho hq : ℕ}
  {own : Fin ho → (𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F))} {opp : Fin hq → (𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F))}
  (S : ShorePackages z hz W hidem hstar c seed dim own opp)
  {B : BimCat F} (ζ : S.H.cA.obj ⊗ B ⟶ S.H.Z.obj) (uB : 𝟙_ (BimCat F) ⟶ B) {Y : BimCat F} (j : S.A.M ⟶ Y)

/-- The middle caps of two words `(Yᵛ Y)(Yᵛ Y)`: the inner `coev_Y^*` on the fourth and fifth letters inside the
evaluation `ev_Y` of the third and sixth. -/
abbrev midCapsY (Y : BimCat F) :
    ((dualObj Y ⊗ Y) ⊗ (dualObj Y ⊗ Y)) ⊗ ((dualObj Y ⊗ Y) ⊗ (dualObj Y ⊗ Y)) ⟶ (dualObj Y ⊗ Y) ⊗ (dualObj Y ⊗ Y) :=
  midKOf ((bimMonoidalDagger (F := F)).adjoint (Detectors.nestCup (adj Y.dualEv) Y.dualCoev))

/-- The realization of the shore probe is the probe realization of the action chart, followed by a
    reassociation and the carry map. -/
theorem realize_eq_realizeP : S.realize ζ uB j = S.probe.realizeP (S.actChart ζ uB) ≫
    ((S.A.Md ◁ (α_ S.A.M S.A.Md S.A.M).hom) ≫ (α_ S.A.Md S.A.M (S.A.Md ⊗ S.A.M)).inv) ≫ S.carry j := by
  unfold realize EndAlgebra.FrobeniusProbe.realizeP
  simp only [Category.assoc]

/-- The middle contraction is homogeneous. -/
theorem midKOf_smul {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] {A B B' A' : C} (a : ℂ) (mid : B ⊗ B' ⟶ 𝟙_ C) :
    midKOf (A := A) (A' := A') (a • mid) = a • midKOf (A := A) (A' := A') mid := by
  unfold midKOf
  rw [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul,
    Linear.comp_smul]

/-- **The middle caps of the carried words read on the cut wire**: `c c̄⁻¹` times the nested cap of `E`. -/
theorem carry_midCaps (hj : j ≫ adj j = 𝟙 _) :
    (S.carry j ⊗ₘ S.carry j) ≫ midCapsY Y = (c * (star c)⁻¹) •
      (midKOf (A := S.A.Md ⊗ S.A.M) (B := S.A.Md ⊗ S.A.M) (B' := S.A.Md ⊗ S.A.M) (A' := S.A.Md ⊗ S.A.M)
        ((bimMonoidalDagger (F := F)).adjoint
          (Detectors.nestCup ((bimMonoidalDagger (F := F)).adjoint S.A.ev) S.A.unit)) ≫ S.carry j) := by
  have hc := S.hc
  have hadj : ∀ {X X' : BimCat F} (a : ℂ) (f : X ⟶ X'), adj (a • f) = star a • adj f := fun a f => by
    apply mat_injective
    rw [mat_adj, mat_smul_bim, mat_smul_bim, mat_adj, Matrix.conjTranspose_smul]
  have e1 : adj S.A.M.dualEv = star c • (bimMonoidalDagger (F := F)).adjoint S.A.ev := by
    change adj S.A.M.dualEv = star c • adj (c⁻¹ • S.A.M.dualEv)
    rw [hadj, smul_smul, star_inv₀, mul_inv_cancel₀ (star_ne_zero.2 hc), one_smul]
  have e2 : S.A.M.dualCoev = c⁻¹ • S.A.unit := by
    change S.A.M.dualCoev = c⁻¹ • (c • S.A.M.dualCoev)
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
  have hev : adj Y.dualEv ≫ (adj (S.wireDual j) ⊗ₘ adj j) =
      star c • (bimMonoidalDagger (F := F)).adjoint S.A.ev :=
    (show adj Y.dualEv ≫ (adj (S.wireDual j) ⊗ₘ adj j) = adj S.A.M.dualEv by
      rw [← adj_tensorHom_bim, ← adj_comp_bim']
      exact congrArg adj (dualEv_conj j hj)).trans e1
  have hco : Y.dualCoev ≫ (adj j ⊗ₘ adj (S.wireDual j)) = c⁻¹ • S.A.unit := (dualCoev_conj j hj).trans e2
  have hn := CornerCross.nestCup_comp (adj Y.dualEv) Y.dualCoev (adj (S.wireDual j)) (adj j) (adj j)
    (adj (S.wireDual j))
  rw [hev, hco, nestCup_smul_smul] at hn
  have h2 := congrArg adj hn
  rw [adj_comp_bim', adj_tensorHom_bim, adj_tensorHom_bim, adj_adj_host, adj_adj_host, hadj, star_mul',
    star_star, star_inv₀] at h2
  unfold carry midCapsY
  rw [midKOf_natural]
  have h3 : ((S.wireDual j ⊗ₘ j) ⊗ₘ (S.wireDual j ⊗ₘ j)) ≫
      (bimMonoidalDagger (F := F)).adjoint (Detectors.nestCup (adj Y.dualEv) Y.dualCoev) =
      (c * (star c)⁻¹) • (bimMonoidalDagger (F := F)).adjoint
        (Detectors.nestCup ((bimMonoidalDagger (F := F)).adjoint S.A.ev) S.A.unit) := by
    exact h2
  rw [h3, midKOf_smul, Linear.smul_comp]

/-- **The middle caps of two realized elements of the probe of a shore** (Section 15): the inner `coev_Y^*` and the
outer `ev_Y` give `c c̄⁻¹ τ` times the realization of the product of the probe, when the left action carries the
product of the corner probe to `τ` times the product of `E`. -/
theorem realize_midCaps (hj : j ≫ adj j = 𝟙 _) (τ : ℂ)
    (hact : (S.actChart ζ uB ⊗ₘ S.actChart ζ uB) ≫ S.A.mul = τ • (S.probe.DF.mul ≫ S.actChart ζ uB)) :
    (S.realize ζ uB j ⊗ₘ S.realize ζ uB j) ≫ midCapsY Y =
      (c * (star c)⁻¹ * τ) • (S.probe.mulP ≫ S.realize ζ uB j) := by
  have he : S.A.EvNorm := cutEnd_evNorm S.htr S.hca S.hc
  have hm := S.probe.realize_mul he (S.actChart ζ uB) τ hact
  have hk := midKOf_reb (d := bimMonoidalDagger (F := F)) S.A
  have hcm2 := S.carry_midCaps j hj
  rw [S.realize_eq_realizeP, ← MonoidalCategory.tensorHom_comp_tensorHom, ← MonoidalCategory.tensorHom_comp_tensorHom]
  simp only [Category.assoc]
  rw [hcm2, Linear.comp_smul, Linear.comp_smul, ← Category.assoc _ _ (S.carry j), hk]
  simp only [Category.assoc]
  rw [reassoc_of% hm, Linear.smul_comp, smul_smul]
  simp only [Category.assoc]

end ShorePackages

end BimCat

end SymPlGH.Evaluation.Odd.Chains
