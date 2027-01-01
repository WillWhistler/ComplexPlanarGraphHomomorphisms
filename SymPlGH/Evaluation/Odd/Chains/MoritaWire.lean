module

public import SymPlGH.Evaluation.Odd.Chains.CutAction
public import SymPlGH.Evaluation.Odd.Chains.SeedGauge
public import SymPlGH.Evaluation.Odd.Chains.MoritaDescent

/-!
# The wire as `Np ⊗_A M` (Lemma 15.16, Proof Steps 1 and 7)

See Lemma 15.16 and its proof (`p` is full in `N`, and `M := pW` is an invertible `A`-`N` bimodule; through
`W = Np ⊗_A M`; as `p` is full, `X ↦ pXp` is an equivalence from `N`-bimodules to `A`-bimodules with inverse
`Y ↦ Np ⊗_A Y ⊗_A pN`).

Let `λ : N ⊗ W → W` be a left dagger action of a special dagger Frobenius algebra `N`, `ι : M → W` an
isometry onto the range of the left action of an endomorphism `p` of the unit, and `p` full in `N`
with constant `h'`. With `act = (1 ⊗ ι) λ : N ⊗ M → W` and the compressed action
`Γ = act ι^* : N ⊗ M → M`:

* `act_coiso`: `h' act^* act = 1_W` (the fullness of `p`);
* `act_range`: `act act^* = (m^* ⊗ 1)(1 ⊗ Γ)` (the dagger action);
* `balNp_eq`: the balancing projection of `Np ⊗_A M`, `n ⊗ m ↦ Σ n p c₁ ⊗ Γ(c₂ ⊗ m)`, is `act act^*`;
* so `c • act^*` with `c̄ c = h'` is an isometry `W → N ⊗ M` onto `h' ·` the balancing projection
  (`wireSplit_iso`, `wireSplit_range`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

namespace MoritaWire

variable (N : FrobeniusAlgebra d) {W M : C} (lam : N.obj ⊗ W ⟶ W) (ι : M ⟶ W) (p : 𝟙_ C ⟶ 𝟙_ C)

/-- The action of `N` on `M ⊂ W`, landing in `W`. -/
def act : N.obj ⊗ M ⟶ W := (N.obj ◁ ι) ≫ lam

/-- The compressed left action `Γ(n ⊗ m) = p n m`. -/
def gam : N.obj ⊗ M ⟶ M := act N lam ι ≫ d.adjoint ι

/-- **The balancing projection of `Np ⊗_A M`** written through `N`: `n ⊗ m ↦ Σ n p c₁ ⊗ Γ(c₂ ⊗ m)`. -/
def balNp (Γ : N.obj ⊗ M ⟶ M) : N.obj ⊗ M ⟶ N.obj ⊗ M :=
  (N.obj ◁ (λ_ M).inv) ≫ (N.obj ◁ ((N.unit ≫ d.adjoint N.mul) ▷ M)) ≫
    (N.obj ◁ (α_ N.obj N.obj M).hom) ≫ (α_ N.obj N.obj (N.obj ⊗ M)).inv ≫
    (((unitRight p N.obj ▷ N.obj) ≫ N.mul) ▷ (N.obj ⊗ M)) ≫ (N.obj ◁ Γ)

/-- The dagger condition on a left action. -/
def LeftDagger : Prop :=
  d.adjoint lam = (λ_ W).inv ≫ ((N.unit ≫ d.adjoint N.mul) ▷ W) ≫ (α_ N.obj N.obj W).hom ≫
    (N.obj ◁ lam)

variable {N lam ι p}

/-- Left action by `p` on `X ⊗ Y` is left action on `X` whiskered by `Y`. -/
theorem unitLeft_tensor (X Y : C) : unitLeft p (X ⊗ Y) = unitLeft p X ▷ Y := by
  unfold unitLeft; monoidal

/-- Right action by `p` on `X`, whiskered by `Y`, equals left action by `p` on `Y` whiskered by
    `X`. -/
theorem unitRight_whisker (X Y : C) : unitRight p X ▷ Y = X ◁ unitLeft p Y := by
  unfold unitRight unitLeft; monoidal

/-- Right action by `p` on `X ⊗ Y` is right action on `Y` whiskered by `X`. -/
theorem unitRight_tensor (X Y : C) : unitRight p (X ⊗ Y) = X ◁ unitRight p Y := by
  unfold unitRight; monoidal

/-- **`h' act^* act = 1`**: the fullness of `p`. -/
theorem act_coiso (la : (N.mul ▷ W) ≫ lam = (α_ N.obj N.obj W).hom ≫ (N.obj ◁ lam) ≫ lam)
    (lu : (λ_ W).inv ≫ (N.unit ▷ W) ≫ lam = 𝟙 W) (ld : LeftDagger N lam)
    (range : d.adjoint ι ≫ ι = unitLeft p W) {h' : ℂ}
    (full : h' • (d.adjoint N.mul ≫ (unitRight p N.obj ▷ N.obj) ≫ N.mul) = 𝟙 N.obj) :
    h' • (d.adjoint (act N lam ι) ≫ act N lam ι) = 𝟙 W := by
  unfold LeftDagger at ld
  have e1 : d.adjoint (act N lam ι) ≫ act N lam ι =
      (λ_ W).inv ≫ ((N.unit ≫ d.adjoint N.mul ≫ (unitRight p N.obj ▷ N.obj) ≫ N.mul) ▷ W) ≫ lam := by
    unfold act
    rw [d.adjoint_comp, d.adjoint_whiskerLeft, ld]
    simp only [Category.assoc]
    calc (λ_ W).inv ≫ ((N.unit ≫ d.adjoint N.mul) ▷ W) ≫ (α_ N.obj N.obj W).hom ≫ (N.obj ◁ lam) ≫
          (N.obj ◁ d.adjoint ι) ≫ (N.obj ◁ ι) ≫ lam
        = (λ_ W).inv ≫ ((N.unit ≫ d.adjoint N.mul) ▷ W) ≫ (α_ N.obj N.obj W).hom ≫
            (N.obj ◁ (lam ≫ unitLeft p W)) ≫ lam := by
          rw [← range]; simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      _ = (λ_ W).inv ≫ ((N.unit ≫ d.adjoint N.mul) ▷ W) ≫ (α_ N.obj N.obj W).hom ≫
            (N.obj ◁ (unitLeft p N.obj ▷ W)) ≫ (N.obj ◁ lam) ≫ lam := by
          rw [← unitLeft_natural, unitLeft_tensor]; simp only [MonoidalCategory.whiskerLeft_comp,
            Category.assoc]
      _ = (λ_ W).inv ≫ ((N.unit ≫ d.adjoint N.mul) ▷ W) ≫ (((N.obj ◁ unitLeft p N.obj) ≫ N.mul) ▷ W) ≫
            lam := by
          have la' : (N.obj ◁ lam) ≫ lam = (α_ N.obj N.obj W).inv ≫ (N.mul ▷ W) ≫ lam := by
            rw [la]; simp
          rw [la']
          simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
          rw [← MonoidalCategory.associator_naturality_middle_assoc, Iso.hom_inv_id_assoc]
      _ = _ := by
          rw [← unitRight_whisker]
          simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
  have e2 : N.unit ≫ d.adjoint N.mul ≫ (unitRight p N.obj ▷ N.obj) ≫ N.mul = h'⁻¹ • N.unit := by
    by_cases hh : h' = 0
    · rw [hh, zero_smul] at full
      have := congrArg (fun f => N.unit ≫ f) full
      simp only [Limits.comp_zero, Category.comp_id] at this
      have z : N.unit = 0 := this.symm
      rw [z, Limits.zero_comp, smul_zero]
    · have := congrArg (fun f => N.unit ≫ f) full
      simp only [Linear.comp_smul, Category.comp_id] at this
      calc N.unit ≫ d.adjoint N.mul ≫ (unitRight p N.obj ▷ N.obj) ≫ N.mul
          = h'⁻¹ • (h' • (N.unit ≫ d.adjoint N.mul ≫ (unitRight p N.obj ▷ N.obj) ≫ N.mul)) := by
            rw [smul_smul, inv_mul_cancel₀ hh, one_smul]
        _ = _ := by rw [this]
  rw [e1, e2, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, smul_smul]
  by_cases hh : h' = 0
  · rw [hh, zero_smul] at full
    have z : 𝟙 N.obj = 0 := full.symm
    have : 𝟙 W = 0 := by
      rw [← lu, show N.unit = N.unit ≫ 𝟙 N.obj from (Category.comp_id _).symm, z]
      simp
    rw [this, hh, zero_mul, zero_smul]
  · rw [mul_inv_cancel₀ hh, one_smul, lu]

/-- `λ λ^* = (m^* ⊗ 1)(1 ⊗ λ)` for a left dagger action. -/
theorem lam_adj (la : (N.mul ▷ W) ≫ lam = (α_ N.obj N.obj W).hom ≫ (N.obj ◁ lam) ≫ lam)
    (ld : LeftDagger N lam) :
    lam ≫ d.adjoint lam = (d.adjoint N.mul ▷ W) ≫ (α_ N.obj N.obj W).hom ≫ (N.obj ◁ lam) := by
  unfold LeftDagger at ld
  have la' : (N.obj ◁ lam) ≫ lam = (α_ N.obj N.obj W).inv ≫ (N.mul ▷ W) ≫ lam := by rw [la]; simp
  rw [ld]
  calc lam ≫ (λ_ W).inv ≫ ((N.unit ≫ d.adjoint N.mul) ▷ W) ≫ (α_ N.obj N.obj W).hom ≫ (N.obj ◁ lam)
      = (λ_ (N.obj ⊗ W)).inv ≫ ((N.unit ≫ d.adjoint N.mul) ▷ (N.obj ⊗ W)) ≫
          (α_ N.obj N.obj (N.obj ⊗ W)).hom ≫ (N.obj ◁ ((N.obj ◁ lam) ≫ lam)) := by
        rw [MonoidalCategory.leftUnitor_inv_naturality_assoc, MonoidalCategory.whisker_exchange_assoc,
          MonoidalCategory.associator_naturality_right_assoc, MonoidalCategory.whiskerLeft_comp]
    _ = (λ_ (N.obj ⊗ W)).inv ≫ ((N.unit ≫ d.adjoint N.mul) ▷ (N.obj ⊗ W)) ≫
          (α_ N.obj N.obj (N.obj ⊗ W)).hom ≫ (N.obj ◁ ((α_ N.obj N.obj W).inv ≫ (N.mul ▷ W) ≫ lam)) := by
        rw [la']
    _ = (((λ_ N.obj).inv ≫ ((N.unit ≫ d.adjoint N.mul) ▷ N.obj) ≫ (α_ N.obj N.obj N.obj).hom ≫
          (N.obj ◁ N.mul)) ▷ W) ≫ (α_ N.obj N.obj W).hom ≫ (N.obj ◁ lam) := by monoidal
    _ = _ := by rw [copUnit_left]

/-- **`act act^* = (m^* ⊗ 1)(1 ⊗ Γ)`.** -/
theorem act_range (la : (N.mul ▷ W) ≫ lam = (α_ N.obj N.obj W).hom ≫ (N.obj ◁ lam) ≫ lam)
    (ld : LeftDagger N lam) :
    act N lam ι ≫ d.adjoint (act N lam ι) =
      (d.adjoint N.mul ▷ M) ≫ (α_ N.obj N.obj M).hom ≫ (N.obj ◁ gam N lam ι) := by
  unfold gam act
  rw [d.adjoint_comp, d.adjoint_whiskerLeft]
  calc ((N.obj ◁ ι) ≫ lam) ≫ d.adjoint lam ≫ (N.obj ◁ d.adjoint ι)
      = (N.obj ◁ ι) ≫ (lam ≫ d.adjoint lam) ≫ (N.obj ◁ d.adjoint ι) := by simp only [Category.assoc]
    _ = (N.obj ◁ ι) ≫ (d.adjoint N.mul ▷ W) ≫ (α_ N.obj N.obj W).hom ≫ (N.obj ◁ lam) ≫
          (N.obj ◁ d.adjoint ι) := by rw [lam_adj la ld]; simp only [Category.assoc]
    _ = _ := by
        rw [MonoidalCategory.whisker_exchange_assoc, MonoidalCategory.associator_naturality_right_assoc]
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- **The balancing projection of `Np ⊗_A M` is `act act^*`.** -/
theorem balNp_eq (iso : ι ≫ d.adjoint ι = 𝟙 M) (range : d.adjoint ι ≫ ι = unitLeft p W) :
    balNp N p (gam N lam ι) =
      (d.adjoint N.mul ▷ M) ≫ (α_ N.obj N.obj M).hom ≫ (N.obj ◁ gam N lam ι) := by
  have hp : (unitRight p N.obj ▷ M) ≫ gam N lam ι = gam N lam ι := by
    unfold gam act
    have e : ι ≫ unitLeft p W = ι := by rw [← range, ← Category.assoc, iso, Category.id_comp]
    rw [← Category.assoc, ← Category.assoc, ← MonoidalCategory.whisker_exchange, unitRight_whisker,
      ← MonoidalCategory.whiskerLeft_comp, e]
  have nat : unitRight p N.obj ≫ d.adjoint N.mul = d.adjoint N.mul ≫ (N.obj ◁ unitRight p N.obj) := by
    rw [unitRight_natural, unitRight_tensor]
  have hq : ∀ q : M ⟶ N.obj ⊗ (N.obj ⊗ M), (N.obj ◁ q) ≫ (α_ N.obj N.obj (N.obj ⊗ M)).inv ≫
      ((unitRight p N.obj ▷ N.obj) ▷ (N.obj ⊗ M)) =
      (unitRight p N.obj ▷ M) ≫ (N.obj ◁ q) ≫ (α_ N.obj N.obj (N.obj ⊗ M)).inv := by
    intro q
    rw [← MonoidalCategory.associator_inv_naturality_left, MonoidalCategory.whisker_exchange_assoc]
  have e0 : balNp N p (gam N lam ι) = (N.obj ◁ ((λ_ M).inv ≫ ((N.unit ≫ d.adjoint N.mul) ▷ M) ≫
      (α_ N.obj N.obj M).hom)) ≫ (α_ N.obj N.obj (N.obj ⊗ M)).inv ≫
      ((unitRight p N.obj ▷ N.obj) ▷ (N.obj ⊗ M)) ≫ (N.mul ▷ (N.obj ⊗ M)) ≫ (N.obj ◁ gam N lam ι) := by
    unfold balNp
    simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight, Category.assoc]
  calc balNp N p (gam N lam ι)
      = (unitRight p N.obj ▷ M) ≫ (((ρ_ N.obj).inv ≫ (N.obj ◁ (N.unit ≫ d.adjoint N.mul)) ≫
          (α_ N.obj N.obj N.obj).inv ≫ (N.mul ▷ N.obj)) ▷ M) ≫ (α_ N.obj N.obj M).hom ≫
          (N.obj ◁ gam N lam ι) := by
        rw [e0, reassoc_of% (hq _)]; monoidal
    _ = ((unitRight p N.obj ≫ d.adjoint N.mul) ▷ M) ≫ (α_ N.obj N.obj M).hom ≫
          (N.obj ◁ gam N lam ι) := by
        rw [copUnit_right]; simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
    _ = (d.adjoint N.mul ▷ M) ≫ (α_ N.obj N.obj M).hom ≫
          (N.obj ◁ ((unitRight p N.obj ▷ M) ≫ gam N lam ι)) := by
        rw [nat]
        simp only [MonoidalCategory.comp_whiskerRight, Category.assoc, MonoidalCategory.whiskerLeft_comp]
        rw [MonoidalCategory.associator_naturality_middle_assoc]
    _ = _ := by rw [hp]

/-- **The wire splits as `Np ⊗_A M`**: `c • act^*` is an isometry. -/
theorem wireSplit_iso (la : (N.mul ▷ W) ≫ lam = (α_ N.obj N.obj W).hom ≫ (N.obj ◁ lam) ≫ lam)
    (lu : (λ_ W).inv ≫ (N.unit ▷ W) ≫ lam = 𝟙 W) (ld : LeftDagger N lam)
    (range : d.adjoint ι ≫ ι = unitLeft p W) {h' c : ℂ}
    (full : h' • (d.adjoint N.mul ≫ (unitRight p N.obj ▷ N.obj) ≫ N.mul) = 𝟙 N.obj)
    (hc : star c * c = h') :
    (c • d.adjoint (act N lam ι)) ≫ d.adjoint (c • d.adjoint (act N lam ι)) = 𝟙 W := by
  rw [LinearMap.map_smulₛₗ, d.adjoint_adjoint]
  change (c • d.adjoint (act N lam ι)) ≫ (star c • act N lam ι) = 𝟙 W
  rw [Linear.smul_comp, Linear.comp_smul, smul_smul, mul_comm, hc]
  exact act_coiso la lu ld range full

/-- **The range of the splitting** is `h'` times the balancing projection of `Np ⊗_A M`. -/
theorem wireSplit_range (la : (N.mul ▷ W) ≫ lam = (α_ N.obj N.obj W).hom ≫ (N.obj ◁ lam) ≫ lam)
    (ld : LeftDagger N lam) (iso : ι ≫ d.adjoint ι = 𝟙 M) (range : d.adjoint ι ≫ ι = unitLeft p W)
    {h' c : ℂ} (hc : star c * c = h') :
    d.adjoint (c • d.adjoint (act N lam ι)) ≫ (c • d.adjoint (act N lam ι)) =
      h' • balNp N p (gam N lam ι) := by
  rw [LinearMap.map_smulₛₗ, d.adjoint_adjoint]
  change (star c • act N lam ι) ≫ (c • d.adjoint (act N lam ι)) = _
  rw [Linear.smul_comp, Linear.comp_smul, smul_smul, hc, act_range la ld, balNp_eq iso range]

end MoritaWire

end SymPlGH.Evaluation.Odd.Chains
