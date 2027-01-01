module

public import SymPlGH.Evaluation.Symmetric.CornerLiftPoints
public import SymPlGH.Evaluation.Symmetric.CentralSuperPoints
public import SymPlGH.Evaluation.Symmetric.FermionPoints
public import SymPlGH.Decision.Spaces.Pair.CompressLetters

/-!
# Central super points from orthonormal points of the corner of a minimal unit projection

See Lemma 17.16. For a minimal self-adjoint idempotent
`o` of the unit (`o f o ∈ ℂ o`), orthonormal points and fermion arrows of the compression of a half-braided object
`N` to the corner of `o`, spanning there, lift to orthonormal points after `o`, and arrows after the action of `o` on
the fermion, spanning the points and arrows there (`cornerPointLift`; the left and right actions of `o` agree on
half-braided objects, `cproj_eq_lact`). So the central super points of `exists_centralSuperPoints` exist on the
self-adjoint ranges (`exists_centralSuperPoints_of_corner`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger
open SymPlGH.IdempotentCompletion SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {o : 𝟙_ C ⟶ 𝟙_ C} [ho : Fact (UnitProj d o)]

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

local notation "Dk" => DaggerKaroubi.monoidalDagger d
local notation "Dc" => Corner.dagger (d := d) (o := o)

/-- The corner unit absorbs the adjoint unit inclusion. -/
theorem unitK_comp_adjoint_unitι : unitK d o ≫ (Dk).adjoint (unitι o) = (Dk).adjoint (unitι o) := by
  rw [← unitι_proj, Category.assoc, unitι_iso, Category.comp_id]

/-- The scalar action of the corner unit absorbs the adjoint corner inclusion. -/
theorem lact_comp_adjoint_cmpιc (F : TargetRanges d) :
    lact (unitK d o) F ≫ (Dk).adjoint (cmpιc o F) = (Dk).adjoint (cmpιc o F) := by
  have e := congrArg (Dk).adjoint (cmpι_lact (o := o) F)
  rw [(Dk).adjoint_comp, lact_adjoint] at e
  exact e

/-- **A point after `o` of a half-braided range is the lift of its compression.** -/
theorem cornerPointLift_unit_cmp {X : TargetRanges d} (b : HalfBraiding X) (y : 𝟙_ (TargetRanges d) ⟶ X)
    (hy : unitK d o ≫ y = y) :
    cornerPointLift o (unitι o) (ObjectProperty.homMk (unitι o ≫ y ≫ (Dk).adjoint (cmpιc o X)) :
      𝟙_ (Corner d o) ⟶ cmp o X) = y := by
  change (Dk).adjoint (unitι o) ≫ (unitι o ≫ y ≫ (Dk).adjoint (cmpιc o X)) ≫ cmpιc o X = y
  have hl : y ≫ lact (unitK d o) X = y := by
    rw [← lact_natural, lact_unit, hy]
  rw [Category.assoc, Category.assoc, cmpιc_proj, cproj_eq_lact (halfBraiding_unitEnd b (unitK d o)), hl,
    ← Category.assoc, unitι_proj, hy]

/-- **An arrow after the action of `o` between half-braided ranges is the lift of its compression.** -/
theorem cornerPointLift_cmp_cmp {F X : TargetRanges d} (bF : HalfBraiding F) (b : HalfBraiding X) (y : F ⟶ X)
    (hy : lact (unitK d o) F ≫ y = y) :
    cornerPointLift o (cmpιc o F) (ObjectProperty.homMk (cmpιc o F ≫ y ≫ (Dk).adjoint (cmpιc o X)) :
      cmp o F ⟶ cmp o X) = y := by
  change (Dk).adjoint (cmpιc o F) ≫ (cmpιc o F ≫ y ≫ (Dk).adjoint (cmpιc o X)) ≫ cmpιc o X = y
  have hl : y ≫ lact (unitK d o) X = y := by rw [← lact_natural, hy]
  rw [Category.assoc, Category.assoc, cmpιc_proj, cproj_eq_lact (halfBraiding_unitEnd b (unitK d o)), hl,
    ← Category.assoc, cmpιc_proj, cproj_eq_lact (halfBraiding_unitEnd bF (unitK d o)), hy]

variable (hne : o ≠ 0) (hmin : ∀ w : 𝟙_ C ⟶ 𝟙_ C, ∃ c : ℂ, o ≫ w ≫ o = c • o)

include hne in
/-- The corner unit is nonzero. -/
theorem unitK_ne_zero : unitK d o ≠ 0 := fun h =>
  hne (congrArg (fun g : 𝟙_ (TargetRanges d) ⟶ 𝟙_ (TargetRanges d) => g.hom.f) h)

include hmin in
/-- The corner unit times a scalar of the unit is a multiple of the corner unit. -/
theorem unitK_comp_scalar (w : 𝟙_ (TargetRanges d) ⟶ 𝟙_ (TargetRanges d)) :
    ∃ s : ℂ, unitK d o ≫ w = s • unitK d o := by
  obtain ⟨c, hc⟩ := hmin w.hom.f
  refine ⟨c, DaggerKaroubi.underlying_injective _ ?_⟩
  change o ≫ w.hom.f = c • o
  have hcomm : o ≫ w.hom.f = w.hom.f ≫ o := by
    have e := rightUnitEnd_natural (X := 𝟙_ C) (Y := 𝟙_ C) w.hom.f o
    rw [rightUnitEnd_unit] at e
    exact e
  rw [← hc, ← hcomm, ← Category.assoc, ho.out.idem]

include hne hmin in
/-- **Central super points from orthonormal corner points** (Lemma 17.16): orthonormal points and
fermion arrows of the compression of `N` to the corner of a minimal `o`, spanning there, give the central super points
of `exists_centralSuperPoints` on the range of an isometry `ι` of `N`. -/
theorem exists_centralSuperPoints_of_corner
    (hTZ : ∀ t : 𝟙_ (TargetRanges d) ⟶ 𝟙_ (TargetRanges d),
      (∀ X : TargetRanges d, (λ_ X).inv ≫ (t ▷ X) ≫ (λ_ X).hom = (ρ_ X).inv ≫ (X ◁ t) ≫ (ρ_ X).hom) →
        ∃ c : ℂ, t = c • 𝟙 _)
    (hfa : ∀ {Y Z : TargetRanges d} (g : Y ⟶ Z), g ≫ (Dk).adjoint g = 0 → g = 0)
    {Nn : TargetRanges d} {bN : HalfBraiding Nn} (hbN : ∀ U, (Dk).adjoint (bN.β U).hom = (bN.β U).inv)
    {f : TargetRanges d} (ε : f ⊗ f ≅ 𝟙_ (TargetRanges d)) (B : FermionBraiding (Dk) f ε)
    (hf1 : ∀ g : 𝟙_ (TargetRanges d) ⟶ f, g = 0)
    (rN : FiniteResolution (fun b : Bool => if b then f else 𝟙_ (TargetRanges d)) Nn)
    (hspanU : ∃ (n : ℕ) (c : Fin n → (𝟙_ (TargetRanges d) ⟶ Nn)), (∀ l, CentralHom unitHB bN (c l)) ∧
      ∀ x : 𝟙_ (TargetRanges d) ⟶ Nn, ∃ w : Fin n → (𝟙_ (TargetRanges d) ⟶ 𝟙_ (TargetRanges d)),
        x = ∑ l, w l ≫ c l)
    (hspanV : ∃ (n : ℕ) (c : Fin n → (f ⟶ Nn)), (∀ l, CentralHom B.toHalfBraiding bN (c l)) ∧
      ∀ y : f ⟶ Nn, ∃ w : Fin n → (f ⟶ f), y = ∑ l, w l ≫ c l)
    {m m' : ℕ} (U' : Fin m → (𝟙_ (Corner d o) ⟶ cmp o Nn)) (V' : Fin m' → (cmp o f ⟶ cmp o Nn))
    (hU' : ∀ i i', U' i' ≫ (Dc).adjoint (U' i) = (if i = i' then (1 : ℂ) else 0) • 𝟙 _)
    (hV' : ∀ j j', V' j' ≫ (Dc).adjoint (V' j) = (if j = j' then (1 : ℂ) else 0) • 𝟙 _)
    (hsU : ∀ x : 𝟙_ (Corner d o) ⟶ cmp o Nn, ∃ a : Fin m → ℂ, x = ∑ k, a k • U' k)
    (hsV : ∀ y : cmp o f ⟶ cmp o Nn, ∃ a : Fin m' → ℂ, y = ∑ k, a k • V' k)
    {W : TargetRanges d} (ι : Nn ⟶ W) (hι : ι ≫ (Dk).adjoint ι = 𝟙 Nn) (μ : W ⊗ W ⟶ W)
    (η : 𝟙_ (TargetRanges d) ⟶ W)
    (hmul : (ι ⊗ₘ ι) ≫ μ ≫ (Dk).adjoint ι ≫ ι = (ι ⊗ₘ ι) ≫ μ) (hunit : η ≫ (Dk).adjoint ι ≫ ι = η)
    (hμ : CentralHom (tensorHB bN bN) bN ((ι ⊗ₘ ι) ≫ μ ≫ (Dk).adjoint ι))
    (hη : CentralHom unitHB bN (η ≫ (Dk).adjoint ι)) :
    ∃ (U : Fin m → (𝟙_ (TargetRanges d) ⟶ W)) (V : Fin m' → (f ⟶ W))
      (M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ) (e : Fin m ⊕ Fin m' → ℂ),
      SuperPoints (Dk) ε ((Dk).adjoint ι ≫ ι) U V μ η M e ∧
      (∀ (i : Fin m) (Y : TargetRanges d) (c : W ⊗ Y ⟶ Y ⊗ W), (ι ▷ Y) ≫ c = (bN.β Y).hom ≫ (Y ◁ ι) →
        (U i ▷ Y) ≫ c = (λ_ Y).hom ≫ (ρ_ Y).inv ≫ (Y ◁ U i)) ∧
      (∀ (j : Fin m') (Y : TargetRanges d) (c : W ⊗ Y ⟶ Y ⊗ W), (ι ▷ Y) ≫ c = (bN.β Y).hom ≫ (Y ◁ ι) →
        (V j ▷ Y) ≫ c = (B.β Y).hom ≫ (Y ◁ V j)) ∧
      (∀ g : W ⟶ W, CentralHom bN bN (ι ≫ g ≫ (Dk).adjoint ι) →
        ∀ i k, ∃ t : ℂ, U i ≫ g ≫ (Dk).adjoint (U k) = t • 𝟙 _) ∧
      (∀ g : W ⟶ W, CentralHom bN bN (ι ≫ g ≫ (Dk).adjoint ι) →
        ∀ j l, ∃ t : ℂ, V j ≫ g ≫ (Dk).adjoint (V l) = t • 𝟙 f) := by
  have hbf : cproj o f = lact (unitK d o) f :=
    cproj_eq_lact (halfBraiding_unitEnd B.toHalfBraiding (unitK d o))
  refine exists_centralSuperPoints (dK := Dk) hTZ hfa (unitK_ne_zero hne) unitK_idem unitK_adjoint
    (unitK_comp_scalar hmin) hbN ε B hf1 rN hspanU hspanV
    (fun i => cornerPointLift o (unitι o) (U' i))
    (fun i => by rw [cornerPointLift_def, ← Category.assoc, unitK_comp_adjoint_unitι])
    (fun i i' => cornerPointLift_unit_orth (U' i) (U' i') _ (hU' i i'))
    (fun y hy => ?_)
    (fun j => cornerPointLift o (cmpιc o f) (V' j))
    (fun j => by
      change lact (unitK d o) f ≫ cornerPointLift o (cmpιc o f) (V' j) = _
      rw [cornerPointLift_def, ← Category.assoc, lact_comp_adjoint_cmpιc])
    (fun j j' => by
      have e := cornerPointLift_cmp_orth (V' j) (V' j') _ (hV' j j')
      rw [hbf] at e
      exact e)
    (fun y hy => ?_) ι hι μ η hmul hunit hμ hη
  · obtain ⟨a, ha⟩ := hsU (ObjectProperty.homMk (unitι o ≫ y ≫ (Dk).adjoint (cmpιc o Nn)))
    refine ⟨a, ?_⟩
    rw [← cornerPointLift_unit_cmp bN y hy, ha, cornerPointLift_sum]
  · obtain ⟨a, ha⟩ := hsV (ObjectProperty.homMk (cmpιc o f ≫ y ≫ (Dk).adjoint (cmpιc o Nn)))
    refine ⟨a, ?_⟩
    rw [← cornerPointLift_cmp_cmp B.toHalfBraiding bN y hy, ha, cornerPointLift_sum]

end SymPlGH.Evaluation.Symmetric
