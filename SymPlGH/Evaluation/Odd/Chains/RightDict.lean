module

public import SymPlGH.Evaluation.Odd.Chains.RightCancel
public import SymPlGH.Evaluation.Odd.Chains.MoritaTransport

/-!
# The right action read through a dictionary (Section 15)

Lemma 15.16 and its proof (there is a unique unitary `b : P N → N P` with `χ(I ⊗ r) = (r ⊗ I)(I ⊗ b)(χ ⊗ I)`
on `P_p M N`, `r` the right action of `N` on `M`, and `b` is natural for the product, unit and dagger
Frobenius structure of `N` and of `P`: from `r(r ⊗ I) = r(I ⊗ μ_N)`, `r(I ⊗ η_N) = I` and uniqueness,
`b(I ⊗ μ_N) = (μ_N ⊗ I)(I ⊗ b)(b ⊗ I)` and `b(x ⊗ 1) = 1 ⊗ x`; `χ` is natural for the structure of `P` and `r`
acts on the `M` factor only, so the same uniqueness gives the squares for the product, unit and coproduct of
`P`).

For a dictionary `u : Y ⊗ M ⟶ M ⊗ X` (`MoritaTransport.lean`) a twist `b : X ⊗ N ⟶ N ⊗ X` reads
the right action through `u` (`RightMorita.RAct`) when `u (1_Y ⊗ r) = (r ⊗ 1)(1_M ⊗ b)(u ⊗ 1_N)`.

* `RAct.tens`, `RAct.unitDict`: twists tensor along with dictionaries.
* `RAct.transfer`: if `g` corresponds to `f` across two unitary dictionaries with twists `b₁`, `b₂`,
  then `(f ⊗ 1) b₂ = b₁ (1 ⊗ f)`: the twists are natural for every map read through the dictionary
  (the squares for the structure of `P`).
* `RAct.mul_nat`, `RAct.unit_nat`: the twist is natural for the product and the unit of `N`.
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

namespace RightMorita

variable (R : RightMorita d)

/-- A right action of `N` read through a dictionary `u : Y ⊗ M ⟶ M ⊗ X` with the twist
`b : X ⊗ N ⟶ N ⊗ X`: `u (1_Y ⊗ r) = (r ⊗ 1)(1_M ⊗ b)(u ⊗ 1_N)`. -/
def RAct {Y X : C} (u : Y ⊗ R.M ⟶ R.M ⊗ X) (b : X ⊗ R.N.obj ⟶ R.N.obj ⊗ X) : Prop :=
  (Y ◁ R.r) ≫ u = (α_ Y R.M R.N.obj).inv ≫ (u ▷ R.N.obj) ≫ (α_ R.M X R.N.obj).hom ≫ R.lift b

/-- The twist of a tensor product of dictionaries: the second factor first. -/
def tensTwist {X X' : C} (b : X ⊗ R.N.obj ⟶ R.N.obj ⊗ X) (b' : X' ⊗ R.N.obj ⟶ R.N.obj ⊗ X') :
    (X ⊗ X') ⊗ R.N.obj ⟶ R.N.obj ⊗ (X ⊗ X') :=
  (α_ X X' R.N.obj).hom ≫ (X ◁ b') ≫ (α_ X R.N.obj X').inv ≫ (b ▷ X') ≫ (α_ R.N.obj X X').hom

/-- The twist of the empty word. -/
def unitTwist : 𝟙_ C ⊗ R.N.obj ⟶ R.N.obj ⊗ 𝟙_ C := (λ_ R.N.obj).hom ≫ (ρ_ R.N.obj).inv

variable {R}

/-- The relation between a dictionary and a twist of the right action is preserved by tensor
    products. -/
theorem RAct.tens {Y X Y' X' : C} {u : Y ⊗ R.M ⟶ R.M ⊗ X} {u' : Y' ⊗ R.M ⟶ R.M ⊗ X'}
    {b : X ⊗ R.N.obj ⟶ R.N.obj ⊗ X} {b' : X' ⊗ R.N.obj ⟶ R.N.obj ⊗ X'}
    (h : R.RAct u b) (h' : R.RAct u' b') : R.RAct (MoritaDict.tens u u') (R.tensTwist b b') := by
  unfold RAct at *
  calc ((Y ⊗ Y') ◁ R.r) ≫ MoritaDict.tens u u'
      = (α_ Y Y' (R.M ⊗ R.N.obj)).hom ≫ (Y ◁ ((Y' ◁ R.r) ≫ u')) ≫ (α_ Y R.M X').inv ≫
          (u ▷ X') ≫ (α_ R.M X X').hom := by unfold MoritaDict.tens; monoidal
    _ = (α_ Y Y' (R.M ⊗ R.N.obj)).hom ≫ (Y ◁ ((α_ Y' R.M R.N.obj).inv ≫ (u' ▷ R.N.obj) ≫
          (α_ R.M X' R.N.obj).hom ≫ R.lift b')) ≫ (α_ Y R.M X').inv ≫
          (u ▷ X') ≫ (α_ R.M X X').hom := by rw [h']
    _ = (α_ Y Y' (R.M ⊗ R.N.obj)).hom ≫ (Y ◁ ((α_ Y' R.M R.N.obj).inv ≫ (u' ▷ R.N.obj) ≫
          (α_ R.M X' R.N.obj).hom ≫ (R.M ◁ b'))) ≫ (Y ◁ (α_ R.M R.N.obj X').inv) ≫
          (α_ Y (R.M ⊗ R.N.obj) X').inv ≫ (((Y ◁ R.r) ≫ u) ▷ X') ≫ (α_ R.M X X').hom := by
        unfold lift; monoidal
    _ = (α_ Y Y' (R.M ⊗ R.N.obj)).hom ≫ (Y ◁ ((α_ Y' R.M R.N.obj).inv ≫ (u' ▷ R.N.obj) ≫
          (α_ R.M X' R.N.obj).hom ≫ (R.M ◁ b'))) ≫ (Y ◁ (α_ R.M R.N.obj X').inv) ≫
          (α_ Y (R.M ⊗ R.N.obj) X').inv ≫ (((α_ Y R.M R.N.obj).inv ≫ (u ▷ R.N.obj) ≫
          (α_ R.M X R.N.obj).hom ≫ R.lift b) ▷ X') ≫ (α_ R.M X X').hom := by rw [h]
    _ = ((α_ Y Y' (R.M ⊗ R.N.obj)).hom ≫ (Y ◁ ((α_ Y' R.M R.N.obj).inv ≫ (u' ▷ R.N.obj) ≫
          (α_ R.M X' R.N.obj).hom)) ≫ (α_ Y R.M (X' ⊗ R.N.obj)).inv) ≫
          ((Y ⊗ R.M) ◁ b') ≫ (u ▷ (R.N.obj ⊗ X')) ≫
          ((α_ (R.M ⊗ X) R.N.obj X').inv ≫ (((α_ R.M X R.N.obj).hom ≫ R.lift b) ▷ X') ≫
          (α_ R.M X X').hom) := by monoidal
    _ = ((α_ Y Y' (R.M ⊗ R.N.obj)).hom ≫ (Y ◁ ((α_ Y' R.M R.N.obj).inv ≫ (u' ▷ R.N.obj) ≫
          (α_ R.M X' R.N.obj).hom)) ≫ (α_ Y R.M (X' ⊗ R.N.obj)).inv) ≫
          (u ▷ (X' ⊗ R.N.obj)) ≫ ((R.M ⊗ X) ◁ b') ≫
          ((α_ (R.M ⊗ X) R.N.obj X').inv ≫ (((α_ R.M X R.N.obj).hom ≫ R.lift b) ▷ X') ≫
          (α_ R.M X X').hom) := by rw [MonoidalCategory.whisker_exchange_assoc]
    _ = (α_ (Y ⊗ Y') R.M R.N.obj).inv ≫ (MoritaDict.tens u u' ▷ R.N.obj) ≫
          (α_ R.M (X ⊗ X') R.N.obj).hom ≫ R.lift (R.tensTwist b b') := by
        unfold MoritaDict.tens tensTwist lift; monoidal

/-- The unit dictionary is related to the unit twist. -/
theorem RAct.unitDict : R.RAct (MoritaDict.unitDict R.M) R.unitTwist := by
  unfold RAct MoritaDict.unitDict unitTwist lift; monoidal

/-- **Twists are natural for the maps read through the dictionary** (Proof Step 6: by the same
uniqueness the squares hold for the product, unit and coproduct of `P`). -/
theorem RAct.transfer {Y₁ X₁ Y₂ X₂ : C} {u₁ : Y₁ ⊗ R.M ⟶ R.M ⊗ X₁} {u₂ : Y₂ ⊗ R.M ⟶ R.M ⊗ X₂}
    {g : Y₁ ⟶ Y₂} {f : X₁ ⟶ X₂} {b₁ : X₁ ⊗ R.N.obj ⟶ R.N.obj ⊗ X₁}
    {b₂ : X₂ ⊗ R.N.obj ⟶ R.N.obj ⊗ X₂} (hu : MoritaDict.Unitary d u₁)
    (hr : MoritaDict.Rel u₁ u₂ g f) (h₁ : R.RAct u₁ b₁) (h₂ : R.RAct u₂ b₂) :
    (f ▷ R.N.obj) ≫ b₂ = b₁ ≫ (R.N.obj ◁ f) := by
  unfold RAct at h₁ h₂
  unfold MoritaDict.Rel at hr
  apply R.lift_injective
  have V : ∀ {Z : C} (a b : R.M ⊗ (X₁ ⊗ R.N.obj) ⟶ Z),
      (α_ Y₁ R.M R.N.obj).inv ≫ (u₁ ▷ R.N.obj) ≫ (α_ R.M X₁ R.N.obj).hom ≫ a =
        (α_ Y₁ R.M R.N.obj).inv ≫ (u₁ ▷ R.N.obj) ≫ (α_ R.M X₁ R.N.obj).hom ≫ b → a = b := by
    intro Z a b e
    have e' := congrArg (fun t => (α_ R.M X₁ R.N.obj).inv ≫ (d.adjoint u₁ ▷ R.N.obj) ≫
      (α_ Y₁ R.M R.N.obj).hom ≫ t) e
    simp only [Iso.hom_inv_id_assoc, ← MonoidalCategory.comp_whiskerRight_assoc, hu.2,
      MonoidalCategory.id_whiskerRight, Category.id_comp, Iso.inv_hom_id_assoc] at e'
    exact e'
  apply V
  rw [← R.lift_postcomp, ← R.lift_precomp]
  calc (α_ Y₁ R.M R.N.obj).inv ≫ (u₁ ▷ R.N.obj) ≫ (α_ R.M X₁ R.N.obj).hom ≫
        (R.M ◁ (f ▷ R.N.obj)) ≫ R.lift b₂
      = (α_ Y₁ R.M R.N.obj).inv ≫ (((u₁ ≫ (R.M ◁ f))) ▷ R.N.obj) ≫
          (α_ R.M X₂ R.N.obj).hom ≫ R.lift b₂ := by monoidal
    _ = (α_ Y₁ R.M R.N.obj).inv ≫ (((g ▷ R.M) ≫ u₂) ▷ R.N.obj) ≫
          (α_ R.M X₂ R.N.obj).hom ≫ R.lift b₂ := by rw [hr]
    _ = (g ▷ (R.M ⊗ R.N.obj)) ≫ (α_ Y₂ R.M R.N.obj).inv ≫ (u₂ ▷ R.N.obj) ≫
          (α_ R.M X₂ R.N.obj).hom ≫ R.lift b₂ := by monoidal
    _ = (Y₁ ◁ R.r) ≫ (g ▷ R.M) ≫ u₂ := by
        rw [← h₂, ← MonoidalCategory.whisker_exchange_assoc]
    _ = (Y₁ ◁ R.r) ≫ u₁ ≫ (R.M ◁ f) := by rw [hr]
    _ = _ := by rw [reassoc_of% h₁]

/-- **The twist is natural for the product of `N`** (Proof Step 6). -/
theorem RAct.mul_nat {Y X : C} {u : Y ⊗ R.M ⟶ R.M ⊗ X} {b : X ⊗ R.N.obj ⟶ R.N.obj ⊗ X}
    (hu : MoritaDict.Unitary d u) (h : R.RAct u b) :
    (X ◁ R.N.mul) ≫ b = (α_ X R.N.obj R.N.obj).inv ≫ (b ▷ R.N.obj) ≫
      (α_ R.N.obj X R.N.obj).hom ≫ (R.N.obj ◁ b) ≫ (α_ R.N.obj R.N.obj X).inv ≫
        (R.N.mul ▷ X) := by
  unfold RAct at h
  have ra := R.r_assoc
  apply R.lift_injective
  have V : ∀ {Z : C} (a b : R.M ⊗ (X ⊗ (R.N.obj ⊗ R.N.obj)) ⟶ Z),
      (α_ Y R.M (R.N.obj ⊗ R.N.obj)).inv ≫ (u ▷ (R.N.obj ⊗ R.N.obj)) ≫
        (α_ R.M X (R.N.obj ⊗ R.N.obj)).hom ≫ a =
      (α_ Y R.M (R.N.obj ⊗ R.N.obj)).inv ≫ (u ▷ (R.N.obj ⊗ R.N.obj)) ≫
        (α_ R.M X (R.N.obj ⊗ R.N.obj)).hom ≫ b → a = b := by
    intro Z a b e
    have e' := congrArg (fun t => (α_ R.M X (R.N.obj ⊗ R.N.obj)).inv ≫
      (d.adjoint u ▷ (R.N.obj ⊗ R.N.obj)) ≫ (α_ Y R.M (R.N.obj ⊗ R.N.obj)).hom ≫ t) e
    simp only [Iso.hom_inv_id_assoc, ← MonoidalCategory.comp_whiskerRight_assoc, hu.2,
      MonoidalCategory.id_whiskerRight, Category.id_comp, Iso.inv_hom_id_assoc] at e'
    exact e'
  apply V
  have hb : (α_ Y R.M R.N.obj).inv ≫ (u ▷ R.N.obj) ≫ (α_ R.M X R.N.obj).hom ≫ R.lift b =
      (Y ◁ R.r) ≫ u := h.symm
  calc (α_ Y R.M (R.N.obj ⊗ R.N.obj)).inv ≫ (u ▷ (R.N.obj ⊗ R.N.obj)) ≫
        (α_ R.M X (R.N.obj ⊗ R.N.obj)).hom ≫ R.lift ((X ◁ R.N.mul) ≫ b)
      = (Y ◁ (R.M ◁ R.N.mul)) ≫ ((α_ Y R.M R.N.obj).inv ≫ (u ▷ R.N.obj) ≫
          (α_ R.M X R.N.obj).hom ≫ R.lift b) := by
        have ex : (α_ Y R.M (R.N.obj ⊗ R.N.obj)).inv ≫ (u ▷ (R.N.obj ⊗ R.N.obj)) ≫
            (α_ R.M X (R.N.obj ⊗ R.N.obj)).hom ≫ (R.M ◁ (X ◁ R.N.mul)) =
            (Y ◁ (R.M ◁ R.N.mul)) ≫ (α_ Y R.M R.N.obj).inv ≫ (u ▷ R.N.obj) ≫
              (α_ R.M X R.N.obj).hom := by
          calc (α_ Y R.M (R.N.obj ⊗ R.N.obj)).inv ≫ (u ▷ (R.N.obj ⊗ R.N.obj)) ≫
                (α_ R.M X (R.N.obj ⊗ R.N.obj)).hom ≫ (R.M ◁ (X ◁ R.N.mul))
              = (α_ Y R.M (R.N.obj ⊗ R.N.obj)).inv ≫ (u ▷ (R.N.obj ⊗ R.N.obj)) ≫
                  ((R.M ⊗ X) ◁ R.N.mul) ≫ (α_ R.M X R.N.obj).hom := by monoidal
            _ = (α_ Y R.M (R.N.obj ⊗ R.N.obj)).inv ≫ ((Y ⊗ R.M) ◁ R.N.mul) ≫
                  (u ▷ R.N.obj) ≫ (α_ R.M X R.N.obj).hom := by
                rw [← MonoidalCategory.whisker_exchange_assoc]
            _ = _ := by monoidal
        rw [← R.lift_precomp, reassoc_of% ex]
    _ = (Y ◁ ((R.M ◁ R.N.mul) ≫ R.r)) ≫ u := by
        rw [hb, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = (Y ◁ ((α_ R.M R.N.obj R.N.obj).inv ≫ (R.r ▷ R.N.obj))) ≫ (Y ◁ R.r) ≫ u := by
        rw [ra]; simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = (Y ◁ ((α_ R.M R.N.obj R.N.obj).inv ≫ (R.r ▷ R.N.obj))) ≫ (α_ Y R.M R.N.obj).inv ≫
          (u ▷ R.N.obj) ≫ (α_ R.M X R.N.obj).hom ≫ R.lift b := by rw [hb]
    _ = (Y ◁ (α_ R.M R.N.obj R.N.obj).inv) ≫ (α_ Y (R.M ⊗ R.N.obj) R.N.obj).inv ≫
          ((((Y ◁ R.r) ≫ u)) ▷ R.N.obj) ≫ (α_ R.M X R.N.obj).hom ≫ R.lift b := by monoidal
    _ = (Y ◁ (α_ R.M R.N.obj R.N.obj).inv) ≫ (α_ Y (R.M ⊗ R.N.obj) R.N.obj).inv ≫
          ((((α_ Y R.M R.N.obj).inv ≫ (u ▷ R.N.obj) ≫ (α_ R.M X R.N.obj).hom ≫ R.lift b)) ▷
            R.N.obj) ≫ (α_ R.M X R.N.obj).hom ≫ R.lift b := by rw [hb]
    _ = (α_ Y R.M (R.N.obj ⊗ R.N.obj)).inv ≫ (u ▷ (R.N.obj ⊗ R.N.obj)) ≫
          (α_ R.M X (R.N.obj ⊗ R.N.obj)).hom ≫ R.lift ((α_ X R.N.obj R.N.obj).inv ≫
            (b ▷ R.N.obj) ≫ (α_ R.N.obj X R.N.obj).hom ≫ (R.N.obj ◁ b) ≫
            (α_ R.N.obj R.N.obj X).inv ≫ (R.N.mul ▷ X)) := by
        have c := R.lift_comp ((α_ X R.N.obj R.N.obj).inv ≫ (b ▷ R.N.obj) ≫
          (α_ R.N.obj X R.N.obj).hom) b
        simp only [Category.assoc] at c
        rw [← c, ← R.lift_precomp, ← R.lift_whiskerRight]
        monoidal

/-- **The twist is natural for the unit of `N`**: `b(x ⊗ 1) = 1 ⊗ x` (Proof Step 6). -/
theorem RAct.unit_nat {Y X : C} {u : Y ⊗ R.M ⟶ R.M ⊗ X} {b : X ⊗ R.N.obj ⟶ R.N.obj ⊗ X}
    (hu : MoritaDict.Unitary d u) (h : R.RAct u b) :
    (ρ_ X).inv ≫ (X ◁ R.N.unit) ≫ b = (λ_ X).inv ≫ (R.N.unit ▷ X) := by
  unfold RAct at h
  apply R.lift_injective
  rw [R.lift_unit]
  have e : u ≫ (R.M ◁ ((ρ_ X).inv ≫ (X ◁ R.N.unit))) ≫ R.lift b = u := by
    calc u ≫ (R.M ◁ ((ρ_ X).inv ≫ (X ◁ R.N.unit))) ≫ R.lift b
        = (Y ◁ ((ρ_ R.M).inv ≫ (R.M ◁ R.N.unit))) ≫ (α_ Y R.M R.N.obj).inv ≫
            (u ▷ R.N.obj) ≫ (α_ R.M X R.N.obj).hom ≫ R.lift b := by
          have : u ≫ (R.M ◁ ((ρ_ X).inv ≫ (X ◁ R.N.unit))) =
              (Y ◁ ((ρ_ R.M).inv ≫ (R.M ◁ R.N.unit))) ≫ (α_ Y R.M R.N.obj).inv ≫
                (u ▷ R.N.obj) ≫ (α_ R.M X R.N.obj).hom := by
            have n : u ≫ (ρ_ (R.M ⊗ X)).inv ≫ ((R.M ⊗ X) ◁ R.N.unit) =
                (ρ_ (Y ⊗ R.M)).inv ≫ ((Y ⊗ R.M) ◁ R.N.unit) ≫ (u ▷ R.N.obj) := by
              rw [MonoidalCategory.rightUnitor_inv_naturality_assoc,
                MonoidalCategory.whisker_exchange]
            calc u ≫ (R.M ◁ ((ρ_ X).inv ≫ (X ◁ R.N.unit)))
                = (u ≫ (ρ_ (R.M ⊗ X)).inv ≫ ((R.M ⊗ X) ◁ R.N.unit)) ≫
                    (α_ R.M X R.N.obj).hom := by monoidal
              _ = _ := by rw [n]; monoidal
          rw [reassoc_of% this]
      _ = (Y ◁ ((ρ_ R.M).inv ≫ (R.M ◁ R.N.unit) ≫ R.r)) ≫ u := by
          rw [← h]; simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      _ = u := by rw [R.r_unit, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  have e' : R.lift ((ρ_ X).inv ≫ (X ◁ R.N.unit) ≫ b) =
      (R.M ◁ ((ρ_ X).inv ≫ (X ◁ R.N.unit))) ≫ R.lift b := by
    rw [R.lift_precomp, Category.assoc]
  rw [e']
  calc (R.M ◁ ((ρ_ X).inv ≫ (X ◁ R.N.unit))) ≫ R.lift b
      = (d.adjoint u ≫ u) ≫ (R.M ◁ ((ρ_ X).inv ≫ (X ◁ R.N.unit))) ≫ R.lift b := by
        rw [hu.2, Category.id_comp]
    _ = d.adjoint u ≫ (u ≫ (R.M ◁ ((ρ_ X).inv ≫ (X ◁ R.N.unit))) ≫ R.lift b) :=
        Category.assoc _ _ _
    _ = 𝟙 _ := by rw [e, hu.2]

end RightMorita

end SymPlGH.Evaluation.Odd.Chains
