module

public import SymPlGH.Evaluation.Odd.Chains.ShoreAssembly

/-!
# The host passage from the S-host (in the proof of Lemma 15.16)

See Lemma 15.16.

The text passes `D_L` through `Z_R`; the host data `ShoreHost` take the passage of `Z` through
`calA`, the inverse. For a unitary passage `Γ : A ⊗ B → B ⊗ A` the product square of the passing
algebra `A` is the square of the inverse `Γ^*` for `A` on the other strand, and the square of `Γ`
for the product of the algebra `B` it passes through is the product square of `Γ^*` (the passing
algebra is now `B`); the same for the units. So:

* `Passage.ThroughMul`, `Passage.ThroughUnit`: the squares of a passage `Γ` of `X` through an algebra
  `B` for the product and unit of `B`;
* `Passage.reverse_mulNatural`, `Passage.reverse_unitFlip`: these give the product square and the
  unit flip of `Γ^*` for `B`;
* `Passage.reverse_throughMul`, `Passage.reverse_throughUnit`: the product square and unit flip of
  `Γ` for its passing algebra give the squares of `Γ^*` through it;
* `ShoreHost.ofPassage`: the host data from the passage `Γ` of `calA` through `Z` of the text.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure.Passage

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- The reverse of a unitary passage of `Y` through `X`: its adjoint, a passage of `X` through `Y`. -/
def reverse {X Y : C} (c : Passage d Y X) : Passage d X Y where
  map := d.adjoint c.map
  unitary_left := by rw [d.adjoint_adjoint]; exact c.unitary_right
  unitary_right := by rw [d.adjoint_adjoint]; exact c.unitary_left

/-- The square of a passage of `X` through an algebra `B` for the product of `B`. -/
def ThroughMul {X : C} (B : FrobeniusAlgebra d) (Γ : Passage d X B.obj) : Prop :=
  (X ◁ B.mul) ≫ Γ.map = (α_ X B.obj B.obj).inv ≫ (Γ.map ▷ B.obj) ≫ (α_ B.obj X B.obj).hom ≫
    (B.obj ◁ Γ.map) ≫ (α_ B.obj B.obj X).inv ≫ (B.mul ▷ X)

/-- The square of a passage of `X` through an algebra `B` for the unit of `B`. -/
def ThroughUnit {X : C} (B : FrobeniusAlgebra d) (Γ : Passage d X B.obj) : Prop :=
  (ρ_ X).inv ≫ (X ◁ B.unit) ≫ Γ.map = (λ_ X).inv ≫ (B.unit ▷ X)

/-- The double passage through `B ⊗ B` and its inverse. -/
private theorem double_inv {X Y : C} (Γ : Passage d X Y) :
    ((α_ Y Y X).hom ≫ (Y ◁ d.adjoint Γ.map) ≫ (α_ Y X Y).inv ≫ (d.adjoint Γ.map ▷ Y) ≫
      (α_ X Y Y).hom) ≫ ((α_ X Y Y).inv ≫ (Γ.map ▷ Y) ≫ (α_ Y X Y).hom ≫ (Y ◁ Γ.map) ≫
      (α_ Y Y X).inv) = 𝟙 _ := by
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← MonoidalCategory.comp_whiskerRight_assoc, Γ.unitary_right,
    MonoidalCategory.id_whiskerRight, Category.id_comp, Iso.inv_hom_id_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, Γ.unitary_right, MonoidalCategory.whiskerLeft_id,
    Category.id_comp, Iso.hom_inv_id]

private theorem double_inv' {X Y : C} (Γ : Passage d X Y) :
    ((α_ X Y Y).inv ≫ (Γ.map ▷ Y) ≫ (α_ Y X Y).hom ≫ (Y ◁ Γ.map) ≫ (α_ Y Y X).inv) ≫
      ((α_ Y Y X).hom ≫ (Y ◁ d.adjoint Γ.map) ≫ (α_ Y X Y).inv ≫ (d.adjoint Γ.map ▷ Y) ≫
      (α_ X Y Y).hom) = 𝟙 _ := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, Γ.unitary_left, MonoidalCategory.whiskerLeft_id,
    Category.id_comp, Iso.hom_inv_id_assoc, ← MonoidalCategory.comp_whiskerRight_assoc,
    Γ.unitary_left, MonoidalCategory.id_whiskerRight, Category.id_comp, Iso.inv_hom_id]

/-- **The square of `Γ` through the product of `B` is the product square of `Γ^*`.** -/
theorem reverse_mulNatural {X : C} (B : FrobeniusAlgebra d) (Γ : Passage d X B.obj)
    (h : Γ.ThroughMul B) : (Passage.reverse Γ).MulNatural B := by
  unfold ThroughMul at h
  unfold MulNatural
  change (B.mul ▷ X) ≫ d.adjoint Γ.map = (α_ B.obj B.obj X).hom ≫ (B.obj ◁ d.adjoint Γ.map) ≫
    (α_ B.obj X B.obj).inv ≫ (d.adjoint Γ.map ▷ B.obj) ≫ (α_ X B.obj B.obj).hom ≫ (X ◁ B.mul)
  set L := (α_ X B.obj B.obj).inv ≫ (Γ.map ▷ B.obj) ≫ (α_ B.obj X B.obj).hom ≫
    (B.obj ◁ Γ.map) ≫ (α_ B.obj B.obj X).inv with hL
  set L' := (α_ B.obj B.obj X).hom ≫ (B.obj ◁ d.adjoint Γ.map) ≫ (α_ B.obj X B.obj).inv ≫
    (d.adjoint Γ.map ▷ B.obj) ≫ (α_ X B.obj B.obj).hom with hL'
  have h' : (X ◁ B.mul) ≫ Γ.map = L ≫ (B.mul ▷ X) := by rw [h, hL]; simp only [Category.assoc]
  have e1 : L' ≫ L = 𝟙 _ := double_inv Γ
  calc (B.mul ▷ X) ≫ d.adjoint Γ.map = (L' ≫ L) ≫ (B.mul ▷ X) ≫ d.adjoint Γ.map := by
        rw [e1, Category.id_comp]
    _ = L' ≫ ((X ◁ B.mul) ≫ Γ.map) ≫ d.adjoint Γ.map := by
        rw [h']; simp only [Category.assoc]
    _ = _ := by rw [hL']; simp only [Category.assoc, Γ.unitary_left, Category.comp_id]

/-- **The unit square of `Γ` through `B` is the unit flip of `Γ^*`.** -/
theorem reverse_unitFlip {X : C} (B : FrobeniusAlgebra d) (Γ : Passage d X B.obj)
    (h : Γ.ThroughUnit B) : (Passage.reverse Γ).UnitFlip B := by
  unfold ThroughUnit at h
  unfold UnitFlip
  change (λ_ X).inv ≫ (B.unit ▷ X) ≫ d.adjoint Γ.map = (ρ_ X).inv ≫ (X ◁ B.unit)
  rw [← reassoc_of% h, Γ.unitary_left, Category.comp_id]

/-- **The product square of `Γ` for its passing algebra is the square of `Γ^*` through it.** -/
theorem reverse_throughMul {X : C} (B : FrobeniusAlgebra d) (Γ : Passage d B.obj X)
    (h : Γ.MulNatural B) : (Passage.reverse Γ).ThroughMul B := by
  unfold MulNatural at h
  unfold ThroughMul
  change (X ◁ B.mul) ≫ d.adjoint Γ.map = (α_ X B.obj B.obj).inv ≫ (d.adjoint Γ.map ▷ B.obj) ≫
    (α_ B.obj X B.obj).hom ≫ (B.obj ◁ d.adjoint Γ.map) ≫ (α_ B.obj B.obj X).inv ≫ (B.mul ▷ X)
  set L := (α_ B.obj B.obj X).hom ≫ (B.obj ◁ Γ.map) ≫ (α_ B.obj X B.obj).inv ≫
    (Γ.map ▷ B.obj) ≫ (α_ X B.obj B.obj).hom with hL
  set L' := (α_ X B.obj B.obj).inv ≫ (d.adjoint Γ.map ▷ B.obj) ≫ (α_ B.obj X B.obj).hom ≫
    (B.obj ◁ d.adjoint Γ.map) ≫ (α_ B.obj B.obj X).inv with hL'
  have h' : (B.mul ▷ X) ≫ Γ.map = L ≫ (X ◁ B.mul) := by rw [h, hL]; simp only [Category.assoc]
  have e1 : L' ≫ L = 𝟙 _ := by
    have := double_inv' (Passage.reverse Γ)
    simpa only [Passage.reverse, d.adjoint_adjoint] using this
  calc (X ◁ B.mul) ≫ d.adjoint Γ.map = (L' ≫ L) ≫ (X ◁ B.mul) ≫ d.adjoint Γ.map := by
        rw [e1, Category.id_comp]
    _ = L' ≫ ((B.mul ▷ X) ≫ Γ.map) ≫ d.adjoint Γ.map := by
        rw [h']; simp only [Category.assoc]
    _ = _ := by rw [hL']; simp only [Category.assoc, Γ.unitary_left, Category.comp_id]

/-- **The unit flip of `Γ` for its passing algebra is the unit square of `Γ^*` through it.** -/
theorem reverse_throughUnit {X : C} (B : FrobeniusAlgebra d) (Γ : Passage d B.obj X)
    (h : Γ.UnitFlip B) : (Passage.reverse Γ).ThroughUnit B := by
  unfold UnitFlip at h
  unfold ThroughUnit
  change (ρ_ X).inv ≫ (X ◁ B.unit) ≫ d.adjoint Γ.map = (λ_ X).inv ≫ (B.unit ▷ X)
  rw [← reassoc_of% h, Γ.unitary_left, Category.comp_id]

end SymPlGH.Evaluation.Odd.Structure.Passage

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

namespace ShoreHost

/-- **The host data from the S-host passage of the text** (Lemma 15.16): the passage `Γ` of `calA`
through `Z`, natural for the product and unit of `calA` (its passing strand) and for the product and
unit of `Z`, gives the passage `c = Γ^*` of `Z` through `calA` with its four squares. -/
def ofPassage {A : EndAlgebra d} (Z cA : FrobeniusAlgebra d) (p : 𝟙_ C ⟶ 𝟙_ C)
    (hpZ : UnitCommutes p Z.obj) (hpA : UnitCommutes p cA.obj) (s : A.M ⊗ A.Md ⟶ Z.obj)
    (sr : s ≫ d.adjoint s = 𝟙 _) (srange : d.adjoint s ≫ s = unitLeft p Z.obj)
    (smul : (s ▷ (A.M ⊗ A.Md)) ≫ (Z.obj ◁ s) ≫ Z.mul = A.mul ≫ s)
    (sunit : Z.unit ≫ d.adjoint s = A.unit) (Γ : Passage d cA.obj Z.obj)
    (Γ_Amul : Γ.MulNatural cA) (Γ_Aunit : Γ.UnitFlip cA) (Γ_Zmul : Γ.ThroughMul Z)
    (Γ_Zunit : Γ.ThroughUnit Z) (E : C) (k : E ⟶ cA.obj) (kiso : k ≫ d.adjoint k = 𝟙 E)
    (krange : d.adjoint k ≫ k = unitLeft p cA.obj) : ShoreHost A where
  Z := Z
  cA := cA
  p := p
  hpZ := hpZ
  hpA := hpA
  s := s
  sr := sr
  srange := srange
  smul := smul
  sunit := sunit
  c := Passage.reverse Γ
  c_mul := Passage.reverse_mulNatural Z Γ Γ_Zmul
  c_unit := Passage.reverse_unitFlip Z Γ Γ_Zunit
  c_Dmul := Passage.reverse_throughMul cA Γ Γ_Amul
  c_Dunit := Passage.reverse_throughUnit cA Γ Γ_Aunit
  E := E
  k := k
  kiso := kiso
  krange := krange

end ShoreHost

end SymPlGH.Evaluation.Odd.Chains
