module

public import SymPlGH.Evaluation.Odd.Chains.MoritaDescent

/-!
# Passages through a balanced tensor product (in the proof of Lemma 15.16)

See Lemma 15.16.

Let `X` be a right and `Y` a left module over a special dagger Frobenius algebra `A`, and let an
object `P` pass `X`, `Y` and `A` by `βX`, `βY`, `t`, with `βX` natural for the right action and
`βY` for the left action, both twisted by `t`, and `t` natural for the unit and the coproduct of
`A`. Then the composite passage `β` of `P` through `X ⊗ Y` commutes with the balancing projection
of `X ⊗_A Y` (`balancedPass_comm`). Its restriction to a splitting of the balancing projection is a
passage through `X ⊗_A Y`, unitary when `βX`, `βY` are (`restrictSplit`, `restrictSplit_unitary`).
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

/-- The composite passage of `P` through `X ⊗ Z`: first `X`, then `Z`. -/
def pass2 {P X Z : C} (βX : P ⊗ X ⟶ X ⊗ P) (βZ : P ⊗ Z ⟶ Z ⊗ P) : P ⊗ (X ⊗ Z) ⟶ (X ⊗ Z) ⊗ P :=
  (α_ P X Z).inv ≫ (βX ▷ Z) ≫ (α_ X P Z).hom ≫ (X ◁ βZ) ≫ (α_ X Z P).inv

/-- The passage through `X ⊗ Z` is natural in `Z` for maps that commute with the passages through
    `Z` and `Z'`. -/
theorem pass2_natR {P X Z Z' : C} (βX : P ⊗ X ⟶ X ⊗ P) {βZ : P ⊗ Z ⟶ Z ⊗ P}
    {βZ' : P ⊗ Z' ⟶ Z' ⊗ P} (g : Z ⟶ Z') (h : (P ◁ g) ≫ βZ' = βZ ≫ (g ▷ P)) :
    (P ◁ (X ◁ g)) ≫ pass2 βX βZ' = pass2 βX βZ ≫ ((X ◁ g) ▷ P) := by
  unfold pass2
  calc (P ◁ (X ◁ g)) ≫ (α_ P X Z').inv ≫ (βX ▷ Z') ≫ (α_ X P Z').hom ≫ (X ◁ βZ') ≫
        (α_ X Z' P).inv
      = (α_ P X Z).inv ≫ ((P ⊗ X) ◁ g) ≫ (βX ▷ Z') ≫ (α_ X P Z').hom ≫ (X ◁ βZ') ≫
          (α_ X Z' P).inv := by
        rw [MonoidalCategory.associator_inv_naturality_right_assoc]
    _ = (α_ P X Z).inv ≫ (βX ▷ Z) ≫ (α_ X P Z).hom ≫ (X ◁ ((P ◁ g) ≫ βZ')) ≫
          (α_ X Z' P).inv := by
        rw [MonoidalCategory.whisker_exchange_assoc]; monoidal
    _ = _ := by rw [h]; monoidal

/-- The passage through `X ⊗ Z` is natural in `X` for maps commuting with the passages. -/
theorem pass2_natL {P X X' Z : C} {βX : P ⊗ X ⟶ X ⊗ P} {βX' : P ⊗ X' ⟶ X' ⊗ P}
    (βZ : P ⊗ Z ⟶ Z ⊗ P) (f : X ⟶ X') (h : (P ◁ f) ≫ βX' = βX ≫ (f ▷ P)) :
    (P ◁ (f ▷ Z)) ≫ pass2 βX' βZ = pass2 βX βZ ≫ ((f ▷ Z) ▷ P) := by
  unfold pass2
  calc (P ◁ (f ▷ Z)) ≫ (α_ P X' Z).inv ≫ (βX' ▷ Z) ≫ (α_ X' P Z).hom ≫ (X' ◁ βZ) ≫
        (α_ X' Z P).inv
      = (α_ P X Z).inv ≫ (((P ◁ f) ≫ βX') ▷ Z) ≫ (α_ X' P Z).hom ≫ (X' ◁ βZ) ≫
          (α_ X' Z P).inv := by monoidal
    _ = (α_ P X Z).inv ≫ (βX ▷ Z) ≫ (α_ X P Z).hom ≫ ((f ▷ (P ⊗ Z)) ≫ (X' ◁ βZ)) ≫
          (α_ X' Z P).inv := by rw [h]; monoidal
    _ = _ := by rw [← MonoidalCategory.whisker_exchange]; monoidal

/-- Double passages are associative up to associators. -/
theorem pass2_assoc {P X X' Z : C} (βX : P ⊗ X ⟶ X ⊗ P) (βX' : P ⊗ X' ⟶ X' ⊗ P)
    (βZ : P ⊗ Z ⟶ Z ⊗ P) :
    (P ◁ (α_ X X' Z).inv) ≫ pass2 (pass2 βX βX') βZ =
      pass2 βX (pass2 βX' βZ) ≫ ((α_ X X' Z).inv ▷ P) := by
  unfold pass2; monoidal

/-- **Data of a passage through a balanced product** (in the proof of Lemma 15.16). -/
structure BalancedPassageData (d : MonoidalDagger C) where
  A : FrobeniusAlgebra d
  P : C
  X : C
  Y : C
  ra : X ⊗ A.obj ⟶ X
  la : A.obj ⊗ Y ⟶ Y
  βX : P ⊗ X ⟶ X ⊗ P
  βY : P ⊗ Y ⟶ Y ⊗ P
  t : P ⊗ A.obj ⟶ A.obj ⊗ P
  hX : (P ◁ ra) ≫ βX = (α_ P X A.obj).inv ≫ (βX ▷ A.obj) ≫ (α_ X P A.obj).hom ≫ (X ◁ t) ≫
    (α_ X A.obj P).inv ≫ (ra ▷ P)
  hY : (P ◁ la) ≫ βY = (α_ P A.obj Y).inv ≫ (t ▷ Y) ≫ (α_ A.obj P Y).hom ≫ (A.obj ◁ βY) ≫
    (α_ A.obj Y P).inv ≫ (la ▷ P)
  t_unit : (ρ_ P).inv ≫ (P ◁ A.unit) ≫ t = (λ_ P).inv ≫ (A.unit ▷ P)
  t_comul : t ≫ (d.adjoint A.mul ▷ P) = (P ◁ d.adjoint A.mul) ≫ (α_ P A.obj A.obj).inv ≫
    (t ▷ A.obj) ≫ (α_ A.obj P A.obj).hom ≫ (A.obj ◁ t) ≫ (α_ A.obj A.obj P).inv

namespace BalancedPassageData

variable (B : BalancedPassageData d)

/-- The balancing projection of `X ⊗_A Y`. -/
def bal : B.X ⊗ B.Y ⟶ B.X ⊗ B.Y :=
  (B.X ◁ (λ_ B.Y).inv) ≫ (B.X ◁ ((B.A.unit ≫ d.adjoint B.A.mul) ▷ B.Y)) ≫
    (B.X ◁ (α_ B.A.obj B.A.obj B.Y).hom) ≫ (α_ B.X B.A.obj (B.A.obj ⊗ B.Y)).inv ≫
    (B.ra ▷ (B.A.obj ⊗ B.Y)) ≫ (B.X ◁ B.la)

/-- The composite passage of `P` through `X ⊗ Y`: first `X`, then `Y`. -/
abbrev pass : B.P ⊗ (B.X ⊗ B.Y) ⟶ (B.X ⊗ B.Y) ⊗ B.P := pass2 B.βX B.βY

/-- `P` passes the coproduct of the unit of `A` literally. -/
theorem t_copUnit : (ρ_ B.P).inv ≫ (B.P ◁ (B.A.unit ≫ d.adjoint B.A.mul)) ≫
    (α_ B.P B.A.obj B.A.obj).inv ≫ (B.t ▷ B.A.obj) ≫ (α_ B.A.obj B.P B.A.obj).hom ≫
    (B.A.obj ◁ B.t) ≫ (α_ B.A.obj B.A.obj B.P).inv =
      (λ_ B.P).inv ≫ ((B.A.unit ≫ d.adjoint B.A.mul) ▷ B.P) := by
  rw [MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc]
  rw [← B.t_comul, ← Category.assoc (B.P ◁ B.A.unit), ← Category.assoc,
    ← Category.assoc (ρ_ B.P).inv]
  simp only [Category.assoc]
  rw [reassoc_of% B.t_unit, MonoidalCategory.comp_whiskerRight]

/-- **The composite passage commutes with the balancing projection** (Proof Step 7). -/
theorem balancedPass_comm : (B.P ◁ B.bal) ≫ B.pass = B.pass ≫ (B.bal ▷ B.P) := by
  -- the passage of `P` through `A ⊗ Y` and `X ⊗ A`
  have hY' : (B.P ◁ B.la) ≫ B.βY = pass2 B.t B.βY ≫ (B.la ▷ B.P) := by
    rw [B.hY]; unfold pass2; simp only [Category.assoc]
  have hX' : (B.P ◁ B.ra) ≫ B.βX = pass2 B.βX B.t ≫ (B.ra ▷ B.P) := by
    rw [B.hX]; unfold pass2; simp only [Category.assoc]
  -- `P` passes the created coproduct literally
  have hc : (B.P ◁ ((λ_ B.Y).inv ≫ ((B.A.unit ≫ d.adjoint B.A.mul) ▷ B.Y) ≫
      (α_ B.A.obj B.A.obj B.Y).hom)) ≫ pass2 B.t (pass2 B.t B.βY) =
      B.βY ≫ (((λ_ B.Y).inv ≫ ((B.A.unit ≫ d.adjoint B.A.mul) ▷ B.Y) ≫
        (α_ B.A.obj B.A.obj B.Y).hom) ▷ B.P) := by
    have tc := B.t_copUnit
    calc (B.P ◁ ((λ_ B.Y).inv ≫ ((B.A.unit ≫ d.adjoint B.A.mul) ▷ B.Y) ≫
          (α_ B.A.obj B.A.obj B.Y).hom)) ≫ pass2 B.t (pass2 B.t B.βY)
        = ((((ρ_ B.P).inv ≫ (B.P ◁ (B.A.unit ≫ d.adjoint B.A.mul)) ≫
            (α_ B.P B.A.obj B.A.obj).inv ≫ (B.t ▷ B.A.obj) ≫ (α_ B.A.obj B.P B.A.obj).hom ≫
            (B.A.obj ◁ B.t) ≫ (α_ B.A.obj B.A.obj B.P).inv) ▷ B.Y) ≫
            (α_ (B.A.obj ⊗ B.A.obj) B.P B.Y).hom ≫ ((B.A.obj ⊗ B.A.obj) ◁ B.βY) ≫
            (α_ (B.A.obj ⊗ B.A.obj) B.Y B.P).inv ≫ ((α_ B.A.obj B.A.obj B.Y).hom ▷ B.P)) := by
          unfold pass2; monoidal
      _ = (((λ_ B.P).inv ≫ ((B.A.unit ≫ d.adjoint B.A.mul) ▷ B.P)) ▷ B.Y) ≫
            (α_ (B.A.obj ⊗ B.A.obj) B.P B.Y).hom ≫ ((B.A.obj ⊗ B.A.obj) ◁ B.βY) ≫
            (α_ (B.A.obj ⊗ B.A.obj) B.Y B.P).inv ≫ ((α_ B.A.obj B.A.obj B.Y).hom ▷ B.P) := by
          rw [tc]
      _ = (λ_ (B.P ⊗ B.Y)).inv ≫ ((B.A.unit ≫ d.adjoint B.A.mul) ▷ (B.P ⊗ B.Y)) ≫
            ((B.A.obj ⊗ B.A.obj) ◁ B.βY) ≫ (α_ (B.A.obj ⊗ B.A.obj) B.Y B.P).inv ≫
            ((α_ B.A.obj B.A.obj B.Y).hom ▷ B.P) := by monoidal
      _ = (λ_ (B.P ⊗ B.Y)).inv ≫ (𝟙_ C ◁ B.βY) ≫
            ((B.A.unit ≫ d.adjoint B.A.mul) ▷ (B.Y ⊗ B.P)) ≫
            (α_ (B.A.obj ⊗ B.A.obj) B.Y B.P).inv ≫ ((α_ B.A.obj B.A.obj B.Y).hom ▷ B.P) := by
          rw [← MonoidalCategory.whisker_exchange_assoc]
      _ = _ := by
          rw [← MonoidalCategory.leftUnitor_inv_naturality_assoc]; monoidal
  -- assemble
  have e1 : B.bal = (B.X ◁ ((λ_ B.Y).inv ≫ ((B.A.unit ≫ d.adjoint B.A.mul) ▷ B.Y) ≫
      (α_ B.A.obj B.A.obj B.Y).hom)) ≫ (α_ B.X B.A.obj (B.A.obj ⊗ B.Y)).inv ≫
      (B.ra ▷ (B.A.obj ⊗ B.Y)) ≫ (B.X ◁ B.la) := by
    unfold bal; simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [e1]
  set c₀ := (λ_ B.Y).inv ≫ ((B.A.unit ≫ d.adjoint B.A.mul) ▷ B.Y) ≫
    (α_ B.A.obj B.A.obj B.Y).hom with hc₀
  simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight, Category.assoc]
  rw [pass2_natR B.βX B.la hY', reassoc_of% (pass2_natL (pass2 B.t B.βY) B.ra hX'),
    reassoc_of% (pass2_assoc B.βX B.t (pass2 B.t B.βY)), reassoc_of% (pass2_natR B.βX c₀ hc)]

end BalancedPassageData


section Generic

variable {P X Y : C}

/-- The passage through a tensor product of two objects is unitary when both factor passages are
    unitary. -/
theorem pass2_unitary {βX : P ⊗ X ⟶ X ⊗ P} {βY : P ⊗ Y ⟶ Y ⊗ P}
    (hX : βX ≫ d.adjoint βX = 𝟙 _ ∧ d.adjoint βX ≫ βX = 𝟙 _)
    (hY : βY ≫ d.adjoint βY = 𝟙 _ ∧ d.adjoint βY ≫ βY = 𝟙 _) :
    pass2 βX βY ≫ d.adjoint (pass2 βX βY) = 𝟙 _ ∧
      d.adjoint (pass2 βX βY) ≫ pass2 βX βY = 𝟙 _ := by
  have a1 : (βX ▷ Y) ≫ (d.adjoint βX ▷ Y) = 𝟙 _ := by
    rw [← MonoidalCategory.comp_whiskerRight, hX.1, MonoidalCategory.id_whiskerRight]
  have a2 : (X ◁ βY) ≫ (X ◁ d.adjoint βY) = 𝟙 _ := by
    rw [← MonoidalCategory.whiskerLeft_comp, hY.1, MonoidalCategory.whiskerLeft_id]
  have b1 : (d.adjoint βX ▷ Y) ≫ (βX ▷ Y) = 𝟙 _ := by
    rw [← MonoidalCategory.comp_whiskerRight, hX.2, MonoidalCategory.id_whiskerRight]
  have b2 : (X ◁ d.adjoint βY) ≫ (X ◁ βY) = 𝟙 _ := by
    rw [← MonoidalCategory.whiskerLeft_comp, hY.2, MonoidalCategory.whiskerLeft_id]
  unfold pass2
  simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_associator,
    adjoint_associator_inv, Category.assoc]
  constructor
  · simp only [Iso.inv_hom_id_assoc, reassoc_of% a2, Iso.hom_inv_id_assoc, reassoc_of% a1,
      Iso.inv_hom_id]
  · simp only [Iso.hom_inv_id_assoc, reassoc_of% b1, Iso.inv_hom_id_assoc, reassoc_of% b2,
      Iso.hom_inv_id]

/-- A passage natural for the product of `A`, in the form of `Passage.MulNatural`. -/
def PassMul {A : FrobeniusAlgebra d} {Z : C} (β : A.obj ⊗ Z ⟶ Z ⊗ A.obj) : Prop :=
  (A.mul ▷ Z) ≫ β = (α_ A.obj A.obj Z).hom ≫ (A.obj ◁ β) ≫ (α_ A.obj Z A.obj).inv ≫
    (β ▷ A.obj) ≫ (α_ Z A.obj A.obj).hom ≫ (Z ◁ A.mul)

/-- A passage passing the unit of `A`, in the form of `Passage.UnitFlip`. -/
def PassUnit {A : FrobeniusAlgebra d} {Z : C} (β : A.obj ⊗ Z ⟶ Z ⊗ A.obj) : Prop :=
  (λ_ Z).inv ≫ (A.unit ▷ Z) ≫ β = (ρ_ Z).inv ≫ (Z ◁ A.unit)

/-- The passage of `A ⊗ A` through `Z`: the second factor first. -/
def passA2 {A : FrobeniusAlgebra d} {Z : C} (β : A.obj ⊗ Z ⟶ Z ⊗ A.obj) :
    (A.obj ⊗ A.obj) ⊗ Z ⟶ Z ⊗ (A.obj ⊗ A.obj) :=
  (α_ A.obj A.obj Z).hom ≫ (A.obj ◁ β) ≫ (α_ A.obj Z A.obj).inv ≫ (β ▷ A.obj) ≫
    (α_ Z A.obj A.obj).hom

/-- A passage is compatible with multiplication exactly when passing the product of `A` equals
    passing each factor and then multiplying. -/
theorem passMul_iff {A : FrobeniusAlgebra d} {Z : C} (β : A.obj ⊗ Z ⟶ Z ⊗ A.obj) :
    PassMul β ↔ (A.mul ▷ Z) ≫ β = passA2 β ≫ (Z ◁ A.mul) := by
  unfold PassMul passA2; simp only [Category.assoc]

/-- The passage of `A ⊗ A` through `X ⊗ Y` is the double passage of the passages of `A ⊗ A`. -/
theorem passA2_pass2 {A : FrobeniusAlgebra d} (βX : A.obj ⊗ X ⟶ X ⊗ A.obj)
    (βY : A.obj ⊗ Y ⟶ Y ⊗ A.obj) :
    passA2 (pass2 βX βY) = pass2 (passA2 βX) (passA2 βY) := by
  calc passA2 (pass2 βX βY)
      = ((α_ A.obj A.obj (X ⊗ Y)).hom ≫
          (A.obj ◁ ((α_ A.obj X Y).inv ≫ (βX ▷ Y) ≫ (α_ X A.obj Y).hom)) ≫
          (α_ A.obj X (A.obj ⊗ Y)).inv) ≫ ((A.obj ⊗ X) ◁ βY) ≫ (βX ▷ (Y ⊗ A.obj)) ≫
          ((α_ X A.obj (Y ⊗ A.obj)).hom ≫
          (X ◁ ((α_ A.obj Y A.obj).inv ≫ (βY ▷ A.obj) ≫ (α_ Y A.obj A.obj).hom)) ≫
          (α_ X Y (A.obj ⊗ A.obj)).inv) := by unfold passA2 pass2; monoidal
    _ = ((α_ A.obj A.obj (X ⊗ Y)).hom ≫
          (A.obj ◁ ((α_ A.obj X Y).inv ≫ (βX ▷ Y) ≫ (α_ X A.obj Y).hom)) ≫
          (α_ A.obj X (A.obj ⊗ Y)).inv) ≫ (βX ▷ (A.obj ⊗ Y)) ≫ ((X ⊗ A.obj) ◁ βY) ≫
          ((α_ X A.obj (Y ⊗ A.obj)).hom ≫
          (X ◁ ((α_ A.obj Y A.obj).inv ≫ (βY ▷ A.obj) ≫ (α_ Y A.obj A.obj).hom)) ≫
          (α_ X Y (A.obj ⊗ A.obj)).inv) := by rw [MonoidalCategory.whisker_exchange_assoc]
    _ = _ := by unfold passA2 pass2; monoidal

/-- Naturality of the composite passage in the passing object. -/
theorem pass2_natP {P' : C} {βX : P ⊗ X ⟶ X ⊗ P} {βY : P ⊗ Y ⟶ Y ⊗ P}
    {βX' : P' ⊗ X ⟶ X ⊗ P'} {βY' : P' ⊗ Y ⟶ Y ⊗ P'} (f : P ⟶ P')
    (hX : (f ▷ X) ≫ βX' = βX ≫ (X ◁ f)) (hY : (f ▷ Y) ≫ βY' = βY ≫ (Y ◁ f)) :
    (f ▷ (X ⊗ Y)) ≫ pass2 βX' βY' = pass2 βX βY ≫ ((X ⊗ Y) ◁ f) := by
  calc (f ▷ (X ⊗ Y)) ≫ pass2 βX' βY'
      = (α_ P X Y).inv ≫ (((f ▷ X) ≫ βX') ▷ Y) ≫ (α_ X P' Y).hom ≫ (X ◁ βY') ≫
          (α_ X Y P').inv := by unfold pass2; monoidal
    _ = (α_ P X Y).inv ≫ (βX ▷ Y) ≫ (α_ X P Y).hom ≫ (X ◁ ((f ▷ Y) ≫ βY')) ≫
          (α_ X Y P').inv := by rw [hX]; monoidal
    _ = _ := by rw [hY]; unfold pass2; monoidal

/-- The passage through `X ⊗ Y` is compatible with multiplication when both factor passages are. -/
theorem pass2_mul {A : FrobeniusAlgebra d} {βX : A.obj ⊗ X ⟶ X ⊗ A.obj}
    {βY : A.obj ⊗ Y ⟶ Y ⊗ A.obj} (hX : PassMul βX) (hY : PassMul βY) :
    PassMul (pass2 βX βY) := by
  rw [passMul_iff] at *
  rw [pass2_natP A.mul hX hY, passA2_pass2]

/-- The passage through `X ⊗ Y` is compatible with the unit when both factor passages are. -/
theorem pass2_unit {A : FrobeniusAlgebra d} {βX : A.obj ⊗ X ⟶ X ⊗ A.obj}
    {βY : A.obj ⊗ Y ⟶ Y ⊗ A.obj} (hX : PassUnit βX) (hY : PassUnit βY) :
    PassUnit (pass2 βX βY) := by
  unfold PassUnit at *
  calc (λ_ (X ⊗ Y)).inv ≫ (A.unit ▷ (X ⊗ Y)) ≫ pass2 βX βY
      = ((((λ_ X).inv ≫ (A.unit ▷ X) ≫ βX)) ▷ Y) ≫ (α_ X A.obj Y).hom ≫ (X ◁ βY) ≫
          (α_ X Y A.obj).inv := by unfold pass2; monoidal
    _ = (X ◁ ((λ_ Y).inv ≫ (A.unit ▷ Y) ≫ βY)) ≫ (α_ X Y A.obj).inv := by rw [hX]; monoidal
    _ = _ := by rw [hY]; monoidal

/-- **The restriction of a passage commuting with a projection** to a splitting `ι` of it. -/
def restrictSplit (d : MonoidalDagger C) {W Z : C} (ι : W ⟶ Z) (β : P ⊗ Z ⟶ Z ⊗ P) : P ⊗ W ⟶ W ⊗ P :=
  (P ◁ ι) ≫ β ≫ (d.adjoint ι ▷ P)

variable {W Z : C} (ι : W ⟶ Z) (β : P ⊗ Z ⟶ Z ⊗ P)
  (iso : ι ≫ d.adjoint ι = 𝟙 W) (comm : (P ◁ (d.adjoint ι ≫ ι)) ≫ β = β ≫ ((d.adjoint ι ≫ ι) ▷ P))

include iso comm in
/-- The restriction of a unitary passage to a split summand is unitary. -/
theorem restrictSplit_unitary (hβ : β ≫ d.adjoint β = 𝟙 _ ∧ d.adjoint β ≫ β = 𝟙 _) :
    restrictSplit d ι β ≫ d.adjoint (restrictSplit d ι β) = 𝟙 _ ∧
      d.adjoint (restrictSplit d ι β) ≫ restrictSplit d ι β = 𝟙 _ := by
  have comm' : (d.adjoint β) ≫ (P ◁ (d.adjoint ι ≫ ι)) =
      ((d.adjoint ι ≫ ι) ▷ P) ≫ d.adjoint β := by
    have := congrArg d.adjoint comm
    simpa [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_adjoint,
      Category.assoc] using this
  unfold restrictSplit
  simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_adjoint,
    Category.assoc]
  constructor
  · rw [← MonoidalCategory.comp_whiskerRight_assoc, ← reassoc_of% comm, reassoc_of% hβ.1,
      ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp]
    simp [iso]
  · rw [← MonoidalCategory.whiskerLeft_comp_assoc, reassoc_of% comm', reassoc_of% hβ.2,
      ← MonoidalCategory.comp_whiskerRight, ← MonoidalCategory.comp_whiskerRight]
    simp [iso]

end Generic

end SymPlGH.Evaluation.Odd.Chains
