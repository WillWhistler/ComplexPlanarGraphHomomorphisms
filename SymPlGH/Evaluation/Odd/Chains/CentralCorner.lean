module

public import SymPlGH.Evaluation.Odd.Chains.DescendedFrobenius

/-!
# Retracts and central corners of Frobenius algebras (Lemma 15.16)

See Lemma 15.16.

* `FrobeniusRetract Z`: an object `E` with `s : E → Z`, `r = s^*`, `s r = 1`, and a product and unit
  on `E` for which `r` is multiplicative, comultiplicative and unital. Then `E` is a special
  dagger Frobenius algebra (`FrobeniusRetract.alg`).
* `CentralSplit.retract`: an isometry `j : E → Z` whose range projection is central gives a
  retract, with the compressed product `(j ⊗ j) m j^*` and unit `η j^*`.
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

/-- **A Frobenius retract**: `E` retracts onto `Z` by `s`, `r = s^*`, and `r` is multiplicative,
comultiplicative and unital for a product and unit on `E`. -/
structure FrobeniusRetract (Z : FrobeniusAlgebra d) where
  E : C
  s : E ⟶ Z.obj
  mul : E ⊗ E ⟶ E
  unit : 𝟙_ C ⟶ E
  sr : s ≫ d.adjoint s = 𝟙 E
  hmul : (d.adjoint s ▷ Z.obj) ≫ (E ◁ d.adjoint s) ≫ mul = Z.mul ≫ d.adjoint s
  hcomul : d.adjoint Z.mul ≫ (d.adjoint s ▷ Z.obj) ≫ (E ◁ d.adjoint s) =
    d.adjoint s ≫ d.adjoint mul
  hunit : Z.unit ≫ d.adjoint s = unit

namespace FrobeniusRetract

variable {Z : FrobeniusAlgebra d} (R : FrobeniusRetract Z)

/-- `r = s^*`. -/
def r : Z.obj ⟶ R.E := d.adjoint R.s

/-- `r ⊗ r`. -/
def rr : Z.obj ⊗ Z.obj ⟶ R.E ⊗ R.E := (R.r ▷ Z.obj) ≫ (R.E ◁ R.r)

/-- `s ⊗ s`. -/
def ss : R.E ⊗ R.E ⟶ Z.obj ⊗ Z.obj := (R.s ▷ R.E) ≫ (Z.obj ◁ R.s)

/-- `r ⊗ r ⊗ r` on `(Z Z) Z`. -/
def r3 : (Z.obj ⊗ Z.obj) ⊗ Z.obj ⟶ (R.E ⊗ R.E) ⊗ R.E := (R.rr ▷ Z.obj) ≫ ((R.E ⊗ R.E) ◁ R.r)

/-- `s ⊗ s ⊗ s` on `(E E) E`. -/
def s3 : (R.E ⊗ R.E) ⊗ R.E ⟶ (Z.obj ⊗ Z.obj) ⊗ Z.obj := (R.ss ▷ R.E) ≫ ((Z.obj ⊗ Z.obj) ◁ R.s)

/-- The section of the retract followed by the retraction is the identity. -/
theorem sr' : R.s ≫ R.r = 𝟙 R.E := R.sr

/-- The section followed by the retraction is the identity, in composite form. -/
theorem sr'_assoc {X : C} (h : R.E ⟶ X) : R.s ≫ R.r ≫ h = h := by
  rw [← Category.assoc, R.sr', Category.id_comp]

/-- The retraction is multiplicative. -/
theorem hmul' : R.rr ≫ R.mul = Z.mul ≫ R.r := by
  unfold rr r; simp only [Category.assoc]; exact R.hmul

/-- The retraction intertwines the comultiplications. -/
theorem hcomul' : d.adjoint Z.mul ≫ R.rr = R.r ≫ d.adjoint R.mul := by
  unfold rr r; exact R.hcomul

/-- The retraction preserves the unit. -/
theorem hunit' : Z.unit ≫ R.r = R.unit := R.hunit

/-- The doubled section followed by the doubled retraction is the identity. -/
theorem ss_rr : R.ss ≫ R.rr = 𝟙 _ := by
  unfold ss rr
  simp only [Category.assoc]
  rw [← MonoidalCategory.whisker_exchange_assoc, ← MonoidalCategory.comp_whiskerRight_assoc, R.sr',
    MonoidalCategory.id_whiskerRight, Category.id_comp, ← MonoidalCategory.whiskerLeft_comp, R.sr',
    MonoidalCategory.whiskerLeft_id]

/-- Maps agreeing after the doubled retraction are equal. -/
theorem cancel2 {X : C} {f g : R.E ⊗ R.E ⟶ X} (h : R.rr ≫ f = R.rr ≫ g) : f = g := by
  calc f = (R.ss ≫ R.rr) ≫ f := by rw [R.ss_rr, Category.id_comp]
    _ = R.ss ≫ (R.rr ≫ g) := by rw [Category.assoc, h]
    _ = g := by rw [← Category.assoc, R.ss_rr, Category.id_comp]

/-- The tripled section followed by the tripled retraction is the identity. -/
theorem s3_r3 : R.s3 ≫ R.r3 = 𝟙 _ := by
  unfold s3 r3
  simp only [Category.assoc]
  rw [← MonoidalCategory.whisker_exchange_assoc, ← MonoidalCategory.comp_whiskerRight_assoc,
    R.ss_rr, MonoidalCategory.id_whiskerRight, Category.id_comp,
    ← MonoidalCategory.whiskerLeft_comp, R.sr', MonoidalCategory.whiskerLeft_id]

/-- Maps agreeing after the tripled retraction are equal. -/
theorem cancel3 {X : C} {f g : (R.E ⊗ R.E) ⊗ R.E ⟶ X} (h : R.r3 ≫ f = R.r3 ≫ g) : f = g := by
  calc f = (R.s3 ≫ R.r3) ≫ f := by rw [R.s3_r3, Category.id_comp]
    _ = R.s3 ≫ (R.r3 ≫ g) := by rw [Category.assoc, h]
    _ = g := by rw [← Category.assoc, R.s3_r3, Category.id_comp]

/-- The tripled retraction carries the left-bracketed product to that of `Z`. -/
theorem r3_mulLeft : R.r3 ≫ (R.mul ▷ R.E) ≫ R.mul = (Z.mul ▷ Z.obj) ≫ Z.mul ≫ R.r := by
  calc R.r3 ≫ (R.mul ▷ R.E) ≫ R.mul
      = ((R.rr ≫ R.mul) ▷ Z.obj) ≫ (R.E ◁ R.r) ≫ R.mul := by
        unfold r3
        simp only [Category.assoc, MonoidalCategory.comp_whiskerRight]
        rw [MonoidalCategory.whisker_exchange_assoc]
    _ = (Z.mul ▷ Z.obj) ≫ R.rr ≫ R.mul := by
        conv_lhs => rw [R.hmul', MonoidalCategory.comp_whiskerRight]
        unfold rr; simp only [Category.assoc]
    _ = _ := by rw [R.hmul']

/-- The tripled retraction carries the right-bracketed product to that of `Z`. -/
theorem r3_mulRight : R.r3 ≫ (α_ R.E R.E R.E).hom ≫ (R.E ◁ R.mul) ≫ R.mul =
    (α_ Z.obj Z.obj Z.obj).hom ≫ (Z.obj ◁ Z.mul) ≫ Z.mul ≫ R.r := by
  calc R.r3 ≫ (α_ R.E R.E R.E).hom ≫ (R.E ◁ R.mul) ≫ R.mul
      = (α_ Z.obj Z.obj Z.obj).hom ≫ (R.r ▷ (Z.obj ⊗ Z.obj)) ≫ (R.E ◁ (R.rr ≫ R.mul)) ≫ R.mul := by
        unfold r3 rr; simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]; monoidal
    _ = (α_ Z.obj Z.obj Z.obj).hom ≫ (R.r ▷ (Z.obj ⊗ Z.obj)) ≫ (R.E ◁ Z.mul) ≫
          (R.E ◁ R.r) ≫ R.mul := by
        rw [R.hmul', MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = (α_ Z.obj Z.obj Z.obj).hom ≫ (Z.obj ◁ Z.mul) ≫ R.rr ≫ R.mul := by
        rw [← MonoidalCategory.whisker_exchange_assoc]; unfold rr; simp only [Category.assoc]
    _ = _ := by rw [R.hmul']

/-- The multiplication of the retract is associative. -/
theorem mul_assoc' : (R.mul ▷ R.E) ≫ R.mul = (α_ R.E R.E R.E).hom ≫ (R.E ◁ R.mul) ≫ R.mul := by
  apply R.cancel3
  rw [R.r3_mulLeft, R.r3_mulRight, ← Category.assoc (Z.mul ▷ Z.obj), Z.mul_assoc]
  simp only [Category.assoc]

/-- The unit of the retract is a left unit. -/
theorem unit_mul' : (λ_ R.E).inv ≫ (R.unit ▷ R.E) ≫ R.mul = 𝟙 R.E := by
  calc (λ_ R.E).inv ≫ (R.unit ▷ R.E) ≫ R.mul
      = (R.s ≫ R.r) ≫ (λ_ R.E).inv ≫ (R.unit ▷ R.E) ≫ R.mul := by rw [R.sr', Category.id_comp]
    _ = R.s ≫ (λ_ Z.obj).inv ≫ (𝟙_ C ◁ R.r) ≫ (R.unit ▷ R.E) ≫ R.mul := by
        rw [Category.assoc, MonoidalCategory.leftUnitor_inv_naturality_assoc]
    _ = R.s ≫ (λ_ Z.obj).inv ≫ (R.unit ▷ Z.obj) ≫ (R.E ◁ R.r) ≫ R.mul := by
        rw [MonoidalCategory.whisker_exchange_assoc]
    _ = R.s ≫ (λ_ Z.obj).inv ≫ (Z.unit ▷ Z.obj) ≫ R.rr ≫ R.mul := by
        rw [← R.hunit', MonoidalCategory.comp_whiskerRight]; unfold rr; simp only [Category.assoc]
    _ = 𝟙 R.E := by rw [R.hmul', reassoc_of% Z.unit_mul, R.sr']

/-- The unit of the retract is a right unit. -/
theorem mul_unit' : (ρ_ R.E).inv ≫ (R.E ◁ R.unit) ≫ R.mul = 𝟙 R.E := by
  calc (ρ_ R.E).inv ≫ (R.E ◁ R.unit) ≫ R.mul
      = (R.s ≫ R.r) ≫ (ρ_ R.E).inv ≫ (R.E ◁ R.unit) ≫ R.mul := by rw [R.sr', Category.id_comp]
    _ = R.s ≫ (ρ_ Z.obj).inv ≫ (R.r ▷ 𝟙_ C) ≫ (R.E ◁ R.unit) ≫ R.mul := by
        rw [Category.assoc, MonoidalCategory.rightUnitor_inv_naturality_assoc]
    _ = R.s ≫ (ρ_ Z.obj).inv ≫ (Z.obj ◁ R.unit) ≫ (R.r ▷ R.E) ≫ R.mul := by
        rw [← MonoidalCategory.whisker_exchange_assoc]
    _ = R.s ≫ (ρ_ Z.obj).inv ≫ (Z.obj ◁ Z.unit) ≫ R.rr ≫ R.mul := by
        rw [← R.hunit', MonoidalCategory.whiskerLeft_comp]; unfold rr; simp only [Category.assoc]
        rw [MonoidalCategory.whisker_exchange_assoc]
    _ = 𝟙 R.E := by rw [R.hmul', reassoc_of% Z.mul_unit, R.sr']

/-- The retract is special: the adjoint of the multiplication is an isometry. -/
theorem special' : d.adjoint R.mul ≫ R.mul = 𝟙 R.E := by
  calc d.adjoint R.mul ≫ R.mul = R.s ≫ (R.r ≫ d.adjoint R.mul) ≫ R.mul := by
        rw [Category.assoc, R.sr'_assoc]
    _ = R.s ≫ d.adjoint Z.mul ≫ R.rr ≫ R.mul := by
        rw [← R.hcomul']; simp only [Category.assoc]
    _ = 𝟙 R.E := by rw [R.hmul', reassoc_of% Z.special, R.sr']

/-- The retract satisfies the Frobenius law. -/
theorem frobenius' : (R.E ◁ d.adjoint R.mul) ≫ (α_ R.E R.E R.E).inv ≫ (R.mul ▷ R.E) =
    R.mul ≫ d.adjoint R.mul := by
  apply R.cancel2
  calc R.rr ≫ (R.E ◁ d.adjoint R.mul) ≫ (α_ R.E R.E R.E).inv ≫ (R.mul ▷ R.E)
      = (R.r ▷ Z.obj) ≫ (R.E ◁ (R.r ≫ d.adjoint R.mul)) ≫ (α_ R.E R.E R.E).inv ≫
          (R.mul ▷ R.E) := by
        unfold rr; simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = (R.r ▷ Z.obj) ≫ (R.E ◁ (d.adjoint Z.mul ≫ R.rr)) ≫ (α_ R.E R.E R.E).inv ≫
          (R.mul ▷ R.E) := by rw [R.hcomul']
    _ = (Z.obj ◁ d.adjoint Z.mul) ≫ (α_ Z.obj Z.obj Z.obj).inv ≫ ((R.rr ≫ R.mul) ▷ Z.obj) ≫
          (R.E ◁ R.r) := by
        unfold rr
        simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight,
          Category.assoc]
        rw [← MonoidalCategory.whisker_exchange_assoc,
          whisker_exchange_pair R.mul R.r]
        monoidal
    _ = (Z.obj ◁ d.adjoint Z.mul) ≫ (α_ Z.obj Z.obj Z.obj).inv ≫ (Z.mul ▷ Z.obj) ≫ R.rr := by
        rw [R.hmul', MonoidalCategory.comp_whiskerRight]; unfold rr; simp only [Category.assoc]
    _ = Z.mul ≫ d.adjoint Z.mul ≫ R.rr := by
        rw [← Category.assoc (α_ _ _ _).inv, ← Category.assoc (Z.obj ◁ _), Z.frobenius,
          Category.assoc]
    _ = R.rr ≫ R.mul ≫ d.adjoint R.mul := by
        rw [R.hcomul', ← Category.assoc Z.mul, ← R.hmul']; simp only [Category.assoc]

/-- **The retract is a special dagger Frobenius algebra.** -/
def alg : FrobeniusAlgebra d where
  obj := R.E
  mul := R.mul
  unit := R.unit
  mul_assoc := R.mul_assoc'
  unit_mul := R.unit_mul'
  mul_unit := R.mul_unit'
  special := R.special'
  frobenius := R.frobenius'

end FrobeniusRetract

/-- **A corner of a Frobenius algebra at a central projection**, given by an isometry onto it. -/
structure CentralSplit (Z : FrobeniusAlgebra d) where
  E : C
  j : E ⟶ Z.obj
  iso : j ≫ d.adjoint j = 𝟙 E
  central_left : ((d.adjoint j ≫ j) ▷ Z.obj) ≫ Z.mul = Z.mul ≫ (d.adjoint j ≫ j)
  central_right : (Z.obj ◁ (d.adjoint j ≫ j)) ≫ Z.mul = Z.mul ≫ (d.adjoint j ≫ j)

namespace CentralSplit

variable {Z : FrobeniusAlgebra d} (S : CentralSplit Z)

/-- The range projection of the isometry `S.j` is idempotent. -/
theorem π_idem : (d.adjoint S.j ≫ S.j) ≫ (d.adjoint S.j ≫ S.j) = d.adjoint S.j ≫ S.j := by
  simp only [Category.assoc]; rw [reassoc_of% S.iso]

/-- The range projection of `S.j` absorbs the adjoint of `S.j`. -/
theorem π_adj : (d.adjoint S.j ≫ S.j) ≫ d.adjoint S.j = d.adjoint S.j := by
  rw [Category.assoc, S.iso, Category.comp_id]

/-- The compressed product `(j ⊗ j) m j^*`. -/
def mul : S.E ⊗ S.E ⟶ S.E := (S.j ▷ S.E) ≫ (Z.obj ◁ S.j) ≫ Z.mul ≫ d.adjoint S.j

/-- The compressed unit `η j^*`. -/
def unit : 𝟙_ C ⟶ S.E := Z.unit ≫ d.adjoint S.j

/-- The multiplication of `Z` maps the product of two corners into the corner. -/
theorem pp_mul : ((d.adjoint S.j ≫ S.j) ▷ Z.obj) ≫ (Z.obj ◁ (d.adjoint S.j ≫ S.j)) ≫ Z.mul =
    Z.mul ≫ (d.adjoint S.j ≫ S.j) := by
  rw [S.central_right, ← Category.assoc, S.central_left, Category.assoc, S.π_idem]

/-- The range projection of `S.j` passes through the comultiplication. -/
theorem comul_pi : (d.adjoint S.j ≫ S.j) ≫ d.adjoint Z.mul =
    d.adjoint Z.mul ≫ ((d.adjoint S.j ≫ S.j) ▷ Z.obj) := by
  have h := congrArg d.adjoint S.central_left
  simp only [d.adjoint_comp, d.adjoint_whiskerRight, d.adjoint_adjoint, Category.assoc] at h
  simp only [Category.assoc]
  exact h.symm

/-- **The corner is a Frobenius retract.** -/
def retract : FrobeniusRetract Z where
  E := S.E
  s := S.j
  mul := S.mul
  unit := S.unit
  sr := S.iso
  hmul := by
    unfold mul
    calc (d.adjoint S.j ▷ Z.obj) ≫ (S.E ◁ d.adjoint S.j) ≫ (S.j ▷ S.E) ≫ (Z.obj ◁ S.j) ≫ Z.mul ≫
          d.adjoint S.j
        = ((d.adjoint S.j ≫ S.j) ▷ Z.obj) ≫ (Z.obj ◁ (d.adjoint S.j ≫ S.j)) ≫ Z.mul ≫
          d.adjoint S.j := by
          rw [MonoidalCategory.whisker_exchange_assoc]
          simp only [MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
            Category.assoc]
      _ = Z.mul ≫ d.adjoint S.j := by
          rw [← Category.assoc (Z.obj ◁ _), ← Category.assoc]
          rw [S.pp_mul, Category.assoc, S.π_adj]
  hcomul := by
    unfold mul
    simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_adjoint,
      Category.assoc]
    calc d.adjoint Z.mul ≫ (d.adjoint S.j ▷ Z.obj) ≫ (S.E ◁ d.adjoint S.j)
        = (d.adjoint Z.mul ≫ ((d.adjoint S.j ≫ S.j) ▷ Z.obj)) ≫ (d.adjoint S.j ▷ Z.obj) ≫
            (S.E ◁ d.adjoint S.j) := by
          simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
          rw [← MonoidalCategory.comp_whiskerRight_assoc (S.j) (d.adjoint S.j), S.iso,
            MonoidalCategory.id_whiskerRight, Category.id_comp]
      _ = d.adjoint S.j ≫ S.j ≫ d.adjoint Z.mul ≫ (Z.obj ◁ d.adjoint S.j) ≫
            (d.adjoint S.j ▷ S.E) := by
          rw [← S.comul_pi]
          simp only [Category.assoc]
          rw [MonoidalCategory.whisker_exchange]
  hunit := rfl

end CentralSplit

end SymPlGH.Evaluation.Odd.Chains
