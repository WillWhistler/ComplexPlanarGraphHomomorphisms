module

public import SymPlGH.Literature.CompactOpeningDagger
public import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# The opened category used by the odd evaluator

Section 13 (codes, the regular opening, bimodules over the regular
algebra), Lemma 13.19 and Lemma 15.16.

This is the interface on which the proof of Lemma 15.16 is stated. It records only the
structure the text uses: a `ℂ`-linear monoidal category with a dagger (`MonoidalDagger`),
the class of actual morphisms closed under the operations, special dagger
Frobenius algebras (the regular algebra, the cabled slot algebras, the neutral algebras,
the COPY of a code), bimodules over them with the balancing projection of their tensor
product, and unitary passages of codes through carriers with their naturality squares.
The coordinate opening of Section 13 (`Frames.Coord`) instantiates it.

All structures are data plus the identities as fields; no theorem here uses more.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- The actual morphisms of the opening (Lemma 13.19): a class of morphisms closed
under identities, composition, whiskering, adjoints and the coherence isomorphisms.
Finite type at each boundary is a property of this class, not of its linear span. -/
structure ActualClass (d : MonoidalDagger C) where
  actual : ∀ {X Y : C}, Set (X ⟶ Y)
  id_mem : ∀ X : C, 𝟙 X ∈ actual
  comp_mem : ∀ {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}, f ∈ actual → g ∈ actual → f ≫ g ∈ actual
  whiskerLeft_mem : ∀ (X : C) {Y Z : C} {f : Y ⟶ Z}, f ∈ actual → X ◁ f ∈ actual
  whiskerRight_mem : ∀ {X Y : C} {f : X ⟶ Y} (Z : C), f ∈ actual → f ▷ Z ∈ actual
  adjoint_mem : ∀ {X Y : C} {f : X ⟶ Y}, f ∈ actual → d.adjoint f ∈ actual
  associator_mem : ∀ X Y Z : C, (α_ X Y Z).hom ∈ actual
  leftUnitor_mem : ∀ X : C, (λ_ X).hom ∈ actual
  rightUnitor_mem : ∀ X : C, (ρ_ X).hom ∈ actual

/-- A special dagger Frobenius algebra (Section 13): unital associative product `mul`
whose adjoint is the coproduct, with `mul ∘ mul† = 1` (specialness) and the Frobenius law.
The regular algebra `K`, the cabled slot algebra `B`, the neutral algebras `N_0, N_1` and
the COPY of a code are of this kind. -/
structure FrobeniusAlgebra (d : MonoidalDagger C) where
  obj : C
  mul : obj ⊗ obj ⟶ obj
  unit : 𝟙_ C ⟶ obj
  mul_assoc : (mul ▷ obj) ≫ mul = (α_ obj obj obj).hom ≫ (obj ◁ mul) ≫ mul
  unit_mul : (λ_ obj).inv ≫ (unit ▷ obj) ≫ mul = 𝟙 obj
  mul_unit : (ρ_ obj).inv ≫ (obj ◁ unit) ≫ mul = 𝟙 obj
  special : d.adjoint mul ≫ mul = 𝟙 obj
  frobenius : (obj ◁ d.adjoint mul) ≫ (α_ obj obj obj).inv ≫ (mul ▷ obj) = mul ≫ d.adjoint mul

/-- A bimodule over two Frobenius algebras (Lemma 13.19: opened objects are bimodules over the
regular algebra; Lemma 15.16: the wire `W` over `N_0` and `N_1`). -/
structure Bimodule (d : MonoidalDagger C) (A B : FrobeniusAlgebra d) where
  obj : C
  left : A.obj ⊗ obj ⟶ obj
  right : obj ⊗ B.obj ⟶ obj
  left_assoc : (A.mul ▷ obj) ≫ left = (α_ A.obj A.obj obj).hom ≫ (A.obj ◁ left) ≫ left
  left_unit : (λ_ obj).inv ≫ (A.unit ▷ obj) ≫ left = 𝟙 obj
  right_assoc : (obj ◁ B.mul) ≫ right = (α_ obj B.obj B.obj).inv ≫ (right ▷ B.obj) ≫ right
  right_unit : (ρ_ obj).inv ≫ (obj ◁ B.unit) ≫ right = 𝟙 obj
  commute : (α_ A.obj obj B.obj).inv ≫ (left ▷ B.obj) ≫ right = (A.obj ◁ right) ≫ left

namespace Bimodule

variable {d : MonoidalDagger C} {A B E : FrobeniusAlgebra d}

/-- The balancing projection on `M ⊗ N` whose range is `M ⊗_B N` (Lemmas 13.19 and 15.16): act by the right of `M` and
the left of `N` on the two legs of
the coproduct of the unit of `B`. -/
def balancing (M : Bimodule d A B) (N : Bimodule d B E) : M.obj ⊗ N.obj ⟶ M.obj ⊗ N.obj :=
  (M.obj ◁ (λ_ N.obj).inv) ≫ (M.obj ◁ ((B.unit ≫ d.adjoint B.mul) ▷ N.obj)) ≫
    (M.obj ◁ (α_ B.obj B.obj N.obj).hom) ≫ (α_ M.obj B.obj (B.obj ⊗ N.obj)).inv ≫
      (M.right ▷ (B.obj ⊗ N.obj)) ≫ (M.obj ◁ N.left)

/-- The balanced tensor product: a splitting of the balancing projection. -/
structure BalancedTensor (M : Bimodule d A B) (N : Bimodule d B E) where
  obj : C
  inclusion : obj ⟶ M.obj ⊗ N.obj
  isometry : inclusion ≫ d.adjoint inclusion = 𝟙 obj
  range : d.adjoint inclusion ≫ inclusion = balancing M N

end Bimodule

/-- A unitary passage of an object `D` through a carrier `X` (Theorem 15.11, Lemma 15.16). -/
structure Passage (d : MonoidalDagger C) (D X : C) where
  map : D ⊗ X ⟶ X ⊗ D
  unitary_left : map ≫ d.adjoint map = 𝟙 (D ⊗ X)
  unitary_right : d.adjoint map ≫ map = 𝟙 (X ⊗ D)

namespace Passage

variable {d : MonoidalDagger C}

/-- Naturality of the passage of a Frobenius algebra for its product (Lemma 15.16, the
multiplication square): passing the product equals passing the two factors in turn. -/
def MulNatural {X : C} (A : FrobeniusAlgebra d) (P : Passage d A.obj X) : Prop :=
  (A.mul ▷ X) ≫ P.map =
    (α_ A.obj A.obj X).hom ≫ (A.obj ◁ P.map) ≫ (α_ A.obj X A.obj).inv ≫ (P.map ▷ A.obj) ≫
      (α_ X A.obj A.obj).hom ≫ (X ◁ A.mul)

/-- The unit of a Frobenius algebra passes literally (the unit flip). -/
def UnitFlip {X : C} (A : FrobeniusAlgebra d) (P : Passage d A.obj X) : Prop :=
  (λ_ X).inv ≫ (A.unit ▷ X) ≫ P.map = (ρ_ X).inv ≫ (X ◁ A.unit)

/-- A state `v : 1 → X` is transparent for the passage (Theorem 15.11): it passes `D` as
the identity. -/
def Transparent {D X : C} (P : Passage d D X) (v : 𝟙_ C ⟶ X) : Prop :=
  (ρ_ D).inv ≫ (D ◁ v) ≫ P.map = (λ_ D).inv ≫ (v ▷ D)

end Passage

/-- A code of the opening (Lemma 13.19): a Frobenius algebra with an actual self-passage
that is an involutive, self-adjoint, braided-commutative symmetry, natural for its own
product, with an actual point passing it by both point flips. -/
structure Code (d : MonoidalDagger C) (act : ActualClass d) extends FrobeniusAlgebra d where
  self : Passage d obj obj
  self_actual : self.map ∈ act.actual
  involutive : self.map ≫ self.map = 𝟙 (obj ⊗ obj)
  selfAdjoint : d.adjoint self.map = self.map
  commutative : self.map ≫ mul = mul
  natural : self.MulNatural toFrobeniusAlgebra
  point : 𝟙_ C ⟶ obj
  point_actual : point ∈ act.actual
  point_flip : (λ_ obj).inv ≫ (point ▷ obj) ≫ self.map = (ρ_ obj).inv ≫ (obj ◁ point)

end SymPlGH.Evaluation.Odd.Structure
