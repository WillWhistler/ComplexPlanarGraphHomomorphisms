module

public import SymPlGH.Literature.CompactOpeningRegularRepresentation
public import SymPlGH.Literature.CompactOpeningStructuralLabels
public import SymPlGH.Tensor.Category.TensorPow
public import SymPlGH.Tensor.Category.LinearCategory
public import SymPlGH.Core.MixedMatrixWord
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.EssentiallySmall

/-!
# The unitary super fibre of a symmetric neutral family

See Section 15, Theorem 13.32 and Lemmas 13.33 and 17.16: a faithful symmetric *-functor `omega` into super Hilbert
spaces, positive partial traces in `omega` being ordinary partial traces without a parity weight (signs and the choice
of cups; ordinary coordinates; positive traces).

The source is any symmetric ℂ-linear monoidal dagger category with the finiteness and
positivity of the text: finite-dimensional Hom spaces, a faithful positive functional on
the endomorphisms of each object (`RowState`), a scalar-simple unit, a retract tensor
generator, finite sums and split idempotents, right duals and a unitary symmetry. The
symmetric family of Section 15 on one simple unit component, with its balanced tensor
product, sums and ranges, is such a category.

`UnitarySuperFibre C d` is the conclusion, read in coordinates:
(i) a coordinate space `Fin (n X) → ℂ` and a parity `γ X` (a self-adjoint involution) for
each object;
(ii) an injective linear reading `map` of arrows, functorial, carrying adjoints to conjugate
transposes, every image even;
(iii) a unitary tensor structure `J X Y : ω X ⊗ ω Y → ω (X ⊗ Y)`, natural, associative and
unital, with `ω 𝟙 = ℂ`;
(iv) the symmetry read through `J` is the super flip;
(v) positive bends: every pair of conjugate cups with equal positive closures is read, up to
a unitary identification of the dual, as the ordinary cups `Σ e_i ⊗ u e_i` and
`Σ u e_i ⊗ e_i`, with no parity weight. Hence positive partial traces are ordinary partial
traces and `n X` is the positive trace of `𝟙 X`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory Limits MonoidalCategory Matrix OrderedCoordinateMatrix
open SymPlGH.CompactOpening
open scoped Kronecker

universe u v

/-- The super flip on coordinate spaces: `e_i ⊗ e_j ↦ (-1)^{|i||j|} e_j ⊗ e_i` for
homogeneous basis vectors, written for arbitrary parities. -/
def superFlipFin {m n : ℕ} (γX : Matrix (Fin m) (Fin m) ℂ) (γY : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n × Fin m) (Fin m × Fin n) ℂ :=
  ofEquiv (Equiv.prodComm (Fin m) (Fin n)) *
    ((1 / 2 : ℂ) • (1 + γX ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) +
      (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ γY - γX ⊗ₖ γY))

/-- The ordinary cup `Σ_i e_i ⊗ u e_i` of a coordinate space and a second one identified
with it by `u`. -/
def ordinaryCup {m n : ℕ} (u : Matrix (Fin m) (Fin n) ℂ) : Matrix (Fin n × Fin m) (Fin 1) ℂ :=
  fun ij _ => u ij.2 ij.1

/-- The ordinary cup with the factors exchanged: `Σ_i u e_i ⊗ e_i`. -/
def ordinaryCup' {m n : ℕ} (u : Matrix (Fin m) (Fin n) ℂ) : Matrix (Fin m × Fin n) (Fin 1) ℂ :=
  fun ji _ => u ji.1 ji.2

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- **Positive traces in coordinates** (Section 15 and Lemmas 13.33 and 17.16):
a faithful unitary symmetric functor into super Hilbert spaces whose positive bends are
the ordinary ones. -/
structure UnitarySuperFibre (d : MonoidalDagger C) where
  /-- The dimension of the fibre of an object. -/
  n : C → ℕ
  /-- The parity of the fibre. -/
  γ : ∀ X : C, Matrix (Fin (n X)) (Fin (n X)) ℂ
  /-- The reading of arrows. -/
  map : ∀ {X Y : C}, (X ⟶ Y) →ₗ[ℂ] Matrix (Fin (n Y)) (Fin (n X)) ℂ
  /-- The tensor structure `ω X ⊗ ω Y → ω (X ⊗ Y)`. -/
  J : ∀ X Y : C, Matrix (Fin (n (X ⊗ Y))) (Fin (n X) × Fin (n Y)) ℂ
  involution : ∀ X, γ X * γ X = 1
  selfAdjoint : ∀ X, (γ X)ᴴ = γ X
  injective : ∀ {X Y : C}, Function.Injective (map (X := X) (Y := Y))
  map_id : ∀ X, map (𝟙 X) = 1
  map_comp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), map (f ≫ g) = map g * map f
  map_adjoint : ∀ {X Y : C} (f : X ⟶ Y), map (d.adjoint f) = (map f)ᴴ
  /-- Every arrow is read as an even map. -/
  even : ∀ {X Y : C} (f : X ⟶ Y), map f * γ X = γ Y * map f
  j_unitary : ∀ X Y, (J X Y)ᴴ * J X Y = 1 ∧ J X Y * (J X Y)ᴴ = 1
  /-- `J` is even. -/
  J_even : ∀ X Y, γ (X ⊗ Y) * J X Y = J X Y * (γ X ⊗ₖ γ Y)
  /-- `J` is natural. -/
  j_natural : ∀ {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y'),
    map (f ⊗ₘ g) * J X Y = J X' Y' * (map f ⊗ₖ map g)
  /-- `J` is associative. -/
  J_assoc : ∀ X Y Z : C,
    map (α_ X Y Z).hom * J (X ⊗ Y) Z * (J X Y ⊗ₖ (1 : Matrix (Fin (n Z)) (Fin (n Z)) ℂ)) =
      J X (Y ⊗ Z) * ((1 : Matrix (Fin (n X)) (Fin (n X)) ℂ) ⊗ₖ J Y Z) *
        ofEquiv (Equiv.prodAssoc (Fin (n X)) (Fin (n Y)) (Fin (n Z)))
  /-- The fibre of the unit is `ℂ`, even. -/
  unit_dim : n (𝟙_ C) = 1
  unit_even : γ (𝟙_ C) = 1
  /-- `J` is unital on the left. -/
  J_unitLeft : ∀ X : C, map (λ_ X).hom * J (𝟙_ C) X =
    ofEquiv ((Equiv.prodCongr (finCongr unit_dim) (Equiv.refl _)).trans
      (Equiv.uniqueProd (Fin (n X)) (Fin 1)))
  /-- `J` is unital on the right. -/
  j_unitRight : ∀ X : C, map (ρ_ X).hom * J X (𝟙_ C) =
    ofEquiv ((Equiv.prodCongr (Equiv.refl _) (finCongr unit_dim)).trans
      (Equiv.prodUnique (Fin (n X)) (Fin 1)))
  /-- The symmetry is the super flip through `J`. -/
  braiding : ∀ X Y : C, map (β_ X Y).hom * J X Y = J Y X * superFlipFin (γ X) (γ Y)
  /-- Positive bends are the ordinary cups, with no parity weight. -/
  positiveBends : ∀ (X Xb : C) (R : 𝟙_ C ⟶ Xb ⊗ X) (Rb : 𝟙_ C ⟶ X ⊗ Xb),
    (λ_ X).inv ≫ (Rb ▷ X) ≫ (α_ X Xb X).hom ≫ (X ◁ d.adjoint R) ≫ (ρ_ X).hom = 𝟙 X →
    (λ_ Xb).inv ≫ (R ▷ Xb) ≫ (α_ Xb X Xb).hom ≫ (Xb ◁ d.adjoint Rb) ≫ (ρ_ Xb).hom = 𝟙 Xb →
    (∀ f : X ⟶ X, R ≫ (Xb ◁ f) ≫ d.adjoint R = Rb ≫ (f ▷ Xb) ≫ d.adjoint Rb) →
      ∃ w : Matrix (Fin (n Xb)) (Fin (n X)) ℂ, wᴴ * w = 1 ∧ w * wᴴ = 1 ∧
        map Rb = J X Xb * ordinaryCup w * ofEquiv (finCongr unit_dim) ∧
        map R = J Xb X * ordinaryCup' w * ofEquiv (finCongr unit_dim)

/-- **(for Theorem 13.32)**: the symmetric family of one simple unit component has a unitary super
fibre with ordinary positive bends. -/
def UnitarySuperFibreStatement : Prop :=
  ∀ (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
    [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    [RightRigidCategory C] [IsIdempotentComplete C] [HasFiniteBiproducts C]
    [EssentiallySmall.{v} C] (d : MonoidalDagger C),
    (∀ X Y : C, d.adjoint (β_ X Y).hom = (β_ X Y).inv) →
    (∀ X : C, d.toComplexDagger.RowState X) →
    SymPlGH.HasFinDimHom C →
    ScalarSimple (𝟙_ C) →
    (∃ V : C, SymPlGH.RetractGeneratedBy C V) →
    Nonempty (UnitarySuperFibre C d)

end SymPlGH.Evaluation.Symmetric
