module

public import SymPlGH.Decision.Spaces.Words.Basic
public import SymPlGH.Literature.CompactOpeningDagger
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Realizations of words

See Theorem 45.2.
A certificate reads the maps between words in finitely many letters as matrices.

* `WordFunctor`: a faithful `ℂ`-linear functor between the maps of words in two monoidal dagger
  categories, sending the words of one family of letters to the words of another, strict on
  words: it preserves composition, identities, adjoints, tensor products of maps, associators
  and unitors on the nose. The word lemma's checks transport along it.
* `WordRealization`: a realization by matrices that is monoidal only up to unitary tensorators
  `μ`, with the unit of dimension one: each word has a dimension, each map a matrix, tensor
  products of maps are conjugated by `μ`, and the associators and unitors are the coherence
  composites of `μ` with the permutation and unit matrices. This is the form in which balanced
  ranges are realized; it strictifies to a `WordFunctor` into the matrices on words.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory
open SymPlGH.CompactOpening SymPlGH.Decision.Spaces.Words
open scoped Matrix Kronecker

universe u v u' v'

section Strict

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [Preadditive K] [Linear ℂ K]
variable {K' : Type u'} [Category.{v'} K'] [MonoidalCategory K'] [Preadditive K'] [Linear ℂ K']

/-- **A strict functor on words**: from the maps between words in the letters `V` to the maps
between the corresponding words in the letters `W`, faithful, `ℂ`-linear, preserving
composition, identities, adjoints, tensor products of maps, associators and unitors. -/
structure WordFunctor (dK : MonoidalDagger K) (dK' : MonoidalDagger K') {L : Type} (V : L → K)
    (W : L → K') where
  map : ∀ {X Y : Word L}, (real V X ⟶ real V Y) →ₗ[ℂ] (real W X ⟶ real W Y)
  injective : ∀ {X Y : Word L}, Function.Injective (map (X := X) (Y := Y))
  map_id : ∀ X : Word L, map (𝟙 (real V X)) = 𝟙 (real W X)
  map_comp : ∀ {X Y Z : Word L} (f : real V X ⟶ real V Y) (g : real V Y ⟶ real V Z),
    map (f ≫ g) = map f ≫ map g
  map_adjoint : ∀ {X Y : Word L} (f : real V X ⟶ real V Y), map (dK.adjoint f) = dK'.adjoint (map f)
  map_tensor : ∀ {X Y X' Y' : Word L} (f : real V X ⟶ real V Y) (g : real V X' ⟶ real V Y'),
    map (X := .tensor X X') (Y := .tensor Y Y') (f ⊗ₘ g) = map f ⊗ₘ map g
  map_associator : ∀ X Y Z : Word L,
    map (X := .tensor (.tensor X Y) Z) (Y := .tensor X (.tensor Y Z))
      (α_ (real V X) (real V Y) (real V Z)).hom = (α_ (real W X) (real W Y) (real W Z)).hom
  map_leftUnitor : ∀ X : Word L,
    map (X := .tensor .empty X) (Y := X) (λ_ (real V X)).hom = (λ_ (real W X)).hom
  map_rightUnitor : ∀ X : Word L,
    map (X := .tensor X .empty) (Y := X) (ρ_ (real V X)).hom = (ρ_ (real W X)).hom

end Strict

section Matrices

/-- The permutation matrix of the associativity of coordinates. -/
def assocMat (a b c : ℕ) : Matrix (Fin a × (Fin b × Fin c)) ((Fin a × Fin b) × Fin c) ℂ :=
  (1 : Matrix (Fin a × (Fin b × Fin c)) (Fin a × (Fin b × Fin c)) ℂ).submatrix id
    (Equiv.prodAssoc (Fin a) (Fin b) (Fin c))

/-- The matrix forgetting a unit coordinate on the left. -/
def leftUnitMat (e n : ℕ) : Matrix (Fin n) (Fin e × Fin n) ℂ :=
  (1 : Matrix (Fin n) (Fin n) ℂ).submatrix id Prod.snd

/-- The matrix forgetting a unit coordinate on the right. -/
def rightUnitMat (n e : ℕ) : Matrix (Fin n) (Fin n × Fin e) ℂ :=
  (1 : Matrix (Fin n) (Fin n) ℂ).submatrix id Prod.fst

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [Preadditive K] [Linear ℂ K]

/-- **A realization of words by matrices, monoidal up to unitary tensorators.** -/
structure WordRealization (dK : MonoidalDagger K) {L : Type} (V : L → K) where
  /-- The dimension of the realization of a word. -/
  dim : Word L → ℕ
  dim_empty : dim .empty = 1
  map : ∀ {X Y : Word L}, (real V X ⟶ real V Y) →ₗ[ℂ] Matrix (Fin (dim Y)) (Fin (dim X)) ℂ
  injective : ∀ {X Y : Word L}, Function.Injective (map (X := X) (Y := Y))
  map_id : ∀ X : Word L, map (𝟙 (real V X)) = 1
  map_comp : ∀ {X Y Z : Word L} (f : real V X ⟶ real V Y) (g : real V Y ⟶ real V Z),
    map (f ≫ g) = map g * map f
  map_adjoint : ∀ {X Y : Word L} (f : real V X ⟶ real V Y), map (dK.adjoint f) = (map f)ᴴ
  /-- The tensorator: coordinates of `X ⊗ Y` from pairs of coordinates. -/
  μ : ∀ X Y : Word L, Matrix (Fin (dim (.tensor X Y))) (Fin (dim X) × Fin (dim Y)) ℂ
  μ_unitary : ∀ X Y : Word L, μ X Y * (μ X Y)ᴴ = 1 ∧ (μ X Y)ᴴ * μ X Y = 1
  map_tensor : ∀ {X Y X' Y' : Word L} (f : real V X ⟶ real V Y) (g : real V X' ⟶ real V Y'),
    map (X := .tensor X X') (Y := .tensor Y Y') (f ⊗ₘ g) =
      μ Y Y' * (map f ⊗ₖ map g) * (μ X X')ᴴ
  map_associator : ∀ X Y Z : Word L,
    map (X := .tensor (.tensor X Y) Z) (Y := .tensor X (.tensor Y Z))
        (α_ (real V X) (real V Y) (real V Z)).hom =
      μ X (.tensor Y Z) * (1 ⊗ₖ μ Y Z) * assocMat (dim X) (dim Y) (dim Z) *
        ((μ X Y)ᴴ ⊗ₖ 1) * (μ (.tensor X Y) Z)ᴴ
  map_leftUnitor : ∀ X : Word L,
    map (X := .tensor .empty X) (Y := X) (λ_ (real V X)).hom =
      leftUnitMat (dim .empty) (dim X) * (μ .empty X)ᴴ
  map_rightUnitor : ∀ X : Word L,
    map (X := .tensor X .empty) (Y := X) (ρ_ (real V X)).hom =
      rightUnitMat (dim X) (dim .empty) * (μ X .empty)ᴴ

end Matrices

end SymPlGH.Decision.Spaces.Pair
