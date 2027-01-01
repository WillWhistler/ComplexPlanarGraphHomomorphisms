module

public import SymPlGH.Decision.Spaces.Ordinary
public import SymPlGH.Decision.Spaces.Words.Basic
public import SymPlGH.Literature.CompactOpeningStructuralLabels
public import SymPlGH.Literature.CompactOpeningRegularRepresentation

/-!
# The ordinary fibre on words of a symmetric category with exchanged cups

Section 13 (evaluating the columns, positive traces, the size in a
concrete realization), as used in Lemma 43.1 (the ordinary fibres and their
sizes, the existence of generators) and Lemma 43.6.

The setting is a symmetric `ℂ`-linear monoidal dagger category `T` with unitary
symmetry, finite-dimensional Hom spaces, a faithful positive functional on the
endomorphisms of every object (`RowState`) and a scalar-simple unit, together with
two objects `V true = D` and `V false = D̄`, conjugate cups `s : 1 → D D̄`,
`r : 1 → D̄ D` (both snake equations with the adjoint caps) which are exchanged by
the symmetry. Words in `D, D̄` are read by `Words.real V`.

`OrdinaryWordFibre` is the conclusion of Section 13 on words: an injective linear
reading of word maps as matrices on `n` coordinates per letter, functorial,
monoidal for the Kronecker product, carrying adjoints to conjugate transposes, the
symmetry to the coordinate flip and both cups to the standard cup `∑ eₓ ⊗ eₓ`,
with `n ≤ p`. `OrdinaryFibreStatement` says that such a reading exists whenever
the states on every word `U` span at most `p ^ wlen U` dimensions (Section 13,
the size in a concrete realization: the rank of the Gram matrix of permuted cups).
No sums or ranges are required of `T`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Spaces.Fibres

open CategoryTheory MonoidalCategory
open SymPlGH.CompactOpening
open Words Word OrderedCoordinateMatrix
open scoped Matrix Kronecker

universe u v

/-- The number of letters of a word. -/
def wlen {L : Type} : Word L → ℕ
  | .empty => 0
  | .letter _ => 1
  | .tensor X Y => wlen X + wlen Y

variable (T : Type u) [Category.{v} T] [MonoidalCategory T] [SymmetricCategory T]
  [Preadditive T] [Linear ℂ T] [MonoidalPreadditive T] [MonoidalLinear ℂ T]

/-- **The ordinary fibre on words** (Section 13, used for Lemma 43.1): an injective reading of the maps between words in
`D = V true` and
`D̄ = V false` as matrices with `n ≤ p` coordinates per letter, compatible with
composition, tensor product, adjoints, the coherence maps and the symmetry, and
reading both cups as the standard cup. -/
structure OrdinaryWordFibre (d : MonoidalDagger T) (V : Bool → T)
    (r : 𝟙_ T ⟶ V false ⊗ V true) (s : 𝟙_ T ⟶ V true ⊗ V false) (p : ℕ) where
  /-- The number of coordinates of each letter. -/
  n : ℕ
  /-- The reading of word maps. -/
  map : ∀ {U U' : Word Bool}, (real V U ⟶ real V U') →ₗ[ℂ] Mat (fun _ => n) U U'
  injective : ∀ {U U' : Word Bool}, Function.Injective (map (U := U) (U' := U'))
  map_id : ∀ U : Word Bool, map (𝟙 (real V U)) = 1
  map_comp : ∀ {U U' U'' : Word Bool} (f : real V U ⟶ real V U') (g : real V U' ⟶ real V U''),
    map (f ≫ g) = map g * map f
  map_tensor : ∀ {U U' W W' : Word Bool} (f : real V U ⟶ real V U') (g : real V W ⟶ real V W'),
    map (U := .tensor U W) (U' := .tensor U' W') (f ⊗ₘ g) = map f ⊗ₖ map g
  map_adjoint : ∀ {U U' : Word Bool} (f : real V U ⟶ real V U'),
    map (d.adjoint f) = (map f)ᴴ
  map_assoc : ∀ U W X : Word Bool,
    map (U := .tensor (.tensor U W) X) (U' := .tensor U (.tensor W X))
        (α_ (real V U) (real V W) (real V X)).hom =
      ofEquiv (Equiv.prodAssoc (Index (fun _ => n) U) (Index (fun _ => n) W)
        (Index (fun _ => n) X))
  map_leftUnitor : ∀ U : Word Bool,
    map (U := .tensor .empty U) (U' := U) (λ_ (real V U)).hom =
      ofEquiv (Equiv.uniqueProd (Index (fun _ => n) U) Unit)
  map_rightUnitor : ∀ U : Word Bool,
    map (U := .tensor U .empty) (U' := U) (ρ_ (real V U)).hom =
      ofEquiv (Equiv.prodUnique (Index (fun _ => n) U) Unit)
  map_braiding : ∀ a b : Bool,
    map (U := .tensor (.letter a) (.letter b)) (U' := .tensor (.letter b) (.letter a))
        (β_ (V a) (V b)).hom = ofEquiv (Equiv.prodComm (Fin n) (Fin n))
  map_s : map (U := .empty) (U' := .tensor (.letter true) (.letter false)) s =
    coevM (Equiv.refl (Fin n))
  map_r : map (U := .empty) (U' := .tensor (.letter false) (.letter true)) r =
    coevM (Equiv.refl (Fin n))
  n_le : n ≤ p

/-- The two snake equations of a conjugate pair of cups `s : 1 → D D̄`,
`r : 1 → D̄ D` with the adjoint caps. -/
def ConjugateCups (d : MonoidalDagger T) (V : Bool → T)
    (r : 𝟙_ T ⟶ V false ⊗ V true) (s : 𝟙_ T ⟶ V true ⊗ V false) : Prop :=
  (λ_ (V true)).inv ≫ (s ▷ V true) ≫ (α_ _ _ _).hom ≫ (V true ◁ d.adjoint r) ≫
      (ρ_ (V true)).hom = 𝟙 (V true) ∧
    (λ_ (V false)).inv ≫ (r ▷ V false) ≫ (α_ _ _ _).hom ≫ (V false ◁ d.adjoint s) ≫
      (ρ_ (V false)).hom = 𝟙 (V false)

end SymPlGH.Decision.Spaces.Fibres

namespace SymPlGH.Decision.Spaces.Fibres

open CategoryTheory MonoidalCategory
open SymPlGH.CompactOpening
open Words Word

universe u v

/-- **The ordinary fibre statement on words** (Section 13, with the size in a concrete
realization): a symmetric `ℂ`-linear monoidal dagger category with unitary
symmetry, finite-dimensional Hom spaces, faithful positive functionals and a
scalar-simple unit, with conjugate cups exchanged by the symmetry, has an ordinary
fibre on words with `n ≤ p` as soon as the states on each word `U` span at most
`p ^ wlen U` dimensions. -/
def OrdinaryFibreStatement : Prop :=
  ∀ (T : Type u) [Category.{v} T] [MonoidalCategory T] [SymmetricCategory T]
    [Preadditive T] [Linear ℂ T] [MonoidalPreadditive T] [MonoidalLinear ℂ T]
    (d : MonoidalDagger T),
    (∀ X Y : T, d.adjoint (β_ X Y).hom = (β_ X Y).inv) →
    (∀ X Y : T, FiniteDimensional ℂ (X ⟶ Y)) →
    (∀ X : T, d.toComplexDagger.RowState X) →
    ScalarSimple (𝟙_ T) →
    ∀ (V : Bool → T) (r : 𝟙_ T ⟶ V false ⊗ V true) (s : 𝟙_ T ⟶ V true ⊗ V false),
    ConjugateCups T d V r s →
    s ≫ (β_ (V true) (V false)).hom = r →
    ∀ p : ℕ, (∀ U : Word Bool, Module.finrank ℂ (𝟙_ T ⟶ real V U) ≤ p ^ wlen U) →
    Nonempty (OrdinaryWordFibre T d V r s p)

end SymPlGH.Decision.Spaces.Fibres
