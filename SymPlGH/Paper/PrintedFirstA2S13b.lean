module

public import SymPlGH.Paper.Section13PrintedBAdjoinedVectors
public import SymPlGH.Paper.Section13AdjoinedClosedDiagrams
public import SymPlGH.Paper.Section13AdjoinCoordsFull
public import SymPlGH.Paper.Section13AdjoinCoordsFinite
public import SymPlGH.Paper.Section13AdjoinCoordsSectors

/-!
# Printed statements of Section 13, each as one theorem (second part)

* `lemma_13_33_printed`: Lemma 13.33 (adjoining ordinary coordinates).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.OneSided

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.General SymPlGH.CompactOpening
open SymPlGH.ComplexDagger SymPlGH.NeutralReconstruction SymPlGH.Tensor.Symmetry
open scoped Matrix ComplexOrder DirectSum TensorProduct

universe u v

variable {L : Type} {A : RangeAlphabet L}
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]

attribute [local instance] karoubiLinear
attribute [local instance] SymPlGH.IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

variable {d : MonoidalDagger C} (R : PassingRealization A d)

set_option maxHeartbeats 400000 in
/-- **Lemma 13.33** (adjoining ordinary coordinates). For a scalar calculus with ordinary
coordinates that passes a calculus which need not be symmetric, the adjoined vectors `v_U(ξ)`
satisfy (a)–(h) as in `passingAdjoinedVectors_printed`: linear in `ξ`; carried by the maps of the
small calculus as the coordinates prescribe; multiplicative on strings; with the adjoint
`r_U^* (v_{U*}(ξ̄) ⊗ 1)`; orthonormal columns resolving the identity; the large calculus embeds;
the closed diagrams form a commutative algebra with an adjoint whose characters separate its
elements; and the adjoined vectors pass every wire of the large calculus unchanged. (g) There is
a character nonnegative on the squares `a^* a` (the empty string of the large calculus carrying a
nonzero identity). (i) If the small calculus is full in the large one, the closed diagrams are
those of the large calculus and are numbers, and the maps from a wire with a dual with cups to
another form a space of finite dimension. (j) There are simple wires of the small calculus,
pairwise without nonzero maps between them, of which every wire is an orthogonal sum, the maps of
the result are the direct sum over them, and `old(x^* x) ≠ 0` for every nonzero map `x`. -/
theorem lemma_13_33_printed (rows : ∀ X : C, d.toComplexDagger.RowState X)
    (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)) :
    -- (a)–(h)
    (-- linear in the coordinate vector
    (∀ (X : Ranges A) (ξ ζ : (General.fibre A).obj X),
      sectorState (I := centralImage (largeCentral R)) X (ξ + ζ) =
        sectorState (I := centralImage (largeCentral R)) X ξ +
          sectorState (I := centralImage (largeCentral R)) X ζ) ∧
    (∀ (X : Ranges A) (c : ℂ) (ξ : (General.fibre A).obj X),
      sectorState (I := centralImage (largeCentral R)) X (c • ξ) =
        c • sectorState (I := centralImage (largeCentral R)) X ξ) ∧
    -- carried by the maps of the small calculus as the coordinates prescribe
    (∀ {X Y : Ranges A} (a : X ⟶ Y) (ξ : (General.fibre A).obj X),
      comp (sectorState (I := centralImage (largeCentral R)) X ξ)
          (source ((centralImage (largeCentral R)).map a)) =
        sectorState Y ((General.fibre A).map a ξ)) ∧
    -- multiplicative on strings
    (∀ (U W : Word L) (i : Word.Index A.F.dim U) (k : Word.Index A.F.dim W),
      comp (source (λ_ (𝟙_ (LargeRanges d))).inv)
          (tensorArrow (largeCentral R) (passingWordInto R U i) (passingWordInto R W k)) =
        comp (passingWordInto R (U.tensor W) (i, k)) (source (passingWordSplit R U W))) ∧
    -- the costate is the adjoint
    (∀ (U : Word L) (i : Word.Index A.F.dim U),
      (passingDaggerFibre R).daggerOpened.adjoint (passingWordInto R U i) = passingWordOut R U i) ∧
    -- (d) the adjoint is `r_U^* (v_{U*}(ξ̄) ⊗ 1)`, with the cap `r_U^*` of `U` the adjoint of its cup
    (∀ (X : Ranges A) (ξ : (General.fibre A).obj X),
      (passingDaggerFibre R).daggerOpened.adjoint (sectorState (I := centralImage (largeCentral R)) X ξ) =
        comp (comp (source (λ_ ((centralImage (largeCentral R)).obj X)).inv)
            (rightWhisker ((centralImage (largeCentral R)).obj X)
              (sectorState (I := centralImage (largeCentral R)) (Xᘁ)
                ((passingDaggerFibre R).vectors.conjugate X ξ))))
          (source (Functor.LaxMonoidal.μ (centralImage (largeCentral R)) (Xᘁ) X ≫
            (centralImage (largeCentral R)).map (ε_ X (Xᘁ)) ≫
              Functor.OplaxMonoidal.η (centralImage (largeCentral R))))) ∧
    -- orthonormal
    (∀ (U : Word L) (i j : Word.Index A.F.dim U),
      comp (passingWordInto R U i) (passingWordOut R U j) =
        source ((if i = j then (1 : ℂ) else 0) • 𝟙 (𝟙_ (LargeRanges d)))) ∧
    -- a resolution of the identity
    (∀ U : Word L, ∑ i, comp (passingWordOut R U i) (passingWordInto R U i) =
      source (𝟙 ((centralImage (largeCentral R)).obj (wordRange A U)))) ∧
    -- the large calculus embeds
    (∀ X Y : LargeRanges d, Function.Injective
      (source (I := centralImage (largeCentral R)) (F := General.fibre A) (X := X) (Y := Y))) ∧
    -- the closed diagrams form a commutative algebra
    (∀ a c : Hom (centralImage (largeCentral R)) (General.fibre A) (𝟙_ (LargeRanges d)) (𝟙_ (LargeRanges d)),
      comp a c = comp c a) ∧
    -- the closed diagrams are separated by characters
    (∀ b : Hom (centralImage (largeCentral R)) (General.fibre A) (𝟙_ (LargeRanges d)) (𝟙_ (LargeRanges d)),
      b ≠ 0 → ∃ ψ : Hom (centralImage (largeCentral R)) (General.fibre A) (𝟙_ (LargeRanges d))
          (𝟙_ (LargeRanges d)) →ₗ[ℂ] ℂ,
        ψ (source (𝟙 (𝟙_ (LargeRanges d)))) = 1 ∧ (∀ a c, ψ (comp a c) = ψ a * ψ c) ∧
          (∀ a, ψ ((passingDaggerFibre R).daggerOpened.adjoint a) = star (ψ a)) ∧ ψ b ≠ 0) ∧
    -- the adjoined vectors pass every wire of the large calculus unchanged
    (∀ (X : Ranges A) (ξ : (General.fibre A).obj X) (Z : LargeRanges d),
      comp (rightWhisker Z (sectorState (I := centralImage (largeCentral R)) X ξ))
          (source (I := centralImage (largeCentral R)) (F := General.fibre A)
            (centralPassage (largeCentral R) X Z).hom) =
        comp (source (I := centralImage (largeCentral R)) (F := General.fibre A) ((λ_ Z).hom ≫ (ρ_ Z).inv))
          (leftWhisker (largeCentral R) Z (sectorState (I := centralImage (largeCentral R)) X ξ)))) ∧
    -- (g), the character nonnegative on squares
    ((𝟙 (𝟙_ C) : 𝟙_ C ⟶ 𝟙_ C) ≠ 0 → ∃ ψ : PassingClosed R →ₗ[ℂ] ℂ, IsPassingCharacter R ψ) ∧
    -- (i)
    (PassingFull R →
      ((∀ b : Hom (centralImage (largeCentral R)) (General.fibre A) (𝟙_ (LargeRanges d))
        (𝟙_ (LargeRanges d)),
      b = source (I := centralImage (largeCentral R)) (F := General.fibre A) (passingOld R _ _ b)) ∧
    (∀ b : Hom (centralImage (largeCentral R)) (General.fibre A) (𝟙_ (LargeRanges d))
        (𝟙_ (LargeRanges d)),
      ∃ c : ℂ, b = c • source (I := centralImage (largeCentral R)) (F := General.fibre A)
        (𝟙 (𝟙_ (LargeRanges d))))) ∧
      ∀ (X Xd X' : LargeRanges d) [ExactPairing X Xd],
        FiniteDimensional ℂ (Hom (centralImage (largeCentral R)) (General.fibre A) X X')) ∧
    -- (j)
    (((∀ (k : SimpleSector (Ranges A)) (f : k.obj ⟶ k.obj), ∃ c : ℂ, f = c • 𝟙 k.obj) ∧
      (∀ k l : SimpleSector (Ranges A), k ≠ l → ∀ f : k.obj ⟶ l.obj, f = 0) ∧
      (∀ X : Ranges A, ∑ j, (General.sectors (A := A)).out X j ≫ (General.sectors (A := A)).into X j =
        𝟙 X) ∧
      (∀ (X : Ranges A) j, (General.sectors (A := A)).into X j ≫ (General.sectors (A := A)).out X j =
        𝟙 _) ∧
      (∀ (X : Ranges A) j k, j ≠ k →
        (General.sectors (A := A)).into X j ≫ (General.sectors (A := A)).out X k = 0)) ∧
    (∀ (X Y : LargeRanges d) (k : SimpleSector (Ranges A))
      (t : (centralImage (largeCentral R)).obj k.obj ⊗ X ⟶ Y) (ξ : (General.fibre A).obj k.obj),
      (sectorEquiv (I := centralImage (largeCentral R)) (F := General.fibre A) (X := X) (Y := Y)
          (realSectors (A := A))).symm (sectorTerm k t ξ) =
        comp (comp (source ((λ_ X).inv)) (rightWhisker X (sectorState k.obj ξ))) (source t)) ∧
    (∀ (X Y : LargeRanges d) (f : X ⟶ Y),
      passingOld R X Y (source (I := centralImage (largeCentral R)) (F := General.fibre A) f) = f) ∧
    (∀ (X Y : LargeRanges d) (x : Hom (centralImage (largeCentral R)) (General.fibre A) X Y), x ≠ 0 →
      passingOld R X X (comp x ((passingDaggerFibre R).daggerOpened.adjoint x)) ≠ 0)) :=
  ⟨passingAdjoinedVectors_printed R rows fin, (adjoinedClosedDiagrams R rows fin).2.2.2.2,
    fun full => ⟨passingAdjoinedVectors_i_closed R full,
      fun X Xd X' _ => passing_hom_finiteDimensional R rows fin full X Xd X'⟩,
    passingAdjoinedVectors_j R rows⟩

end SymPlGH.Paper.OneSided
