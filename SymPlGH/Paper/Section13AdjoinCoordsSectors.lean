module

public import SymPlGH.Paper.Section13AdjoinCoordsCharacters
public import SymPlGH.Literature.CompactOpeningSectorStates
public import SymPlGH.Literature.CompactOpeningTrivialSector

/-!
# Lemma 13.33(j): the maps of the result, sector by sector

For a scalar calculus with ordinary coordinates that passes a calculus which need not be symmetric:
there are simple wires `S_k` of the small calculus (the simple sectors `realSectors`), pairwise
without nonzero maps between them, of which every wire of the small calculus is an orthogonal sum;
the space of the maps of the result from `X` to `X'` is the direct sum over `k` of the tensor
products of the maps of the large calculus from `S_k X` to `X'` with the coordinate space of `S_k`
(`sectorEquiv`), the element `t ⊗ ξ` being the map `t (v_{S_k}(ξ) ⊗ 1)`; the summand of the empty wire
is the space of the maps of the large calculus, and the projection `old` onto it (`passingOld`) has
`old(x^* x) ≠ 0` for every nonzero map `x` of the result.

* `passing_simple_sectors`: the simple wires, Schur's lemma and the orthogonal sums;
* `passing_sectorEquiv_symm_term`: the element `t ⊗ ξ` of the summand of `S_k` is `t (v_{S_k}(ξ) ⊗ 1)`;
* `passingOld_source`: `old` is the identity on the maps of the large calculus;
* `passingOld_square_ne_zero`: `old(x^* x) ≠ 0` for `x ≠ 0`;
* `passingAdjoinedVectors_j`: clause (j) collected.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.OneSided

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.General SymPlGH.CompactOpening
open SymPlGH.ComplexDagger SymPlGH.NeutralReconstruction SymPlGH.Tensor.Symmetry
open scoped ComplexOrder DirectSum TensorProduct

universe u v

variable {L : Type} {A : RangeAlphabet L}
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]

attribute [local instance] karoubiLinear
attribute [local instance] SymPlGH.IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

variable {d : MonoidalDagger C} (R : PassingRealization A d)

/-- The unit sector of the small calculus is the empty wire. -/
def passingUnitIso : (realUnitSector (A := A)).obj ≅ 𝟙_ (Ranges A) :=
  (SimpleSector.ofScalarSimpleIso _ General.unit_scalarSimple).symm

/-- **The projection `old`** of the maps of the result onto the summand of the empty wire, the maps
of the large calculus. -/
def passingOld (X Y : LargeRanges d) :
    Hom (centralImage (largeCentral R)) (General.fibre A) X Y →ₗ[ℂ] (X ⟶ Y) :=
  expect (realSectors (A := A)) (passingUnitIso (A := A))

/-- **The simple wires**: the simple sectors have only multiples of the identity as maps to
themselves and no nonzero maps between two of them, and every wire of the small calculus is the
orthogonal sum of its simple summands, by isometric inclusions with orthogonal ranges. -/
theorem passing_simple_sectors :
    (∀ (k : SimpleSector (Ranges A)) (f : k.obj ⟶ k.obj), ∃ c : ℂ, f = c • 𝟙 k.obj) ∧
    (∀ k l : SimpleSector (Ranges A), k ≠ l → ∀ f : k.obj ⟶ l.obj, f = 0) ∧
    (∀ X : Ranges A, ∑ j, (General.sectors (A := A)).out X j ≫ (General.sectors (A := A)).into X j =
      𝟙 X) ∧
    (∀ (X : Ranges A) j, (General.sectors (A := A)).into X j ≫ (General.sectors (A := A)).out X j =
      𝟙 _) ∧
    (∀ (X : Ranges A) j k, j ≠ k →
      (General.sectors (A := A)).into X j ≫ (General.sectors (A := A)).out X k = 0) :=
  ⟨(realSectors (A := A)).hom_scalar, (realSectors (A := A)).hom_zero,
    (realSectors (A := A)).total, (General.sectors (A := A)).into_out_self,
    (General.sectors (A := A)).into_out_ne⟩

/-- **The element `t ⊗ ξ`** of the summand of a simple wire `S_k` in the direct sum
(`sectorEquiv`) is the map `t (v_{S_k}(ξ) ⊗ 1)` of the result. -/
theorem passing_sectorEquiv_symm_term (X Y : LargeRanges d) (k : SimpleSector (Ranges A))
    (t : (centralImage (largeCentral R)).obj k.obj ⊗ X ⟶ Y) (ξ : (General.fibre A).obj k.obj) :
    (sectorEquiv (I := centralImage (largeCentral R)) (F := General.fibre A) (X := X) (Y := Y)
        (realSectors (A := A))).symm (sectorTerm k t ξ) =
      comp (comp (source ((λ_ X).inv)) (rightWhisker X (sectorState k.obj ξ))) (source t) := by
  rw [of_factor_through_state]
  exact writeSectors_sectorTerm _ _ _

/-- `old` is the identity on the maps of the large calculus. -/
theorem passingOld_source (X Y : LargeRanges d) (f : X ⟶ Y) :
    passingOld R X Y (source (I := centralImage (largeCentral R)) (F := General.fibre A) f) = f :=
  expect_source _ _ f

variable (rows : ∀ X : C, d.toComplexDagger.RowState X)

include rows in
/-- **`old(x^* x) ≠ 0` for every nonzero map `x` of the result.** -/
theorem passingOld_square_ne_zero {X Y : LargeRanges d}
    (x : Hom (centralImage (largeCentral R)) (General.fibre A) X Y) (hx : x ≠ 0) :
    passingOld R X X (comp x ((passingDaggerFibre R).daggerOpened.adjoint x)) ≠ 0 := by
  intro h0
  apply hx
  refine (passingRowState R X (Fibres.rangeRowState X (rows X.obj.X))).faithful
    (show POpened R from Y) x ?_
  have key := expectRowStateOfUnitaryCoordinates_functional (rangeDagger A) (largeDagger d)
    (centralImage (largeCentral R)) (General.fibre A) General.fibreBasis
    (fun f => General.fibre_preserves f) General.fibre_unitaryTensor General.fibre_unitRead
    (largeCentral_preserves R) (largeCentral_unitUnitary R) (largeCentral_tensorUnitary R)
    realSectors (j := realUnitSector)
    (SimpleSector.ofScalarSimpleIso _ General.unit_scalarSimple).symm
    realSector_positive (Fibres.rangeRowState X (rows X.obj.X))
  refine (LinearMap.congr_fun key _).trans ?_
  rw [LinearMap.comp_apply]
  have h0' : expect (realSectors (A := A)) (passingUnitIso (A := A))
      (show (show POpened R from X) ⟶ (show POpened R from X) from
        x ≫ (passingDaggerFibre R).daggerOpened.adjoint x) = 0 := h0
  unfold passingUnitIso at h0'
  rw [h0']
  exact LinearMap.map_zero _

include rows in
/-- **Lemma 13.33(j).** There are simple wires of the small calculus, pairwise without nonzero maps
between them, of which every wire of the small calculus is an orthogonal sum; the space of the maps of
the result from `X` to `X'` is the direct sum over the simple wires `S_k` of the maps of the large
calculus from `S_k X` to `X'` tensor the coordinate space of `S_k`, the element `t ⊗ ξ` being the map
`t (v_{S_k}(ξ) ⊗ 1)`; the summand of the empty wire is the space of the maps of the large calculus,
and the projection `old` onto it has `old(x^* x) ≠ 0` for every nonzero map `x` of the result. -/
theorem passingAdjoinedVectors_j :
    ((∀ (k : SimpleSector (Ranges A)) (f : k.obj ⟶ k.obj), ∃ c : ℂ, f = c • 𝟙 k.obj) ∧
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
      passingOld R X X (comp x ((passingDaggerFibre R).daggerOpened.adjoint x)) ≠ 0) :=
  ⟨passing_simple_sectors, passing_sectorEquiv_symm_term R, passingOld_source R,
    fun _ _ x hx => passingOld_square_ne_zero R rows x hx⟩

end SymPlGH.Paper.OneSided
