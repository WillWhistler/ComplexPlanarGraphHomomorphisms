module

public import SymPlGH.Paper.Section13PassingOpening
public import SymPlGH.Tensor.Symmetry.RealColumnTensor

/-!
# Adjoining ordinary coordinates to a calculus that need not be symmetric

Lemma 13.33 with one-sided passages. Let a realization `R` of a range alphabet `A` (a scalar
calculus with ordinary coordinates: every word `U` has the space of coordinate vectors `ℂ^U`, the
cups are the standard ones) pass a monoidal dagger category `C` with finite-dimensional spaces of
maps, which need not be symmetric (`PassingRealization`). The opening adjoins, for every range `X`
and every coordinate vector `ξ` of `X`, a vector `v_X(ξ)` on `X` (`sectorState X ξ`); on a word
`U` at the standard basis vector `e_i` it is the column `v_U(e_i)` (`passingWordInto R U i`), with
costate `w_U(e_i)` (`passingWordOut R U i`).

`passingAdjoinedVectors` collects what the adjoined vectors satisfy:

* `v_X(ξ)` is linear in `ξ`;
* the maps of the small calculus carry them as the coordinates prescribe: `a ∘ v_X(ξ) = v_Y(a ξ)`;
* on strings they are multiplicative: `v_{UW}(e_i ⊗ e_k)` is `v_U(e_i) ⊗ v_W(e_k)`;
* the costate is the adjoint, `v_U(e_i)^* = w_U(e_i)`, the columns are orthonormal,
  `v_U(e_j)^* v_U(e_i) = δ_{ij}`, and they resolve the identity, `∑_i v_U(e_i) v_U(e_i)^* = 1_U`;
* the large calculus embeds in the enlarged one;
* the closed diagrams of the enlarged calculus are separated by unital multiplicative functionals
  that commute with the adjoint;
* the adjoined vectors pass every wire `Z` of the large calculus unchanged:
  `P_{X Z} (v_X(ξ) ⊗ 1_Z) = 1_Z ⊗ v_X(ξ)` (`passingAdjoinedVector_pass`), where `P_{X Z}` is the
  passage of the range `X` through `Z`, the passage of its word compressed by its projection
  (`passingObj_β_f`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.OneSided

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.General SymPlGH.CompactOpening
open SymPlGH.ComplexDagger SymPlGH.NeutralReconstruction SymPlGH.Tensor.Symmetry
open Functor.OplaxMonoidal (δ)
open scoped Matrix

universe u v

variable {L : Type} {A : RangeAlphabet L}
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]

attribute [local instance] karoubiLinear
attribute [local instance] SymPlGH.IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear


variable {d : MonoidalDagger C} (R : PassingRealization A d)

/-! ## An adjoined vector passes a wire -/

section Generic

variable {S : Type*} [Category S] [MonoidalCategory S]
variable {E : Type*} [Category E] [MonoidalCategory E]
  [Preadditive E] [Linear ℂ E] [MonoidalPreadditive E] [MonoidalLinear ℂ E]
variable (J : S ⥤ Center E) [J.Monoidal] {F : S ⥤ ModuleCat.{0} ℂ} [F.Monoidal]

omit [Preadditive E] [Linear ℂ E] [MonoidalPreadditive E] [MonoidalLinear ℂ E] in
theorem passage_unit_aux {W Z : E} (P : W ⊗ Z ≅ Z ⊗ W) :
    ((α_ W (𝟙_ E) Z).inv ≫ (ρ_ W).hom ▷ Z) ≫ P.hom =
      W ◁ ((λ_ Z).hom ≫ (ρ_ Z).inv) ≫ ((α_ W Z (𝟙_ E)).inv ≫ P.hom ▷ 𝟙_ E ≫ (α_ Z W (𝟙_ E)).hom) ≫
        Z ◁ (ρ_ W).hom := by
  have t : (α_ W (𝟙_ E) Z).inv ≫ (ρ_ W).hom ▷ Z = W ◁ (λ_ Z).hom := by monoidal
  rw [t, MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc]
  congr 1
  rw [← Category.assoc, ← rightUnitor_tensor_inv, ← rightUnitor_tensor_hom,
    ← rightUnitor_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]

/-- **An adjoined vector passes a wire unchanged**: `v_X(ξ)` placed to the left of a wire `Z` and
then passed through `Z` by the passage of `X` is `v_X(ξ)` placed to the right of `Z`, after the
passage of the empty string through `Z`. -/
theorem sectorState_pass (X : S) (ξ : F.obj X) (Z : E) :
    comp (rightWhisker Z (sectorState (I := centralImage J) (F := F) X ξ))
        (source (I := centralImage J) (F := F) (centralPassage J X Z).hom) =
      comp (source (I := centralImage J) (F := F) ((λ_ Z).hom ≫ (ρ_ Z).inv))
        (leftWhisker J Z (sectorState (I := centralImage J) (F := F) X ξ)) := by
  rw [sectorState, rightWhisker_of, leftWhisker_of, comp_of_source, comp_source_of]
  congr 1
  simp only [leftCoefficient, leftRoute]
  exact passage_unit_aux _

end Generic

/-! ## The columns of the words -/


/-- The column of a word at a standard basis vector. -/
abbrev passingWordInto (U : Word L) (i : Word.Index A.F.dim U) :
    Hom (centralImage (largeCentral R)) (General.fibre A) (𝟙_ (LargeRanges d))
      ((centralImage (largeCentral R)).obj (wordRange A U)) :=
  sectorState (wordRange A U) (stdBasis A U i)

/-- The costate of a word at the conjugate of a standard basis vector. -/
abbrev passingWordOut (U : Word L) (i : Word.Index A.F.dim U) :
    Hom (centralImage (largeCentral R)) (General.fibre A)
      ((centralImage (largeCentral R)).obj (wordRange A U)) (𝟙_ (LargeRanges d)) :=
  sectorCostate (ε_ (wordRange A U) ((wordRange A U)ᘁ))
    ((passingDaggerFibre R).vectors.conjugate (wordRange A U) (stdBasis A U i))

/-- **The conjugate fibre pairs by the standard inner product.** -/
theorem passing_cap_conjugate (Z : Ranges A) (x y : (General.fibre A).obj Z) :
    fibreCap (F := General.fibre A) (ε_ Z (Zᘁ)) ((passingDaggerFibre R).vectors.conjugate Z x) y =
      star (General.vec x) ⬝ᵥ General.vec y := by
  rw [General.fibre_parseval]
  exact CoordinateAlgebra.fibreCap_conjugate_eq_sum _ General.fibreBasis
    (fun X i j => CoordinateAlgebra.cap_dualConjugationOfUnitaryFibre General.fibreBasis
      General.fibre_unitaryTensor (rangeDagger A) (fun f => General.fibre_preserves f)
      General.fibre_unitRead X i j) Z x y

/-- **The columns of a word are orthonormal**: `w_U(e_j) v_U(e_i) = δ_{ij}`. -/
theorem passingWordInto_comp_out (U : Word L) (i j : Word.Index A.F.dim U) :
    comp (passingWordInto R U i) (passingWordOut R U j) =
      source ((if i = j then (1 : ℂ) else 0) • 𝟙 (𝟙_ (LargeRanges d))) := by
  rw [sectorState_comp_costate, passing_cap_conjugate, stdBasis_inner]

theorem passing_conjBasis_apply (U : Word L) (i : Word.Index A.F.dim U) :
    conjBasis (A := A) U i = (passingDaggerFibre R).vectors.conjugate (wordRange A U) (stdBasis A U i) := by
  rw [conjBasis, Module.Basis.coe_ofEquivFun]
  change CoordinateAlgebra.conjugationFromCoordinates General.fibreBasis (wordRange A U)
      ((stdBasis A U).equivFun.symm (star (Pi.single i 1))) = _
  rw [show star (Pi.single i (1 : ℂ) : Word.Index A.F.dim U → ℂ) = Pi.single i 1 by
      funext j; rw [Pi.star_apply, Pi.single_apply]; split_ifs <;> simp,
    Module.Basis.equivFun_symm_apply]
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_smul])
    (fun hi => absurd (Finset.mem_univ i) hi), Pi.single_eq_same, one_smul]
  rfl

/-- The fibre cup of a word is the sum of its standard basis vectors against their conjugates. -/
theorem passing_word_cupRead (U : Word L) :
    transportedCup (I := General.fibre A) (η_ (wordRange A U) ((wordRange A U)ᘁ)) (1 : ℂ) =
      ∑ i, stdBasis A U i ⊗ₜ[ℂ]
        (passingDaggerFibre R).vectors.conjugate (wordRange A U) (stdBasis A U i) := by
  let _ : ExactPairing ((General.fibre A).obj (wordRange A U)) ((General.fibre A).obj ((wordRange A U)ᘁ)) :=
    transportedExactPairing (I := General.fibre A) (wordRange A U) ((wordRange A U)ᘁ)
  have eval (i j : Word.Index A.F.dim U) :
      (ε_ ((General.fibre A).obj (wordRange A U)) ((General.fibre A).obj ((wordRange A U)ᘁ))
        (conjBasis (A := A) U i ⊗ₜ[ℂ] stdBasis A U j) : ℂ) = if i = j then 1 else 0 := by
    change fibreCap (F := General.fibre A) (ε_ (wordRange A U) ((wordRange A U)ᘁ))
      (conjBasis (A := A) U i) (stdBasis A U j) = _
    rw [passing_conjBasis_apply R, passing_cap_conjugate, stdBasis_inner]
    by_cases hij : i = j
    · simp [hij]
    · simp [hij, Ne.symm hij]
  have cup := CoordinateAlgebra.cup_eq_sum_of_evaluation (stdBasis A U) (conjBasis (A := A) U) eval
  refine cup.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [passing_conjBasis_apply R]

/-- **The columns of a word resolve its identity**: `∑ v_U(e_i) w_U(e_i) = 1`. -/
theorem passing_sum_wordOut_comp_into (U : Word L) :
    ∑ i, comp (passingWordOut R U i) (passingWordInto R U i) =
      source (𝟙 ((centralImage (largeCentral R)).obj (wordRange A U))) := by
  let e := Fintype.equivFin (Word.Index A.F.dim U)
  have key := sum_sectorCostate_comp_state (C := LargeRanges d)
    (I := centralImage (largeCentral R)) (F := General.fibre A)
    (A := wordRange A U) (D := (wordRange A U)ᘁ) (fun k => stdBasis A U (e.symm k))
    (fun k => (passingDaggerFibre R).vectors.conjugate (wordRange A U) (stdBasis A U (e.symm k)))
    (by rw [passing_word_cupRead R]; exact (Equiv.sum_comp e.symm _).symm)
  rw [← key]
  exact (Equiv.sum_comp e.symm (fun i => comp (passingWordOut R U i) (passingWordInto R U i))).symm

/-- **The costate is the adjoint of the column.** -/
theorem passing_daggerOpened_wordInto (U : Word L) (i : Word.Index A.F.dim U) :
    (passingDaggerFibre R).daggerOpened.adjoint (passingWordInto R U i) = passingWordOut R U i :=
  openedAdjoint_sectorState (passingDaggerFibre R) _ _

/-- A column followed by the image of a coefficient arrow is the column of the transported vector. -/
theorem passing_sectorState_comp_source_map {X Y : Ranges A} (a : X ⟶ Y) (v : (General.fibre A).obj X) :
    comp (sectorState (I := centralImage (largeCentral R)) X v)
        (source ((centralImage (largeCentral R)).map a)) =
      sectorState Y ((General.fibre A).map a v) := by
  rw [sectorState, comp_of_source, ← rightUnitor_naturality, of_balance]
  rfl

/-- The comparison of the image of a tensor word with the tensor product of the images. -/
abbrev passingWordSplit (U W : Word L) :
    (centralImage (largeCentral R)).obj (wordRange A (U.tensor W)) ⟶
      (centralImage (largeCentral R)).obj (wordRange A U) ⊗
        (centralImage (largeCentral R)).obj (wordRange A W) :=
  (centralImage (largeCentral R)).map (wordTensorHom A U W) ≫
    δ (centralImage (largeCentral R)) (wordRange A U) (wordRange A W)

set_option maxHeartbeats 400000 in
/-- **The column of a tensor word is the tensor product of the columns.** -/
theorem passingWordInto_tensor (U W : Word L) (i : Word.Index A.F.dim U) (k : Word.Index A.F.dim W) :
    comp (source (λ_ (𝟙_ (LargeRanges d))).inv)
        (tensorArrow (largeCentral R) (passingWordInto R U i) (passingWordInto R W k)) =
      comp (passingWordInto R (U.tensor W) (i, k)) (source (passingWordSplit R U W)) := by
  rw [tensorArrow_sectorState, ← fibre_wordTensorHom, ← passing_sectorState_comp_source_map]
  have h1 := comp_assoc (passingWordInto R (U.tensor W) (i, k))
    (source ((centralImage (largeCentral R)).map (wordTensorHom A U W)))
    (source (δ (centralImage (largeCentral R)) (wordRange A U) (wordRange A W)))
  have h2 := source_comp (I := centralImage (largeCentral R)) (F := General.fibre A)
    ((centralImage (largeCentral R)).map (wordTensorHom A U W))
    (δ (centralImage (largeCentral R)) (wordRange A U) (wordRange A W))
  exact h1.trans (congrArg _ h2)

variable (rows : ∀ X : C, d.toComplexDagger.RowState X) (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y))

set_option maxHeartbeats 400000 in
include rows fin in
/-- **Adjoining ordinary coordinates** (Lemma 13.33), for a scalar calculus that passes a calculus
which need not be symmetric. The adjoined vectors `v_X(ξ)` of the opening of a realization `R` that
passes `C` are linear in `ξ`; the maps of the small calculus carry them as the coordinates
prescribe; they are multiplicative on strings; the costates are their adjoints, the columns of
every word are orthonormal and resolve its identity; the large calculus embeds in the enlarged one;
the closed diagrams are separated by unital multiplicative functionals commuting with the adjoint;
and the adjoined vectors pass every wire `Z` of the large calculus unchanged,
`P_{X Z} (v_X(ξ) ⊗ 1) = 1 ⊗ v_X(ξ)`, up to the unit constraints (the passage `P_{X Z}` is described
by `largeCentral_passage`). -/
theorem passingAdjoinedVectors :
    -- linear in the coordinate vector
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
          (leftWhisker (largeCentral R) Z (sectorState (I := centralImage (largeCentral R)) X ξ))) :=
  ⟨fun _ _ _ => of_add_right _ _ _ _, fun _ _ _ => of_smul_right _ _ _ _,
    fun a ξ => passing_sectorState_comp_source_map R a ξ, fun U W i k => passingWordInto_tensor R U W i k,
    fun U i => passing_daggerOpened_wordInto R U i, fun U i j => passingWordInto_comp_out R U i j,
    fun U => passing_sum_wordOut_comp_into R U, fun X Y => passing_source_injective R X Y,
    fun b hb => exists_passingFunctional R rows fin b hb, fun X ξ Z => sectorState_pass (largeCentral R) X ξ Z⟩

end SymPlGH.Paper.OneSided
