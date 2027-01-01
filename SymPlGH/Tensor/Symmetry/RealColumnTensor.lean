module

public import SymPlGH.Tensor.Symmetry.RealColumns
public import SymPlGH.Tensor.Symmetry.Changed
public import SymPlGH.Literature.CompactOpeningStateTensor

/-!
# The tensor formula for the columns of words

Theorem 13.32, evaluating the columns: the column of a tensor word at a product
basis vector is the tensor product of the columns (`wordInto_tensor`), and dually for the
costates (`wordOut_tensor`). At a multiplicative functional on the opened scalars the matrix of
a tensor product of arrows is the Kronecker product of the matrices (`colMat_tensor`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Tensor.Symmetry

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.General SymPlGH.CompactOpening
open SymPlGH.ComplexDagger SymPlGH.NeutralReconstruction
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped Matrix Kronecker

universe u v

variable {L : Type} {A : RangeAlphabet L}
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  {d : MonoidalDagger C} (R : StrictDaggerReal A d)

variable (A) in
/-- The tensor word is the tensor product of the word ranges. -/
def wordTensorHom (U W : Word L) : wordRange A (U.tensor W) ⟶ wordRange A U ⊗ wordRange A W :=
  ObjectProperty.homMk ⟨𝟙 (⟨U.tensor W⟩ : Obj A.F), by
    change 𝟙 (⟨U.tensor W⟩ : Obj A.F) ≫ 𝟙 _ ≫
      (𝟙 (⟨U⟩ : Obj A.F) ⊗ₘ 𝟙 (⟨W⟩ : Obj A.F)) =
        𝟙 (⟨U.tensor W⟩ : Obj A.F)
    rw [id_tensorHom_id]
    simp only [Category.id_comp]
    exact Category.comp_id _⟩

/-- The identity applied to a product unit vector is the product of unit vectors. -/
theorem one_mulVec_single_prod {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (M : Matrix (α × β) (α × β) ℂ) (hM : M = 1) (i a : α) (k b : β) :
    (M *ᵥ Pi.single (i, k) 1) (a, b) = (Pi.single i (1 : ℂ) : α → ℂ) a * (Pi.single k (1 : ℂ) : β → ℂ) b := by
  subst hM
  rw [Matrix.one_mulVec, Pi.single_apply, Pi.single_apply, Pi.single_apply]
  by_cases ha : a = i <;> by_cases hb : b = k <;> simp [ha, hb]

/-- The fibre of the word tensor hom sends a product basis vector to the tensor of basis vectors. -/
theorem fibre_wordTensorHom (U W : Word L) (i : Word.Index A.F.dim U)
    (k : Word.Index A.F.dim W) :
    (General.fibre A).map (wordTensorHom A U W) (stdBasis A (U.tensor W) (i, k)) =
      μ (General.fibre A) (wordRange A U) (wordRange A W)
        (stdBasis A U i ⊗ₜ[ℂ] stdBasis A W k) := by
  apply General.vec_ext
  funext p
  obtain ⟨a, b⟩ := p
  rw [General.vec_map, General.vec_μ, vec_stdBasis, vec_stdBasis, vec_stdBasis]
  exact one_mulVec_single_prod _ rfl i a k b

omit [SymmetricCategory C] [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] in
/-- The image of the identity of a tensor product composed with the image of the tensor of
    identities is the identity. -/
theorem map_id_tensor_id {𝒟 : Type*} [Category 𝒟] [MonoidalCategory 𝒟] (G : 𝒟 ⥤ C) (A B : 𝒟) :
    G.map (𝟙 (A ⊗ B)) ≫ G.map (𝟙 A ⊗ₘ 𝟙 B) = 𝟙 (G.obj (A ⊗ B)) := by
  rw [id_tensorHom_id, ← G.map_comp, Category.comp_id, G.map_id]

/-- The comparison of the image of a tensor word with the tensor product of the images. -/
abbrev wordSplit (U W : Word L) :
    (centralImage (realCentral R)).obj (wordRange A (U.tensor W)) ⟶
      (centralImage (realCentral R)).obj (wordRange A U) ⊗
        (centralImage (realCentral R)).obj (wordRange A W) :=
  (centralImage (realCentral R)).map (wordTensorHom A U W) ≫
    δ (centralImage (realCentral R)) (wordRange A U) (wordRange A W)

/-- **The column of a tensor word is the tensor product of the columns.** -/
theorem wordInto_tensor (U W : Word L) (i : Word.Index A.F.dim U)
    (k : Word.Index A.F.dim W) :
    comp (source (λ_ (𝟙_ (OldRanges d))).inv)
        (tensorArrow (realCentral R) (wordInto R U i) (wordInto R W k)) =
      comp (wordInto R (U.tensor W) (i, k)) (source (wordSplit R U W)) := by
  rw [tensorArrow_sectorState, ← source_comp, ← comp_assoc, sectorState_comp_source_map,
    fibre_wordTensorHom]

variable (unitary : ∀ X Y : C, d.adjoint (β_ X Y).hom = (β_ X Y).inv)

include unitary in
/-- The opened adjoint of a tensor product of arrows. -/
theorem adjoint_tensorArrow {X Y Z W : OldRanges d}
    (a : Hom (centralImage (realCentral R)) (General.fibre A) X Y)
    (b : Hom (centralImage (realCentral R)) (General.fibre A) Z W) :
    (realDaggerFibre R).daggerOpened.adjoint (tensorArrow (realCentral R) a b) =
      tensorArrow (realCentral R) ((realDaggerFibre R).daggerOpened.adjoint a)
        ((realDaggerFibre R).daggerOpened.adjoint b) :=
  daggerOpened_tensorArrow (realCentral R) (realDaggerFibre R) (realPassage_unitary R unitary) a b

/-- The opened adjoint of a composite. -/
theorem daggerOpened_comp {X Y Z : OldRanges d}
    (a : Hom (centralImage (realCentral R)) (General.fibre A) X Y)
    (b : Hom (centralImage (realCentral R)) (General.fibre A) Y Z) :
    (realDaggerFibre R).daggerOpened.adjoint (comp a b) =
      comp ((realDaggerFibre R).daggerOpened.adjoint b)
        ((realDaggerFibre R).daggerOpened.adjoint a) :=
  (realDaggerFibre R).daggerOpened.adjoint_comp a b

/-- The coend adjoint of a column is the costate. -/
theorem daggerOpened_wordInto (U : Word L) (i : Word.Index A.F.dim U) :
    (realDaggerFibre R).daggerOpened.adjoint (wordInto R U i) = wordOut R U i :=
  wordOut_eq_adjoint R U i

set_option maxHeartbeats 4000000 in
include unitary in
/-- **The costate of a tensor word is the tensor product of the costates.** -/
theorem wordOut_tensor (U W : Word L) (j : Word.Index A.F.dim U)
    (l : Word.Index A.F.dim W) :
    comp (tensorArrow (realCentral R) (wordOut R U j) (wordOut R W l))
        (source (λ_ (𝟙_ (OldRanges d))).hom) =
      comp (source ((oldDagger d).adjoint (wordSplit R U W))) (wordOut R (U.tensor W) (j, l)) := by
  have hl : (oldDagger d).adjoint (λ_ (𝟙_ (OldRanges d))).inv = (λ_ (𝟙_ (OldRanges d))).hom := by
    rw [← (oldDagger d).adjoint_leftUnitor, (oldDagger d).adjoint_adjoint]
  have L1 := daggerOpened_comp R (source (λ_ (𝟙_ (OldRanges d))).inv)
    (tensorArrow (realCentral R) (wordInto R U j) (wordInto R W l))
  have L2 := adjoint_tensorArrow R unitary (wordInto R U j) (wordInto R W l)
  have L3 := DaggerFibre.daggerOpened_source (realDaggerFibre R) (λ_ (𝟙_ (OldRanges d))).inv
  have R1 := daggerOpened_comp R (wordInto R (U.tensor W) (j, l)) (source (wordSplit R U W))
  have R2 := DaggerFibre.daggerOpened_source (realDaggerFibre R) (wordSplit R U W)
  have e := congrArg (fun x => (realDaggerFibre R).daggerOpened.adjoint x) (wordInto_tensor R U W j l)
  rw [← daggerOpened_wordInto R U j, ← daggerOpened_wordInto R W l,
    ← daggerOpened_wordInto R (U.tensor W) (j, l), ← hl, ← L3, ← L2]
  refine L1.symm.trans (e.trans (R1.trans ?_))
  rw [R2]

set_option maxHeartbeats 4000000 in
/-- The interchange of tensor product and composition in the opening of a realization. -/
theorem real_tensorArrow_comp {X Y Z U W T : OldRanges d}
    (a : Hom (centralImage (realCentral R)) (General.fibre A) X Y)
    (b : Hom (centralImage (realCentral R)) (General.fibre A) U W)
    (c : Hom (centralImage (realCentral R)) (General.fibre A) Y Z)
    (e : Hom (centralImage (realCentral R)) (General.fibre A) W T) :
    comp (tensorArrow (realCentral R) a b) (tensorArrow (realCentral R) c e) =
      tensorArrow (realCentral R) (comp a c) (comp b e) :=
  tensorArrow_comp (realCentral R) a b c e

set_option maxHeartbeats 4000000 in
/-- Two opened scalars of a realization: their tensor product read through the left
unitor is their composite. -/
theorem real_unit_tensorArrow
    (a b : Hom (centralImage (realCentral R)) (General.fibre A) (𝟙_ (OldRanges d))
      (𝟙_ (OldRanges d))) :
    comp (comp (source (λ_ (𝟙_ (OldRanges d))).inv) (tensorArrow (realCentral R) a b))
        (source (λ_ (𝟙_ (OldRanges d))).hom) = comp a b :=
  unit_tensorArrow (realCentral R) a b

set_option maxHeartbeats 4000000 in
/-- The tensor product of two old arrows in the opening of a realization. -/
theorem real_tensorArrow_source {X Y U W : OldRanges d} (f : X ⟶ Y) (g : U ⟶ W) :
    tensorArrow (realCentral R)
        (source (I := centralImage (realCentral R)) (F := General.fibre A) f) (source g) =
      source (f ⊗ₘ g) :=
  tensorArrow_source (realCentral R) f g

set_option maxHeartbeats 4000000 in
/-- The coend adjoint of an old arrow in the opening of a realization. -/
theorem real_daggerOpened_source {X Y : OldRanges d} (f : X ⟶ Y) :
    (realDaggerFibre R).daggerOpened.adjoint
        (source (I := centralImage (realCentral R)) (F := General.fibre A) f) =
      source ((oldDagger d).adjoint f) :=
  DaggerFibre.daggerOpened_source (realDaggerFibre R) f

/-- The tensor product of two opened arrows between words, read between the tensor words. -/
def tensorWords {U U' W W' : Word L}
    (f : Hom (centralImage (realCentral R)) (General.fibre A)
      ((centralImage (realCentral R)).obj (wordRange A U))
      ((centralImage (realCentral R)).obj (wordRange A U')))
    (g : Hom (centralImage (realCentral R)) (General.fibre A)
      ((centralImage (realCentral R)).obj (wordRange A W))
      ((centralImage (realCentral R)).obj (wordRange A W'))) :
    Hom (centralImage (realCentral R)) (General.fibre A)
      ((centralImage (realCentral R)).obj (wordRange A (U.tensor W)))
      ((centralImage (realCentral R)).obj (wordRange A (U'.tensor W'))) :=
  comp (comp (source (wordSplit R U W)) (tensorArrow (realCentral R) f g))
    (source ((oldDagger d).adjoint (wordSplit R U' W')))

variable (ψ : Hom (centralImage (realCentral R)) (General.fibre A) (𝟙_ (OldRanges d))
  (𝟙_ (OldRanges d)) →ₗ[ℂ] ℂ)

set_option maxHeartbeats 1000000 in
include unitary in
/-- **The matrix of a tensor product is the Kronecker product of the matrices.** -/
theorem colMat_tensor (hmul : ∀ a b, ψ (comp a b) = ψ a * ψ b) {U U' W W' : Word L}
    (f : Hom (centralImage (realCentral R)) (General.fibre A)
      ((centralImage (realCentral R)).obj (wordRange A U))
      ((centralImage (realCentral R)).obj (wordRange A U')))
    (g : Hom (centralImage (realCentral R)) (General.fibre A)
      ((centralImage (realCentral R)).obj (wordRange A W))
      ((centralImage (realCentral R)).obj (wordRange A W'))) :
    colMat R ψ (tensorWords R f g) = colMat R ψ f ⊗ₖ colMat R ψ g := by
  ext ⟨j, l⟩ ⟨i, k⟩
  rw [colMat_apply, Matrix.kroneckerMap_apply, colMat_apply, colMat_apply, ← hmul,
    ← real_unit_tensorArrow, tensorWords]
  congr 1
  rw [← real_tensorArrow_comp, ← real_tensorArrow_comp]
  exact comp_sandwich _ _ _ _ _ _ _ _ _ (wordInto_tensor R U W i k)
    (wordOut_tensor R unitary U' W' j l)

set_option maxHeartbeats 8000000 in
/-- The column of a tensor word against a tensor product of two costates of the unit. -/
theorem wordInto_tensor_comp (U W : Word L) (i : Word.Index A.F.dim U) (k : Word.Index A.F.dim W)
    (a : Hom (centralImage (realCentral R)) (General.fibre A)
      ((centralImage (realCentral R)).obj (wordRange A U)) (𝟙_ (OldRanges d)))
    (b : Hom (centralImage (realCentral R)) (General.fibre A)
      ((centralImage (realCentral R)).obj (wordRange A W)) (𝟙_ (OldRanges d))) :
    comp (wordInto R (U.tensor W) (i, k)) (comp (source (wordSplit R U W))
      (comp (tensorArrow (realCentral R) a b) (source (λ_ (𝟙_ (OldRanges d))).hom))) =
      comp (comp (wordInto R U i) a) (comp (wordInto R W k) b) := by
  calc _ = comp (comp (wordInto R (U.tensor W) (i, k)) (source (wordSplit R U W)))
          (comp (tensorArrow (realCentral R) a b) (source (λ_ (𝟙_ (OldRanges d))).hom)) :=
        (comp_assoc _ _ _).symm
    _ = comp (comp (source (λ_ (𝟙_ (OldRanges d))).inv)
          (tensorArrow (realCentral R) (wordInto R U i) (wordInto R W k)))
          (comp (tensorArrow (realCentral R) a b) (source (λ_ (𝟙_ (OldRanges d))).hom)) :=
        congrArg (fun z => comp z _) (wordInto_tensor R U W i k).symm
    _ = comp (comp (source (λ_ (𝟙_ (OldRanges d))).inv)
          (comp (tensorArrow (realCentral R) (wordInto R U i) (wordInto R W k))
            (tensorArrow (realCentral R) a b))) (source (λ_ (𝟙_ (OldRanges d))).hom) := by
        simp only [comp_assoc]
    _ = comp (comp (source (λ_ (𝟙_ (OldRanges d))).inv)
          (tensorArrow (realCentral R) (comp (wordInto R U i) a) (comp (wordInto R W k) b)))
          (source (λ_ (𝟙_ (OldRanges d))).hom) :=
        congrArg (fun z => comp (comp (source (λ_ (𝟙_ (OldRanges d))).inv) z) _)
          (real_tensorArrow_comp R _ _ _ _)
    _ = _ := real_unit_tensorArrow R _ _

end SymPlGH.Tensor.Symmetry
