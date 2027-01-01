module

public import SymPlGH.Tensor.Symmetry.RealColumnTensor
public import SymPlGH.Tensor.Symmetry.MatchRealization
public import SymPlGH.Tensor.Symmetry.Bending
public import SymPlGH.Tensor.Symmetry.Signs

/-!
# The ordinary fibre on matching words

Theorem 13.32, evaluating the columns: at any character `χ` the maps
`f ↦ [χ(w_{U'}(e_j) f v_U(e_i))]` give an ordinary unitary fibre functor on the words.

An arrow `f` of `C` between the objects of two words is an arrow between their images in the
self-adjoint ranges (`wordLift`). At a multiplicative functional `ψ` on the opened scalars which
commutes with the adjoint, its matrix `wordMat ψ f` is the matrix of the columns. The matrices
are linear, functorial, carry adjoints to conjugate transposes and tensor products to Kronecker
products, read the images of generated maps as the generated matrices, and are injective: the
bent arrow is a state, and the squared norm of a state is a scalar read as itself.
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

variable {I : Type} {n : I → ℕ}
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  {V : I × Bool → C} {D : ExchangedDuals V} {d : MonoidalDagger C} (h : MatchHyp n D d)

omit [SymmetricCategory C] [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] in
/-- Composing with identities on both sides returns the morphism. -/
theorem id_sandwich {A B : C} (p : A ⟶ A) (q : B ⟶ B) (hp : p = 𝟙 A) (hq : q = 𝟙 B) (f : A ⟶ B) :
    p ≫ f ≫ q = f := by
  rw [hp, hq, Category.id_comp, Category.comp_id]

/-- An arrow between the objects of two words, between their images in the self-adjoint
ranges. -/
def wordLift {X Y : Word (I × Bool)} (f : wordObj V X ⟶ wordObj V Y) :
    (centralImage (realCentral (matchReal h))).obj (wordRange (matchRange n) X) ⟶
      (centralImage (realCentral (matchReal h))).obj (wordRange (matchRange n) Y) :=
  ObjectProperty.homMk ⟨f, id_sandwich _ _ ((matchFunctor n D d h).map_id (⟨X⟩ : Obj (matchRange n).F))
    ((matchFunctor n D d h).map_id (⟨Y⟩ : Obj (matchRange n).F)) f⟩

/-- Word lifts respect composition. -/
theorem wordLift_comp {X Y Z : Word (I × Bool)} (f : wordObj V X ⟶ wordObj V Y)
    (g : wordObj V Y ⟶ wordObj V Z) : wordLift h (f ≫ g) = wordLift h f ≫ wordLift h g :=
  DaggerKaroubi.underlying_injective d.toComplexDagger rfl

/-- Word lifts respect identities. -/
theorem wordLift_id (X : Word (I × Bool)) :
    wordLift h (𝟙 (wordObj V X)) = 𝟙 ((centralImage (realCentral (matchReal h))).obj (wordRange (matchRange n) X)) :=
  DaggerKaroubi.underlying_injective d.toComplexDagger
    ((matchFunctor n D d h).map_id (⟨X⟩ : Obj (matchRange n).F)).symm

/-- Word lifts respect adjoints. -/
theorem wordLift_adjoint {X Y : Word (I × Bool)} (f : wordObj V X ⟶ wordObj V Y) :
    wordLift h (d.adjoint f) = (oldDagger d).adjoint (wordLift h f) :=
  DaggerKaroubi.underlying_injective d.toComplexDagger rfl

/-- Word lifts are additive. -/
theorem wordLift_add {X Y : Word (I × Bool)} (f g : wordObj V X ⟶ wordObj V Y) :
    wordLift h (f + g) = wordLift h f + wordLift h g :=
  DaggerKaroubi.underlying_injective d.toComplexDagger rfl

/-- Word lifts are linear in scalars. -/
theorem wordLift_smul {X Y : Word (I × Bool)} (c : ℂ) (f : wordObj V X ⟶ wordObj V Y) :
    wordLift h (c • f) = c • wordLift h f :=
  DaggerKaroubi.underlying_injective d.toComplexDagger rfl

/-- The image of a generated map is the image of the coefficient arrow. -/
theorem wordLift_map {X Y : Word (I × Bool)} (a : wordRange (matchRange n) X ⟶ wordRange (matchRange n) Y) :
    wordLift h ((matchFunctor n D d h).map a.hom.f) = (centralImage (realCentral (matchReal h))).map a :=
  DaggerKaroubi.underlying_injective d.toComplexDagger rfl

/-- The word split has identity underlying morphism. -/
theorem underlying_wordSplit (X Y : Word (I × Bool)) :
    DaggerKaroubi.underlying d.toComplexDagger (wordSplit (matchReal h) X Y) = 𝟙 (wordObj V (X.tensor Y)) := by
  have e : DaggerKaroubi.underlying d.toComplexDagger (wordSplit (matchReal h) X Y) =
      (matchFunctor n D d h).map (𝟙 (⟨X.tensor Y⟩ : Obj (matchRange n).F)) ≫
        (matchFunctor n D d h).map (𝟙 (⟨X⟩ : Obj (matchRange n).F) ⊗ₘ 𝟙 (⟨Y⟩ : Obj (matchRange n).F)) :=
    congrArg (fun t => (matchFunctor n D d h).map (𝟙 (⟨X.tensor Y⟩ : Obj (matchRange n).F)) ≫ t)
      ((underlying_δ (matchReal h) (wordRange (matchRange n) X) (wordRange (matchRange n) Y)).trans
        (Category.comp_id _))
  exact e.trans (map_id_tensor_id (matchFunctor n D d h) (⟨X⟩ : Obj (matchRange n).F) ⟨Y⟩)

/-- **The image of a tensor product of arrows** is the tensor product of the images between the
tensor words. -/
theorem wordLift_tensor {X X' Y Y' : Word (I × Bool)} (f : wordObj V X ⟶ wordObj V X')
    (g : wordObj V Y ⟶ wordObj V Y') :
    wordLift h (X := X.tensor Y) (Y := X'.tensor Y') (f ⊗ₘ g) = wordSplit (matchReal h) X Y ≫ (wordLift h f ⊗ₘ wordLift h g) ≫
      (oldDagger d).adjoint (wordSplit (matchReal h) X' Y') := by
  apply DaggerKaroubi.underlying_injective d.toComplexDagger
  have hq : d.adjoint (DaggerKaroubi.underlying d.toComplexDagger (wordSplit (matchReal h) X' Y')) =
      𝟙 (wordObj V (X'.tensor Y')) := by
    rw [underlying_wordSplit]
    exact d.adjoint_id _
  exact (id_sandwich _ _ (underlying_wordSplit h X Y) hq (f ⊗ₘ g)).symm

variable (ψ : Hom (centralImage (realCentral (matchReal h))) (fibre (matchRange n)) (𝟙_ (OldRanges d))
  (𝟙_ (OldRanges d)) →ₗ[ℂ] ℂ)

/-- **The matrix of an arrow between words** at the scalar functional `ψ`. -/
def wordMat {X Y : Word (I × Bool)} (f : wordObj V X ⟶ wordObj V Y) :
    Matrix (Word.Index (matchRange n).F.dim Y) (Word.Index (matchRange n).F.dim X) ℂ :=
  colMat (matchReal h) ψ (source (wordLift h f))

/-- The word matrix is additive. -/
theorem wordMat_add {X Y : Word (I × Bool)} (f g : wordObj V X ⟶ wordObj V Y) :
    wordMat h ψ (f + g) = wordMat h ψ f + wordMat h ψ g := by
  ext j i
  simp only [wordMat, wordLift_add, source_add, colMat_apply, map_add, LinearMap.add_apply,
    Matrix.add_apply]

/-- The word matrix commutes with scalars. -/
theorem wordMat_smul {X Y : Word (I × Bool)} (c : ℂ) (f : wordObj V X ⟶ wordObj V Y) :
    wordMat h ψ (c • f) = c • wordMat h ψ f := by
  ext j i
  simp only [wordMat, wordLift_smul, source_smul, colMat_apply, map_smul, LinearMap.smul_apply,
    Matrix.smul_apply]

/-- If the character is 1 on the unit identity, the word matrix of an identity is the identity
    matrix. -/
theorem wordMat_id (hone : ψ (source (𝟙 (𝟙_ (OldRanges d)))) = 1) (X : Word (I × Bool)) :
    wordMat h ψ (𝟙 (wordObj V X)) = 1 := by
  rw [wordMat, wordLift_id]
  exact colMat_id (matchReal h) ψ hone X

/-- For a multiplicative scalar reading, the matrix of a composite is the product of the matrices
    in reverse order. -/
theorem wordMat_comp (hmul : ∀ a b, ψ (comp a b) = ψ a * ψ b) {X Y Z : Word (I × Bool)}
    (f : wordObj V X ⟶ wordObj V Y) (g : wordObj V Y ⟶ wordObj V Z) :
    wordMat h ψ (f ≫ g) = wordMat h ψ g * wordMat h ψ f := by
  rw [wordMat, wordLift_comp, ← source_comp]
  exact colMat_comp (matchReal h) ψ hmul _ _

/-- For a reading that turns daggers of scalars into conjugates, the matrix of the dagger of a
    morphism is the conjugate transpose of its matrix. -/
theorem wordMat_adjoint
    (hstar : ∀ a, ψ ((realDaggerFibre (matchReal h)).daggerOpened.adjoint a) = star (ψ a))
    {X Y : Word (I × Bool)} (f : wordObj V X ⟶ wordObj V Y) :
    wordMat h ψ (d.adjoint f) = (wordMat h ψ f)ᴴ := by
  rw [wordMat, wordLift_adjoint, ← DaggerFibre.daggerOpened_source]
  exact colMat_adjoint (matchReal h) ψ hstar _

variable (unitary : ∀ X Y : C, d.adjoint (β_ X Y).hom = (β_ X Y).inv)

include unitary in
/-- If the character is multiplicative, the word matrix of a tensor product is the Kronecker
    product of the word matrices. -/
theorem wordMat_tensor (hmul : ∀ a b, ψ (comp a b) = ψ a * ψ b) {X X' Y Y' : Word (I × Bool)}
    (f : wordObj V X ⟶ wordObj V X') (g : wordObj V Y ⟶ wordObj V Y') :
    wordMat h ψ (X := X.tensor Y) (Y := X'.tensor Y') (f ⊗ₘ g) = wordMat h ψ f ⊗ₖ wordMat h ψ g := by
  rw [wordMat, wordLift_tensor, ← source_comp (wordSplit (matchReal h) X Y),
    ← source_comp (wordLift h f ⊗ₘ wordLift h g), ← real_tensorArrow_source (matchReal h), ← comp_assoc]
  exact colMat_tensor (matchReal h) unitary ψ hmul _ _

/-- If the character is 1 on the unit identity, the word matrix of the image of a range morphism is
    its reading. -/
theorem wordMat_map (hone : ψ (source (𝟙 (𝟙_ (OldRanges d)))) = 1) {X Y : Word (I × Bool)}
    (a : wordRange (matchRange n) X ⟶ wordRange (matchRange n) Y) :
    wordMat h ψ ((matchFunctor n D d h).map a.hom.f) = Obj.read a.hom.f := by
  exact (congrArg (fun t => colMat (matchReal h) ψ (source t)) (wordLift_map h a)).trans
    (colMat_source_map (matchReal h) ψ hone a)

include unitary in
/-- **The matrices are injective**: the bent arrow is a state with zero matrix, its squared norm
is a scalar read as itself, hence zero, and a state of zero squared norm vanishes. -/
theorem wordMat_injective (hone : ψ (source (𝟙 (𝟙_ (OldRanges d)))) = 1)
    (hmul : ∀ a b, ψ (comp a b) = ψ a * ψ b)
    (hstar : ∀ a, ψ ((realDaggerFibre (matchReal h)).daggerOpened.adjoint a) = star (ψ a))
    (unit : ScalarSimple (𝟙_ C)) {X Y : Word (I × Bool)} (f : wordObj V X ⟶ wordObj V Y)
    (hf : wordMat h ψ f = 0) : f = 0 := by
  apply bend_injective D d f
  have hx : wordMat h ψ (X := .empty) (Y := Y.tensor (dualW X)) (bend D d f) = 0 := by
    rw [bend, wordMat_comp h ψ hmul (X := .empty) (Y := X.tensor (dualW X)), ← tensorHom_id,
      wordMat_tensor h ψ unitary hmul, hf, Matrix.zero_kronecker, Matrix.zero_mul]
  have hsq : wordMat h ψ (X := .empty) (Y := .empty) (bend D d f ≫ d.adjoint (bend D d f)) = 0 := by
    rw [wordMat_comp h ψ hmul (Y := Y.tensor (dualW X)), wordMat_adjoint h ψ hstar, hx,
      Matrix.mul_zero]
  have hc := scal_spec unit (bend D d f ≫ d.adjoint (bend D d f))
  rw [hc, wordMat_smul, wordMat_id h ψ hone] at hsq
  have h0 : scal unit (bend D d f ≫ d.adjoint (bend D d f)) = 0 := by
    simpa using congrFun (congrFun hsq ()) ()
  apply h.pos
  rw [hc, h0, zero_smul]

include unitary in
/-- **A multiplicative functional on the opened scalars commuting with the adjoint**, from a
character of the opening Lemma 13.33. -/
theorem exists_wordFunctional (rows : ∀ X : C, d.toComplexDagger.RowState X)
    (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)) (unit : ScalarSimple (𝟙_ C)) :
    ∃ ψ : Hom (centralImage (realCentral (matchReal h))) (fibre (matchRange n)) (𝟙_ (OldRanges d))
        (𝟙_ (OldRanges d)) →ₗ[ℂ] ℂ,
      ψ (source (𝟙 (𝟙_ (OldRanges d)))) = 1 ∧ (∀ a b, ψ (comp a b) = ψ a * ψ b) ∧
        ∀ a, ψ ((realDaggerFibre (matchReal h)).daggerOpened.adjoint a) = star (ψ a) :=
  exists_realFunctional_unit (matchReal h) unitary rows fin unit

end SymPlGH.Tensor.Symmetry
