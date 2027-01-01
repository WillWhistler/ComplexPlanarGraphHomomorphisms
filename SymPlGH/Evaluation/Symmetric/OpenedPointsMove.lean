module

public import SymPlGH.Evaluation.Symmetric.LabelFermionFibre
public import SymPlGH.Evaluation.Symmetric.OpenedCodeFibre
public import SymPlGH.Evaluation.Symmetric.ReadingFibreMor

/-!
# The move of a fermion carries the opened points of the code

See Lemmas 17.16 and 17.27: the code fibre has no off-diagonal blocks between the two partners, hence is even.

The vector of an opened point `p : 𝟙 → K` at a label `a` is `λ⁻¹ ≫ (p ▷ a)`. Whiskering it on the right by the
fermion and identifying `a ⊗ f` with the flipped label is the vector of the same point at the flipped label
(`FermionMove.moveHom_pointHom`): the point sits on the left of the label and the fermion on its right. So the matrix
of the move of the fermion through the code letter carries the coordinates of every opened point at a label to its
coordinates at the flipped label (`GeneratedReading.fermionMoveMat_pointVec`). The fibres of all morphisms between the
readings of words commute with the move (`GeneratedReading.fibreMor_fermionMoveMat`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces OrderedCoordinateMatrix
open SymPlGH.Evaluation.Ordinary (flipLabel)
open scoped Matrix

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}

namespace FermionMove

variable {J₀ : Type} {P : PointedLabels d (J₀ × Bool)} {f : Q} {ε : f ⊗ f ≅ 𝟙_ Q} (Mv : FermionMove P f ε)

/-- **The move of the fermion carries the vector of a point at a label to its vector at the flipped label.** -/
theorem moveHom_pointHom {K : Q} (p : 𝟙_ Q ⟶ K) (a : J₀ × Bool) :
    Mv.moveHom (X := K) (c := a) (P.pointHom p a) = P.pointHom p (flipLabel a) := by
  simp only [moveHom, PointedLabels.pointHom, MonoidalCategory.comp_whiskerRight, Category.assoc]
  have h1 : (p ▷ P.obj a ▷ f) ≫ (α_ K (P.obj a) f).hom ≫ (K ◁ (Mv.w a).hom) =
      (α_ (𝟙_ Q) (P.obj a) f).hom ≫ (𝟙_ Q ◁ (Mv.w a).hom) ≫ (p ▷ P.obj (flipLabel a)) := by
    rw [associator_naturality_left_assoc, whisker_exchange]
  rw [h1]
  have h2 : ((λ_ (P.obj a)).inv ▷ f) ≫ (α_ (𝟙_ Q) (P.obj a) f).hom = (λ_ (P.obj a ⊗ f)).inv := by
    monoidal
  rw [reassoc_of% h2, ← leftUnitor_inv_naturality_assoc, Iso.inv_hom_id_assoc]

end FermionMove

section Fibre

variable [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)] {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {P : PointedLabels d (J₀ × Bool)} {f : Q} {ε : f ⊗ f ≅ 𝟙_ Q} (Mv : FermionMove P f ε)

namespace GeneratedReading

variable {ι : Type} {F : Alphabet (Option ι)} (R : GeneratedReading d F) {D : ℕ}
  (O : OpenedPoints d (R.w (.letter none)) D)

/-- **The move of the fermion through the code letter carries the opened points** (Lemma 17.16): the coordinates of
an opened point at a label go to its coordinates at the flipped label. -/
theorem fermionMoveMat_pointVec (a : J₀ × Bool) (i : Fin D) :
    R.fermionMoveMat Mv (.letter none) a a *ᵥ R.pointVec P O a i = R.pointVec P O (flipLabel a) i := by
  rw [fermionMoveMat_mulVec, decode_pointVec]
  change coord _ (Mv.moveLin (R.w (.letter none)) a a ((P.rowState a).vector _ (P.pointHom (O.pt i) a))) = _
  rw [FermionMove.moveLin_vector, Mv.moveHom_pointHom]
  rfl

/-- **The fibres of the morphisms between readings of words commute with the move of the fermion** (Lemma 17.16):
the move whiskers the fermion on the right of the labels, natural for every morphism on the left. -/
theorem fibreMor_fermionMoveMat {X Y : Word (Option ι)} (u : R.w X ⟶ R.w Y) (a c : J₀ × Bool) :
    R.fibreMor P u (flipLabel a) (flipLabel c) * R.fermionMoveMat Mv X a c =
      R.fermionMoveMat Mv Y a c * R.fibreMor P u a c := by
  unfold fibreMor fermionMoveMat
  rw [← basisMat_comp, ← basisMat_comp, Mv.moveLin_natural]

end GeneratedReading

end Fibre

end SymPlGH.Evaluation.Symmetric
