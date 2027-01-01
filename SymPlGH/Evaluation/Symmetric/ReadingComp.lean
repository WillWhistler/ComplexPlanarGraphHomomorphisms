module

public import SymPlGH.Evaluation.Symmetric.LabelRegularFibre

/-!
# Composing a reading of generated maps with a dagger tensor functor

Lemma 17.16: the reading of the palette in the pointed
cut category is the reading in the palette with the extras followed by the opening, its completion
and the orbit quotient. Each of these is a monoidal, additive, linear functor commuting with the
daggers, with unitary comparison maps. A reading of generated maps (`GeneratedReading`) followed by
such a functor is again a reading (`GeneratedReading.comp`), provided the functor does not kill the
read maps (the faithfulness of the reading is the only field that does not pass by functoriality).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces OrderedCoordinateMatrix SymPlGH.CompactOpening

universe u v u' v'

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q]
variable {Q' : Type u'} [Category.{v'} Q'] [Preadditive Q'] [Linear ℂ Q'] [MonoidalCategory Q']
  [MonoidalPreadditive Q'] [MonoidalLinear ℂ Q']

namespace GeneratedReading

variable {d : MonoidalDagger Q} {d' : MonoidalDagger Q'} {L : Type} {F : Alphabet L}
  (R : GeneratedReading d F) (Φ : Q ⥤ Q') [Φ.Monoidal] [Φ.Additive] [Φ.Linear ℂ]

open Functor.Monoidal Functor.LaxMonoidal Functor.OplaxMonoidal

/-- The tensor comparison of the composite reading. -/
abbrev compE (X Y : Word L) : Φ.obj (R.w (.tensor X Y)) ≅ Φ.obj (R.w X) ⊗ Φ.obj (R.w Y) :=
  Φ.mapIso (R.e X Y) ≪≫ (μIso Φ (R.w X) (R.w Y)).symm

/-- The unit comparison of the composite reading. -/
abbrev compE₀ : Φ.obj (R.w .empty) ≅ 𝟙_ Q' := Φ.mapIso R.e₀ ≪≫ (εIso Φ).symm

omit [MonoidalPreadditive Q'] [MonoidalLinear ℂ Q'] in
/-- The adjoint of the inverse of a unitary isomorphism is the isomorphism. -/
theorem adjoint_inv_of_hom {X Y : Q'} (i : X ≅ Y) (h : d'.adjoint i.hom = i.inv) :
    d'.adjoint i.inv = i.hom := by
  rw [← h, d'.adjoint_adjoint]

/-- **A reading followed by a dagger tensor functor is a reading** (Lemma 17.16), when the
functor kills no read map. -/
def comp
    (map_adjoint : ∀ {X Y : Q} (f : X ⟶ Y), Φ.map (d.adjoint f) = d'.adjoint (Φ.map f))
    (μ_unitary : ∀ X Y : Q, d'.adjoint (μIso Φ X Y).hom = (μIso Φ X Y).inv)
    (ε_unitary : d'.adjoint (εIso Φ).hom = (εIso Φ).inv)
    (faithful : ∀ {X Y : Word L} (f : F.homSpan X Y), Φ.map (R.G f) = 0 → R.G f = 0) :
    GeneratedReading d' F where
  w X := Φ.obj (R.w X)
  e := compE R Φ
  e₀ := compE₀ R Φ
  e_unitary X Y := by
    change d'.adjoint (Φ.map (R.e X Y).hom ≫ (μIso Φ (R.w X) (R.w Y)).inv) =
      (μIso Φ (R.w X) (R.w Y)).hom ≫ Φ.map (R.e X Y).inv
    rw [d'.adjoint_comp, adjoint_inv_of_hom _ (μ_unitary _ _), ← map_adjoint, R.e_unitary]
  e₀_unitary := by
    change d'.adjoint (Φ.map R.e₀.hom ≫ (εIso Φ).inv) = (εIso Φ).hom ≫ Φ.map R.e₀.inv
    rw [d'.adjoint_comp, adjoint_inv_of_hom _ ε_unitary, ← map_adjoint, R.e₀_unitary]
  G f := Φ.map (R.G f)
  G_add f g := by rw [R.G_add, Φ.map_add]
  G_smul r f := by rw [R.G_smul, Functor.map_smul]
  G_one X := by rw [R.G_one, CategoryTheory.Functor.map_id]
  G_comp f g := by rw [R.G_comp, Φ.map_comp]
  G_adjoint f := by rw [R.G_adjoint, map_adjoint]
  G_tensor f g := by
    rw [R.G_tensor, Φ.map_comp, Φ.map_comp, Functor.Monoidal.map_tensor]
    simp
  G_assoc X Y Z := by
    rw [R.G_assoc]
    simp only [Functor.map_comp, map_whiskerRight, map_whiskerLeft, map_associator, map_leftUnitor,
      map_rightUnitor, Iso.trans_hom, Iso.trans_inv, Functor.mapIso_hom, Functor.mapIso_inv, Iso.symm_hom,
      Iso.symm_inv, μIso_hom, μIso_inv, εIso_hom, εIso_inv, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
      Category.assoc, δ_μ_assoc, μ_δ_assoc, whiskerRight_δ_μ_assoc, whiskerLeft_δ_μ_assoc, δ_μ, μ_δ,
      Category.comp_id, Category.id_comp]
  G_unitL X := by
    rw [R.G_unitL]
    simp only [Functor.map_comp, map_whiskerRight, map_whiskerLeft, map_associator, map_leftUnitor,
      map_rightUnitor, Iso.trans_hom, Iso.trans_inv, Functor.mapIso_hom, Functor.mapIso_inv, Iso.symm_hom,
      Iso.symm_inv, μIso_hom, μIso_inv, εIso_hom, εIso_inv, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
      Category.assoc, δ_μ_assoc, μ_δ_assoc, whiskerRight_δ_μ_assoc, whiskerLeft_δ_μ_assoc, δ_μ, μ_δ,
      Category.comp_id, Category.id_comp]
  G_unitR X := by
    rw [R.G_unitR]
    simp only [Functor.map_comp, map_whiskerRight, map_whiskerLeft, map_associator, map_leftUnitor,
      map_rightUnitor, Iso.trans_hom, Iso.trans_inv, Functor.mapIso_hom, Functor.mapIso_inv, Iso.symm_hom,
      Iso.symm_inv, μIso_hom, μIso_inv, εIso_hom, εIso_inv, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
      Category.assoc, δ_μ_assoc, μ_δ_assoc, whiskerRight_δ_μ_assoc, whiskerLeft_δ_μ_assoc, δ_μ, μ_δ,
      Category.comp_id, Category.id_comp]
  G_closed z := by
    rw [R.G_closed]
    simp
  G_faithful f h := R.G_faithful f (faithful f h)

end GeneratedReading

end SymPlGH.Evaluation.Symmetric
