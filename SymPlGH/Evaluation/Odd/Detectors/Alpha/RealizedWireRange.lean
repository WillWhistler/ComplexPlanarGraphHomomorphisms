module

public import SymPlGH.Evaluation.Odd.Detectors.Alpha.Realized
/-!
# A word passed as a word with the same realization word and a larger range (Section 15)

See Section 15.

For a realized alphabet and two words `w`, `w'` with the same realization word:

* `RangeIn w w' h`: the range of the realization of `w` lies in that of `w'` (`ι_w e ι_w′ᴴ ι_w′ = ι_w e`);
* `rangeIn_refl`, `rangeIn_of_unitary`, `rangeIn_tensor`: a word is in its own range, every word is in the range of a
  word with a unitary realization, and the relation is kept by tensor products;
* `word_map_of_rangeIn`: **the passage through `w` is the passage through `w'` compressed by the comparison of the
  realizations** (`word_map_of_rword` with the unitarity of `ι_w′` replaced by the inclusion of the ranges).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.LiftDagger

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- The adjoint of an identification of objects is the inverse identification. -/
theorem dagger_eqToHom {X Y : C} (p : X = Y) : d.adjoint (eqToHom p) = eqToHom p.symm := by
  subst p
  exact d.adjoint_id _

namespace Realized

variable {act : ActualClass d} {D : ChainData d act} {L : Type} (A : Realized D L)
  {X : C} {q : ∀ b, Passage d X (D.letter b)}

/-- **The range of the realization of `w` lies in that of `w'`**, through the equality of the realization words. -/
def RangeIn (w w' : FreeMonoidalCategory L) (h : A.rword w = A.rword w') : Prop :=
  A.rincl w ≫ eqToHom (congrArg D.wordObj h) ≫ d.adjoint (A.rincl w') ≫ A.rincl w' =
    A.rincl w ≫ eqToHom (congrArg D.wordObj h)

/-- A word lies in its own range. -/
theorem rangeIn_refl (w : FreeMonoidalCategory L) : A.RangeIn w w rfl := by
  unfold RangeIn
  rw [eqToHom_refl, Category.id_comp, Category.comp_id, ← Category.assoc, A.rincl_iso, Category.id_comp]

/-- Every word lies in the range of a word with a unitary realization. -/
theorem rangeIn_of_unitary (w w' : FreeMonoidalCategory L) (h : A.rword w = A.rword w')
    (hw' : d.adjoint (A.rincl w') ≫ A.rincl w' = 𝟙 _) : A.RangeIn w w' h := by
  unfold RangeIn
  rw [hw', Category.comp_id]

/-- The comparison of the words of a tensor product, through the equalities of the realization words. -/
@[reassoc]
theorem appendInv_eqToHom {T₁ T₂ T₁' T₂' : List Bool} (e₁ : T₁ = T₁') (e₂ : T₂ = T₂') :
    (D.appendIso T₁ T₂).inv ≫ eqToHom (congrArg D.wordObj (congrArg₂ (· ++ ·) e₁ e₂)) =
      (eqToHom (congrArg D.wordObj e₁) ⊗ₘ eqToHom (congrArg D.wordObj e₂)) ≫ (D.appendIso T₁' T₂').inv := by
  subst e₁ e₂
  simp

/-- The adjoint of a tensor product of maps is the tensor product of the adjoints. -/
theorem dagger_tensorHom {X₁ Y₁ X₂ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    d.adjoint (f ⊗ₘ g) = d.adjoint f ⊗ₘ d.adjoint g := by
  rw [MonoidalCategory.tensorHom_def, d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight,
    MonoidalCategory.tensorHom_def']

/-- **The inclusion of the ranges is kept by tensor products.** -/
theorem rangeIn_tensor {w₁ w₁' w₂ w₂' : FreeMonoidalCategory L} {h₁ : A.rword w₁ = A.rword w₁'}
    {h₂ : A.rword w₂ = A.rword w₂'} (r₁ : A.RangeIn w₁ w₁' h₁) (r₂ : A.RangeIn w₂ w₂' h₂) :
    A.RangeIn (w₁ ⊗ w₂) (w₁' ⊗ w₂') (congrArg₂ (· ++ ·) h₁ h₂) := by
  unfold RangeIn at *
  change ((A.rincl w₁ ⊗ₘ A.rincl w₂) ≫ (D.appendIso _ _).inv) ≫ eqToHom _ ≫
      d.adjoint ((A.rincl w₁' ⊗ₘ A.rincl w₂') ≫ (D.appendIso _ _).inv) ≫
        ((A.rincl w₁' ⊗ₘ A.rincl w₂') ≫ (D.appendIso _ _).inv) =
    ((A.rincl w₁ ⊗ₘ A.rincl w₂) ≫ (D.appendIso _ _).inv) ≫ eqToHom _
  rw [d.adjoint_comp, D.appendIso_adjoint_inv, dagger_tensorHom]
  simp only [Category.assoc]
  rw [appendInv_eqToHom_assoc h₁ h₂, Iso.inv_hom_id_assoc, MonoidalCategory.tensorHom_comp_tensorHom_assoc,
    MonoidalCategory.tensorHom_comp_tensorHom_assoc, MonoidalCategory.tensorHom_comp_tensorHom_assoc]
  simp only [Category.assoc]
  rw [r₁, r₂, ← MonoidalCategory.tensorHom_comp_tensorHom_assoc, ← appendInv_eqToHom h₁ h₂]

/-- **A word passed as a word with the same realization word and a larger range**: the passage through `w` is the
passage through `w'` compressed by the comparison of the realizations. -/
theorem word_map_of_rangeIn (rule : A.Rule q) (w w' : FreeMonoidalCategory L) (h : A.rword w = A.rword w')
    (hl : A.RangeIn w w' h) :
    ((A.rLetters rule).word w).map =
      (X ◁ (A.rincl w ≫ eqToHom (congrArg D.wordObj h) ≫ d.adjoint (A.rincl w'))) ≫
        ((A.rLetters rule).word w').map ≫
        ((A.rincl w' ≫ eqToHom (congrArg D.wordObj h).symm ≫ d.adjoint (A.rincl w)) ▷ X) := by
  rw [A.word_map rule w, A.word_map rule w']
  have hc : (D.cablePassage q (A.rword w)).map =
      (X ◁ eqToHom (congrArg D.wordObj h)) ≫ (D.cablePassage q (A.rword w')).map ≫
        (eqToHom (congrArg D.wordObj h).symm ▷ X) := by
    clear hl
    revert h
    generalize A.rword w = u
    intro h
    subst h
    simp
  have hr : d.adjoint (A.rincl w') ≫ A.rincl w' ≫ eqToHom (congrArg D.wordObj h).symm ≫ d.adjoint (A.rincl w) =
      eqToHom (congrArg D.wordObj h).symm ≫ d.adjoint (A.rincl w) := by
    have k := congrArg d.adjoint hl
    simp only [d.adjoint_comp, d.adjoint_adjoint, dagger_eqToHom, Category.assoc] at k
    exact k
  rw [hc]
  unfold RangeIn at hl
  have e1 := congrArg (X ◁ ·) hl
  simp only [MonoidalCategory.whiskerLeft_comp] at e1
  have e2 := congrArg (· ▷ X) hr
  simp only [MonoidalCategory.comp_whiskerRight] at e2
  simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight, Category.assoc,
    reassoc_of% e1, e2]

end Realized

end SymPlGH.Evaluation.Odd.Detectors.Alpha
