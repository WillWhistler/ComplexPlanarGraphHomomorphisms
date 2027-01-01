module

public import SymPlGH.Evaluation.Odd.Detectors.Alpha.RealizedWireRangeAdj
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.RealizedCoherence

/-!
# The range projection of a word as the product of the range projections of two coarser words (Section 15)

See Section 15.

For a realized alphabet and three words `w`, `w'`, `u` with the same realization word:

* `ProjMeet w w' u`: the range projection `P_w = ι_wᴴ ι_w` of `w` is the product of those of `w'` and `u`, through the
  identifications of the realization words;
* `projMeet_left`, `projMeet_right`: a word is the meet of itself and a word with a unitary realization, either way;
* `projMeet_tensor`: **the meets are kept by tensor products**;
* `projMeet_swap`: the two range projections commute in a meet.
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

namespace Realized

variable {act : ActualClass d} {D : ChainData d act} {L : Type} (A : Realized D L)

/-- The range projection of the realization of `w'`, read on the realization word of `w` through `h`. -/
abbrev projAt (w w' : FreeMonoidalCategory L) (h : A.rword w = A.rword w') :
    D.wordObj (A.rword w) ⟶ D.wordObj (A.rword w) :=
  eqToHom (congrArg D.wordObj h) ≫ (d.adjoint (A.rincl w') ≫ A.rincl w') ≫ eqToHom (congrArg D.wordObj h).symm

/-- The range projection of a word is idempotent. -/
theorem rproj_idem (w : FreeMonoidalCategory L) : A.rproj w ≫ A.rproj w = A.rproj w := by
  simp only [rproj, Category.assoc]
  rw [reassoc_of% (A.rincl_iso w)]

/-- **The range projection of `w` is the product of those of `w'` and `u`.** -/
def ProjMeet (w w' u : FreeMonoidalCategory L) (h : A.rword w = A.rword w') (h' : A.rword w = A.rword u) : Prop :=
  d.adjoint (A.rincl w) ≫ A.rincl w = A.projAt w w' h ≫ A.projAt w u h'

/-- The range projection of a word, read on its own realization word, is its range projection. -/
theorem projAt_refl (w : FreeMonoidalCategory L) : A.projAt w w rfl = d.adjoint (A.rincl w) ≫ A.rincl w := by
  simp [projAt]

/-- The range projection of a word with a unitary realization is the identity. -/
theorem projAt_unitary (w w' : FreeMonoidalCategory L) (h : A.rword w = A.rword w')
    (hw' : d.adjoint (A.rincl w') ≫ A.rincl w' = 𝟙 _) : A.projAt w w' h = 𝟙 _ := by
  simp [projAt, reassoc_of% hw']

/-- A word is the meet of itself and a word with a unitary realization. -/
theorem projMeet_left (w u : FreeMonoidalCategory L) (h' : A.rword w = A.rword u)
    (hu : d.adjoint (A.rincl u) ≫ A.rincl u = 𝟙 _) : A.ProjMeet w w u rfl h' := by
  unfold ProjMeet
  rw [projAt_refl, projAt_unitary A w u h' hu, Category.comp_id]

/-- A word is the meet of a word with a unitary realization and itself. -/
theorem projMeet_right (w w' : FreeMonoidalCategory L) (h : A.rword w = A.rword w')
    (hw' : d.adjoint (A.rincl w') ≫ A.rincl w' = 𝟙 _) : A.ProjMeet w w' w h rfl := by
  unfold ProjMeet
  rw [projAt_refl, projAt_unitary A w w' h hw', Category.id_comp]

/-- The comparison of a tensor product with the concatenation, through equalities of the words. -/
@[reassoc]
theorem appendHom_eqToHom {T₁ T₂ T₁' T₂' : List Bool} (e₁ : T₁ = T₁') (e₂ : T₂ = T₂') :
    (D.appendIso T₁ T₂).hom ≫ (eqToHom (congrArg D.wordObj e₁) ⊗ₘ eqToHom (congrArg D.wordObj e₂)) =
      eqToHom (congrArg D.wordObj (congrArg₂ (· ++ ·) e₁ e₂)) ≫ (D.appendIso T₁' T₂').hom := by
  subst e₁ e₂
  simp

/-- The inverse comparison, through equalities of the words. -/
theorem eqToHom_appendInv {T₁ T₂ T₁' T₂' : List Bool} (e₁ : T₁ = T₁') (e₂ : T₂ = T₂') :
    (eqToHom (congrArg D.wordObj e₁).symm ⊗ₘ eqToHom (congrArg D.wordObj e₂).symm) ≫ (D.appendIso T₁ T₂).inv =
      (D.appendIso T₁' T₂').inv ≫ eqToHom (congrArg D.wordObj (congrArg₂ (· ++ ·) e₁ e₂)).symm := by
  subst e₁ e₂
  simp

/-- The range projection of a tensor product of words is the conjugate of the tensor product of the projections. -/
@[reassoc]
theorem proj_tensor (w₁ w₂ : FreeMonoidalCategory L) :
    d.adjoint (A.rincl (w₁ ⊗ w₂)) ≫ A.rincl (w₁ ⊗ w₂) =
      (D.appendIso _ _).hom ≫ ((d.adjoint (A.rincl w₁) ≫ A.rincl w₁) ⊗ₘ (d.adjoint (A.rincl w₂) ≫ A.rincl w₂)) ≫
        (D.appendIso _ _).inv := by
  change d.adjoint ((A.rincl w₁ ⊗ₘ A.rincl w₂) ≫ (D.appendIso _ _).inv) ≫
    ((A.rincl w₁ ⊗ₘ A.rincl w₂) ≫ (D.appendIso _ _).inv) = _
  rw [d.adjoint_comp, D.appendIso_adjoint_inv, dagger_tensorHom, Category.assoc,
    MonoidalCategory.tensorHom_comp_tensorHom_assoc]

/-- The projection at a tensor product of words is the conjugate of the tensor product of the projections. -/
theorem projAt_tensor (w₁ w₂ w₁' w₂' : FreeMonoidalCategory L) (h₁ : A.rword w₁ = A.rword w₁')
    (h₂ : A.rword w₂ = A.rword w₂') :
    A.projAt (w₁ ⊗ w₂) (w₁' ⊗ w₂') (congrArg₂ (· ++ ·) h₁ h₂) =
      (D.appendIso _ _).hom ≫ (A.projAt w₁ w₁' h₁ ⊗ₘ A.projAt w₂ w₂' h₂) ≫ (D.appendIso _ _).inv := by
  change eqToHom (congrArg D.wordObj (congrArg₂ (· ++ ·) h₁ h₂)) ≫
      (d.adjoint ((A.rincl w₁' ⊗ₘ A.rincl w₂') ≫ (D.appendIso _ _).inv) ≫
        ((A.rincl w₁' ⊗ₘ A.rincl w₂') ≫ (D.appendIso _ _).inv)) ≫
          eqToHom (congrArg D.wordObj (congrArg₂ (· ++ ·) h₁ h₂)).symm =
    (D.appendIso _ _).hom ≫
      ((eqToHom (congrArg D.wordObj h₁) ≫ (d.adjoint (A.rincl w₁') ≫ A.rincl w₁') ≫
          eqToHom (congrArg D.wordObj h₁).symm) ⊗ₘ
        (eqToHom (congrArg D.wordObj h₂) ≫ (d.adjoint (A.rincl w₂') ≫ A.rincl w₂') ≫
          eqToHom (congrArg D.wordObj h₂).symm)) ≫ (D.appendIso _ _).inv
  rw [d.adjoint_comp, D.appendIso_adjoint_inv, dagger_tensorHom]
  simp only [← MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc]
  rw [appendHom_eqToHom_assoc h₁ h₂, eqToHom_appendInv h₁ h₂]

/-- **The meets are kept by tensor products.** -/
theorem projMeet_tensor {w₁ w₂ w₁' w₂' u₁ u₂ : FreeMonoidalCategory L} {h₁ : A.rword w₁ = A.rword w₁'}
    {h₂ : A.rword w₂ = A.rword w₂'} {h₁' : A.rword w₁ = A.rword u₁} {h₂' : A.rword w₂ = A.rword u₂}
    (m₁ : A.ProjMeet w₁ w₁' u₁ h₁ h₁') (m₂ : A.ProjMeet w₂ w₂' u₂ h₂ h₂') :
    A.ProjMeet (w₁ ⊗ w₂) (w₁' ⊗ w₂') (u₁ ⊗ u₂) (congrArg₂ (· ++ ·) h₁ h₂) (congrArg₂ (· ++ ·) h₁' h₂') := by
  unfold ProjMeet at *
  refine (proj_tensor A w₁ w₂).trans ?_
  refine Eq.trans ?_ (congrArg₂ (fun f g : D.wordObj (A.rword w₁ ++ A.rword w₂) ⟶
      D.wordObj (A.rword w₁ ++ A.rword w₂) => f ≫ g) (projAt_tensor A w₁ w₂ w₁' w₂' h₁ h₂).symm
    (projAt_tensor A w₁ w₂ u₁ u₂ h₁' h₂').symm)
  rw [m₁, m₂, ← MonoidalCategory.tensorHom_comp_tensorHom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rfl

/-- **The two range projections of a meet commute.** -/
theorem projMeet_swap {w w' u : FreeMonoidalCategory L} {h : A.rword w = A.rword w'} {h' : A.rword w = A.rword u}
    (m : A.ProjMeet w w' u h h') :
    d.adjoint (A.rincl w) ≫ A.rincl w = A.projAt w u h' ≫ A.projAt w w' h := by
  have k := congrArg d.adjoint m
  simp only [projAt, d.adjoint_comp, d.adjoint_adjoint, dagger_eqToHom, Category.assoc] at k
  simpa only [projAt, Category.assoc] using k

end Realized

end SymPlGH.Evaluation.Odd.Detectors.Alpha
