module

public import SymPlGH.Evaluation.Odd.Detectors.Alpha.AmbientDuals

/-!
# Passages through the ambient given summand by summand (Section 44)

Section 44 (the passages of the detectors through every object of the ambient, cabled from
their passages through the words), Lemma 15.16.

A passage of an object `A` of the ambient through every object `T` is **given summandwise** (`RoutePass`) when it
sends the summand `(j, k)` of `A ⊗ T` to the summand `(k, j)` of `T ⊗ A` by a passage `a j (T.X k)` of the summand
`A.X j` through the word `T.X k`. Then:

* `routePass_aDetector`, `routePass_unit`: the passage of a one-word detector, and the unitors of the unit, are given
  summandwise;
* `routePass_cable`: **the cable of two passages given summandwise is given summandwise**, by the cables of the
  summand passages;
* `routePass_comm`: **a map given summandwise commutes with two passages given summandwise** when its summands
  commute with the summand passages through every word.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.MatrixEnvelope
open scoped Classical

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {L : Type} {f : L → C}

/-- **A passage through every object of the ambient given summandwise**: the summand `(j, k)` of `A ⊗ T` goes to the
summand `(k, j)` of `T ⊗ A` by the passage `a j (T.X k)`. -/
def RoutePass {A : AAmbient f} (P : ∀ T : AAmbient f, A ⊗ T ⟶ T ⊗ A)
    (a : ∀ (j : A.ι) (v : AWords f), A.X j ⊗ v ⟶ v ⊗ A.X j) : Prop :=
  ∀ T, P T = route (X := A ⊗ T) (Y := T ⊗ A) (Equiv.prodComm A.ι T.ι) (fun i => a i.1 (T.X i.2))

/-- The passage of a one-word detector is given summandwise. -/
theorem routePass_aDetector {w : AWords f} (p : ALetters d f (aread f w)) :
    RoutePass (aDetector p).pass (fun _ v => (aWordPassIso p v).hom) := fun _ => rfl

/-- The unitors of the unit are given summandwise. -/
theorem routePass_unit :
    RoutePass (A := 𝟙_ (AAmbient f)) (fun T => (λ_ T).hom ≫ (ρ_ T).inv) (fun _ v => (λ_ v).hom ≫ (ρ_ v).inv) := by
  intro T
  have hl : (λ_ T).hom = route (X := 𝟙_ (AAmbient f) ⊗ T) (Y := T) (Equiv.uniqueProd T.ι Unit)
      (fun i => (λ_ (T.X i.2)).hom) := rfl
  have hr : (ρ_ T).inv = route (X := T) (Y := T ⊗ 𝟙_ (AAmbient f)) (Equiv.prodUnique T.ι Unit).symm
      (fun j => eqToHom (congrArg T.X ((Equiv.prodUnique T.ι Unit).apply_symm_apply j).symm) ≫
        (ρ_ (T.X ((Equiv.prodUnique T.ι Unit).symm j).1)).inv) := rfl
  show (λ_ T).hom ≫ (ρ_ T).inv = _
  refine (congrArg₂ (· ≫ ·) hl hr).trans ?_
  rw [route_trans]
  refine aRoute_congr _ _ _ _ ?_ ?_
  · apply Equiv.ext
    rintro ⟨⟨⟩, k⟩
    rfl
  · rintro ⟨⟨⟩, k⟩
    apply heq_of_eq
    change (λ_ (T.X k)).hom ≫ eqToHom rfl ≫ (ρ_ (T.X k)).inv = _
    rw [eqToHom_refl, Category.id_comp]

/-- **The cable of two passages given summandwise is given summandwise.** -/
theorem routePass_cable {A B : AAmbient f} {PA : ∀ T : AAmbient f, A ⊗ T ⟶ T ⊗ A}
    {PB : ∀ T : AAmbient f, B ⊗ T ⟶ T ⊗ B} {a : ∀ (j : A.ι) (v : AWords f), A.X j ⊗ v ⟶ v ⊗ A.X j}
    {b : ∀ (j : B.ι) (v : AWords f), B.X j ⊗ v ⟶ v ⊗ B.X j} (hA : RoutePass PA a) (hB : RoutePass PB b) :
    RoutePass (A := A ⊗ B) (fun T => (α_ A B T).hom ≫ A ◁ PB T ≫ (α_ A T B).inv ≫ PA T ▷ B ≫ (α_ T A B).hom)
      (fun j v => (α_ _ _ _).hom ≫ A.X j.1 ◁ b j.2 v ≫ (α_ _ _ _).inv ≫ a j.1 v ▷ B.X j.2 ≫ (α_ _ _ _).hom) := by
  intro T
  dsimp only
  rw [hA T, hB T, aWhiskerLeft_route, aWhiskerRight_route, aAssoc_hom_route, aAssoc_inv_route, aAssoc_hom_route]
  simp only [route_trans]
  refine aRoute_congr _ _ _ _ ?_ ?_
  · apply Equiv.ext
    rintro ⟨⟨i, j⟩, k⟩
    rfl
  · rintro ⟨⟨i, j⟩, k⟩
    apply heq_of_eq
    change (α_ (A.X i) (B.X j) (T.X k)).hom ≫ (𝟙 (A.X i) ⊗ₘ b j (T.X k)) ≫ (α_ (A.X i) (T.X k) (B.X j)).inv ≫
        (a i (T.X k) ⊗ₘ 𝟙 (B.X j)) ≫ (α_ (T.X k) (A.X i) (B.X j)).hom = _
    rw [MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id]

/-- **A map given summandwise commutes with two passages given summandwise** when its summands commute with the
summand passages through every word. -/
theorem routePass_comm {A B : AAmbient f} {PA : ∀ T : AAmbient f, A ⊗ T ⟶ T ⊗ A}
    {PB : ∀ T : AAmbient f, B ⊗ T ⟶ T ⊗ B} {a : ∀ (j : A.ι) (v : AWords f), A.X j ⊗ v ⟶ v ⊗ A.X j}
    {b : ∀ (j : B.ι) (v : AWords f), B.X j ⊗ v ⟶ v ⊗ B.X j} (hA : RoutePass PA a) (hB : RoutePass PB b)
    (e : A.ι ≃ B.ι) (g : ∀ j, A.X j ⟶ B.X (e j)) (h : ∀ j v, (g j ▷ v) ≫ b (e j) v = a j v ≫ (v ◁ g j))
    (T : AAmbient f) : route e g ▷ T ≫ PB T = PA T ≫ T ◁ route e g := by
  rw [hA T, hB T, aWhiskerRight_route, aWhiskerLeft_route, route_trans, route_trans]
  refine aRoute_congr _ _ _ _ ?_ ?_
  · apply Equiv.ext
    rintro ⟨j, k⟩
    rfl
  · rintro ⟨j, k⟩
    apply heq_of_eq
    change (g j ⊗ₘ 𝟙 (T.X k)) ≫ b (e j) (T.X k) = a j (T.X k) ≫ (𝟙 (T.X k) ⊗ₘ g j)
    rw [MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom]
    exact h j (T.X k)

end SymPlGH.Evaluation.Odd.Detectors.Alpha
