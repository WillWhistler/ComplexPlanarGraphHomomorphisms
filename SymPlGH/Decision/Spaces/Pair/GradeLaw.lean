module

public import SymPlGH.Decision.Spaces.Pair.StrandDetectors

/-!
# The aggregate projection commutes with the cabled passage

See Sections 43 and 17.

A grade law of a passage `P` of a graded object (`GradeLaw`): after passing an object `T`, the grade-`b`
part of the object comes from the grade-`a` parts with a twist `β_T(a, b)` on `T`, the twists are natural
for `P`, and opposite grades stay opposite (`Σ_b β_T(a₁, b) β_T(a₂, -b) = δ_(a₁ + a₂ = 0)`). Then the
grade-zero pairs `Σ_a Π_a ⊗ Π_(-a)` commute with the cabled passage of `P P` (`gradeZero_cable_comm`):
the identity `hpass` of `StrandDetectorData`. Neutral passages are the case `β_T(a, b) = δ_(a = b)`.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory
open SymPlGH.CompactOpening SymPlGH.Decision.Spaces.Words

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
variable (P : DetectorPassage d) {Γ : Type} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ] (proj : Γ → (P.obj ⟶ P.obj))

/-- **The grade law of a passage at an object** (Sections 43 and 17): twists `β a b : T ⟶ T`, natural
for the passage, pulling the grade-`b` part after the passage back to the grade-`a` parts, with opposite
grades kept opposite. -/
structure GradeLawAt (T : C) where
  β : Γ → Γ → (T ⟶ T)
  natural : ∀ a b, P.Natural (β a b)
  pull : ∀ b, P.pass T ≫ T ◁ proj b = (∑ a, proj a ⊗ₘ β a b) ≫ P.pass T
  opp : ∀ a₁ a₂, ∑ b, β a₁ b ≫ β a₂ (-b) = if a₁ + a₂ = 0 then 𝟙 T else 0

variable {P proj}

/-- **The grade law of a neutral passage**: if the passage commutes with every grade projection, the twists
are `δ_(a = b)` (Section 17). -/
def GradeLawAt.ofNeutral (T : C) (h : ∀ a, proj a ▷ T ≫ P.pass T = P.pass T ≫ T ◁ proj a) :
    GradeLawAt P proj T where
  β a b := if a = b then 𝟙 T else 0
  natural a b := by
    split_ifs
    · exact DetectorPassage.natural_id T
    · exact DetectorPassage.natural_zero
  pull b := by
    rw [Finset.sum_eq_single b (fun a _ hab => by simp [hab]) (by simp)]
    simp only [ite_true, tensorHom_id]
    exact (h b).symm
  opp a₁ a₂ := by
    rw [Finset.sum_eq_single a₁ (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    by_cases h' : a₁ + a₂ = 0
    · have : a₂ = -a₁ := eq_neg_of_add_eq_zero_right h'
      subst this
      simp
    · have : a₂ ≠ -a₁ := fun e => h' (by rw [e]; abel)
      simp [h', this]

/-- One term of the cabled pull-back. -/
theorem cable_pull_term {T : C} (L : GradeLawAt P proj T) (a a' b c : Γ) :
    (α_ _ _ _).hom ≫ P.obj ◁ ((proj a' ⊗ₘ L.β a' c) ≫ P.pass T) ≫ (α_ _ _ _).inv ≫
        ((proj a ⊗ₘ L.β a b) ≫ P.pass T) ▷ P.obj ≫ (α_ _ _ _).hom =
      ((proj a ⊗ₘ proj a') ▷ T ≫ (P.obj ⊗ P.obj) ◁ (L.β a' c ≫ L.β a b)) ≫
        DetectorPassage.cablePass P P T := by
  unfold DetectorPassage.cablePass
  have hβ := L.natural a b
  unfold DetectorPassage.Natural at hβ
  calc (α_ _ _ _).hom ≫ P.obj ◁ ((proj a' ⊗ₘ L.β a' c) ≫ P.pass T) ≫ (α_ _ _ _).inv ≫
        ((proj a ⊗ₘ L.β a b) ≫ P.pass T) ▷ P.obj ≫ (α_ _ _ _).hom
      = (α_ _ _ _).hom ≫ (P.obj ◁ ((proj a' ⊗ₘ L.β a' c) ≫ P.pass T) ≫ proj a ▷ (T ⊗ P.obj)) ≫
          (α_ _ _ _).inv ≫ (P.obj ◁ L.β a b) ▷ P.obj ≫ P.pass T ▷ P.obj ≫ (α_ _ _ _).hom := by
        rw [MonoidalCategory.tensorHom_def (proj a)]; monoidal
    _ = (α_ _ _ _).hom ≫ (proj a ▷ (P.obj ⊗ T) ≫ P.obj ◁ ((proj a' ⊗ₘ L.β a' c) ≫ P.pass T)) ≫
          (α_ _ _ _).inv ≫ (P.obj ◁ L.β a b) ▷ P.obj ≫ P.pass T ▷ P.obj ≫ (α_ _ _ _).hom := by
        rw [whisker_exchange]
    _ = (proj a ▷ P.obj) ▷ T ≫ (α_ _ _ _).hom ≫
          P.obj ◁ ((proj a' ⊗ₘ L.β a' c) ≫ P.pass T ≫ L.β a b ▷ P.obj) ≫
          (α_ _ _ _).inv ≫ P.pass T ▷ P.obj ≫ (α_ _ _ _).hom := by monoidal
    _ = (proj a ▷ P.obj) ▷ T ≫ (α_ _ _ _).hom ≫
          P.obj ◁ ((proj a' ⊗ₘ L.β a' c) ≫ P.obj ◁ L.β a b ≫ P.pass T) ≫
          (α_ _ _ _).inv ≫ P.pass T ▷ P.obj ≫ (α_ _ _ _).hom := by rw [hβ]
    _ = _ := by
        rw [MonoidalCategory.tensorHom_def (proj a'), MonoidalCategory.tensorHom_def (proj a)]
        monoidal

/-- The cabled passage pulls the product of two grades back through the twists. -/
theorem cable_pull {T : C} (L : GradeLawAt P proj T) (b c : Γ) :
    DetectorPassage.cablePass P P T ≫ T ◁ (proj b ⊗ₘ proj c) =
      ∑ a, ∑ a', ((proj a ⊗ₘ proj a') ▷ T ≫ (P.obj ⊗ P.obj) ◁ (L.β a' c ≫ L.β a b)) ≫
        DetectorPassage.cablePass P P T := by
  unfold DetectorPassage.cablePass
  calc ((α_ _ _ _).hom ≫ P.obj ◁ P.pass T ≫ (α_ _ _ _).inv ≫ P.pass T ▷ P.obj ≫ (α_ _ _ _).hom) ≫
        T ◁ (proj b ⊗ₘ proj c)
      = (α_ _ _ _).hom ≫ P.obj ◁ P.pass T ≫ (α_ _ _ _).inv ≫
          (P.pass T ▷ P.obj ≫ (T ⊗ P.obj) ◁ proj c) ≫ (T ◁ proj b) ▷ P.obj ≫ (α_ _ _ _).hom := by
        rw [MonoidalCategory.tensorHom_def']; monoidal
    _ = (α_ _ _ _).hom ≫ P.obj ◁ P.pass T ≫ (α_ _ _ _).inv ≫
          ((P.obj ⊗ T) ◁ proj c ≫ P.pass T ▷ P.obj) ≫ (T ◁ proj b) ▷ P.obj ≫ (α_ _ _ _).hom := by
        rw [whisker_exchange]
    _ = (α_ _ _ _).hom ≫ P.obj ◁ (P.pass T ≫ T ◁ proj c) ≫ (α_ _ _ _).inv ≫
          (P.pass T ≫ T ◁ proj b) ▷ P.obj ≫ (α_ _ _ _).hom := by monoidal
    _ = ∑ a', ∑ a, (α_ _ _ _).hom ≫ P.obj ◁ ((proj a' ⊗ₘ L.β a' c) ≫ P.pass T) ≫ (α_ _ _ _).inv ≫
          ((proj a ⊗ₘ L.β a b) ≫ P.pass T) ▷ P.obj ≫ (α_ _ _ _).hom := by
        rw [L.pull c, L.pull b, Preadditive.sum_comp, Preadditive.sum_comp, whiskerLeft_sum,
          sum_whiskerRight]
        simp only [Preadditive.comp_sum, Preadditive.sum_comp]
        exact Finset.sum_comm
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
        exact cable_pull_term L a a' b c

/-- **The grade-zero pairs commute with the cabled passage** (Section 43), under the grade law. -/
theorem gradeZero_cable_comm {T : C} (L : GradeLawAt P proj T) :
    gradeZeroPairs proj ▷ T ≫ DetectorPassage.cablePass P P T =
      DetectorPassage.cablePass P P T ≫ T ◁ gradeZeroPairs proj := by
  classical
  have key : ∀ a a', ∑ b, ((proj a ⊗ₘ proj a') ▷ T ≫ (P.obj ⊗ P.obj) ◁ (L.β a' (-b) ≫ L.β a b)) ≫
      DetectorPassage.cablePass P P T =
      if a' = -a then (proj a ⊗ₘ proj a') ▷ T ≫ DetectorPassage.cablePass P P T else 0 := by
    intro a a'
    rw [← Preadditive.sum_comp, ← Preadditive.comp_sum, ← whiskerLeft_sum]
    have hs : ∑ b, L.β a' (-b) ≫ L.β a b = if a' + a = 0 then 𝟙 T else 0 := by
      rw [← L.opp a' a]
      exact Fintype.sum_equiv (Equiv.neg Γ) _ _ (fun b => by simp)
    rw [hs]
    by_cases h : a' = -a
    · subst h
      simp
    · have h' : ¬ (a' + a = 0) := fun h' => h (eq_neg_of_add_eq_zero_left h')
      simp [h, h']
  unfold gradeZeroPairs
  rw [whiskerLeft_sum, Preadditive.comp_sum, sum_whiskerRight, Preadditive.sum_comp]
  simp only [cable_pull L]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  simp only [key, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end SymPlGH.Decision.Spaces.Pair
