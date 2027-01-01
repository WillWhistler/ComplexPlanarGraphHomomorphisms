module

public import SymPlGH.Evaluation.Odd.Detectors.Rules

/-!
# Passages through supported ranges (Section 15)

Lemma 15.16 and its proof: the projection rule gives `r_T(1_X ⊗ J) = (J ⊗ 1_X) r_T`, so
`r_T(1_X ⊗ u) = (J ⊗ 1_X) r_T(1_X ⊗ u) = (u ⊗ 1_X) t_X`, and `t_X` is unitary from `X ⊗ hL_g` onto
`hL_g ⊗ X`; on tensor products the two crossings are expanded and `u u^*` cancels at the intermediate step;
and every chain passes every realized probe, which is realised inside an independent word on `W` and `Wᵛ` by an
actual isometric inclusion.

For a passage `r : X ⊗ T → T ⊗ X` and an isometry `u : L → T` whose range projection
`J = u^* u` (composition order: first `u^*`, then `u`) satisfies the projection rule
`r (1_X ⊗ J) = (J ⊗ 1_X) r`, the compression `t = (1_X ⊗ u) r (u^* ⊗ 1_X)` is a passage of `X`
through `L` (`Passage.restrictCarrier`) with `r (1_X ⊗ u) = (u ⊗ 1_X) t`
(`restrictCarrier_intertwines`); compressions of the passages of two objects give the compression of
the passage of their tensor product (`restrictCarrier_tensorLeft`).

This is the categorical form of the coordinate statements `slotPassage_intertwines`,
`slotPassage_unitary_left`, `slotPassage_unitary_right` (Detectors/SlotPassage.lean).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure.Passage

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Detectors.LiftDagger

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C}

/-- **The passage through a supported range** (Lemma 15.16, `t_X := (u^* ⊗ 1_X) r_T (1_X ⊗ u)`). -/
def restrictCarrier {X T L : C} (r : Passage d X T) (u : L ⟶ T) (iso : u ≫ d.adjoint u = 𝟙 L)
    (rule : (X ◁ (d.adjoint u ≫ u)) ≫ r.map = r.map ≫ ((d.adjoint u ≫ u) ▷ X)) :
    Passage d X L where
  map := (X ◁ u) ≫ r.map ≫ (d.adjoint u ▷ X)
  unitary_left := by
    have uu : u ≫ d.adjoint u ≫ u = u := by rw [← Category.assoc, iso, Category.id_comp]
    simp only [adjoint_comp', adjoint_whiskerLeft', adjoint_whiskerRight', adjoint_adjoint',
      Category.assoc]
    calc X ◁ u ≫ r.map ≫ d.adjoint u ▷ X ≫ u ▷ X ≫ d.adjoint r.map ≫ X ◁ d.adjoint u
        = X ◁ u ≫ (r.map ≫ (d.adjoint u ≫ u) ▷ X) ≫ d.adjoint r.map ≫ X ◁ d.adjoint u := by
          simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
      _ = X ◁ u ≫ X ◁ (d.adjoint u ≫ u) ≫ (r.map ≫ d.adjoint r.map) ≫ X ◁ d.adjoint u := by
          rw [← rule]; simp only [Category.assoc]
      _ = 𝟙 _ := by
          rw [r.unitary_left, Category.id_comp, ← MonoidalCategory.whiskerLeft_comp_assoc, uu,
            ← MonoidalCategory.whiskerLeft_comp, iso, MonoidalCategory.whiskerLeft_id]
  unitary_right := by
    have uu : u ≫ d.adjoint u ≫ u = u := by rw [← Category.assoc, iso, Category.id_comp]
    have rule' : d.adjoint r.map ≫ (X ◁ (d.adjoint u ≫ u)) ≫ r.map = (d.adjoint u ≫ u) ▷ X := by
      rw [rule, ← Category.assoc, r.unitary_right, Category.id_comp]
    simp only [adjoint_comp', adjoint_whiskerLeft', adjoint_whiskerRight', adjoint_adjoint',
      Category.assoc]
    calc u ▷ X ≫ d.adjoint r.map ≫ X ◁ d.adjoint u ≫ X ◁ u ≫ r.map ≫ d.adjoint u ▷ X
        = u ▷ X ≫ (d.adjoint r.map ≫ X ◁ (d.adjoint u ≫ u) ≫ r.map) ≫ d.adjoint u ▷ X := by
          simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      _ = 𝟙 _ := by
          rw [rule', ← MonoidalCategory.comp_whiskerRight_assoc, uu,
            ← MonoidalCategory.comp_whiskerRight, iso, MonoidalCategory.id_whiskerRight]

/-- **(for Theorem 15.20).** `r_T(1_X ⊗ u) = (u ⊗ 1_X) t_X`. -/
theorem restrictCarrier_intertwines {X T L : C} (r : Passage d X T) (u : L ⟶ T)
    (iso : u ≫ d.adjoint u = 𝟙 L)
    (rule : (X ◁ (d.adjoint u ≫ u)) ≫ r.map = r.map ≫ ((d.adjoint u ≫ u) ▷ X)) :
    (X ◁ u) ≫ r.map = (r.restrictCarrier u iso rule).map ≫ (u ▷ X) := by
  have uu : u ≫ d.adjoint u ≫ u = u := by rw [← Category.assoc, iso, Category.id_comp]
  simp only [restrictCarrier, Category.assoc]
  rw [← MonoidalCategory.comp_whiskerRight, ← rule, ← Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp, uu]

/-- **Lemma 15.16, tensor products.** The compressions of the passages of `X` and `X'` through `T`
give the compression of the passage of `X ⊗ X'` (expand the two crossings and cancel `u u^*` at
the intermediate step). -/
theorem restrictCarrier_tensorLeft {X X' T L : C} (r : Passage d X T) (r' : Passage d X' T)
    (u : L ⟶ T) (iso : u ≫ d.adjoint u = 𝟙 L)
    (rule : (X ◁ (d.adjoint u ≫ u)) ≫ r.map = r.map ≫ ((d.adjoint u ≫ u) ▷ X))
    (rule' : (X' ◁ (d.adjoint u ≫ u)) ≫ r'.map = r'.map ≫ ((d.adjoint u ≫ u) ▷ X'))
    (ruleT : ((X ⊗ X') ◁ (d.adjoint u ≫ u)) ≫ (r.tensorLeft r').map =
      (r.tensorLeft r').map ≫ ((d.adjoint u ≫ u) ▷ (X ⊗ X'))) :
    ((r.tensorLeft r').restrictCarrier u iso ruleT).map =
      ((r.restrictCarrier u iso rule).tensorLeft (r'.restrictCarrier u iso rule')).map := by
  have uu : d.adjoint u ≫ u ≫ d.adjoint u = d.adjoint u := by rw [iso, Category.comp_id]
  have key : X ◁ d.adjoint u ▷ X' ≫ (α_ X L X').inv ≫ (X ◁ u) ▷ X' ≫ r.map ▷ X' ≫
      (d.adjoint u ▷ X) ▷ X' = (α_ X T X').inv ≫ r.map ▷ X' ≫ (d.adjoint u ▷ X) ▷ X' := by
    have step : X ◁ d.adjoint u ▷ X' ≫ (α_ X L X').inv ≫ (X ◁ u) ▷ X' =
        (α_ X T X').inv ≫ (X ◁ (d.adjoint u ≫ u)) ▷ X' := by monoidal
    rw [reassoc_of% step, ← MonoidalCategory.comp_whiskerRight_assoc, rule,
      ← MonoidalCategory.comp_whiskerRight, ← MonoidalCategory.comp_whiskerRight, Category.assoc,
      ← MonoidalCategory.comp_whiskerRight, Category.assoc, uu]
  simp only [restrictCarrier, tensorLeft, MonoidalCategory.whiskerLeft_comp,
    MonoidalCategory.comp_whiskerRight, Category.assoc]
  rw [reassoc_of% key]
  monoidal

end SymPlGH.Evaluation.Odd.Structure.Passage
