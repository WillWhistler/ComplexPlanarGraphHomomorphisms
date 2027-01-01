module

public import SymPlGH.Paper.OddMomentEnvelopeStandard
public import SymPlGH.Decision.Spaces.Pair.CentralRigid
public import SymPlGH.Decision.Spaces.Pair.HalfBraided

/-!
# The duals of central wires

The proof of Lemma 43.6 takes the sum of the wires `Z_P` and their duals. A wire `Z` that every wire passes by
unitary maps `hb_Y : Z Y → Y Z` with which all maps commute (a unitary half-braiding) has, for a conjugate pair
`(Z̄, s, r)`, the passage of its dual obtained by bending the inverse passage (`bend`, `dualHb`):

  `Z̄ Y → Z̄ Y Z Z̄ → Z̄ Z Y Z̄ → Y Z̄`,

by the cup `s` and the cap `r^*`. It is natural, compatible with products and the unit (`dualHalfBraiding`), and the
cup and the cap are central for it (`bend_cap`, `cup_bend`). A wire that passes `Z` has its passage through `Z̄` the
adjoint of the bent passage (`bend_hb`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.OddMoment

open CategoryTheory MonoidalCategory
open SymPlGH.CompactOpening SymPlGH.Decision.Spaces.Pair SymPlGH.Tensor.Symmetry
open SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Sharp

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

section Bend

variable {Z : C} (P : ConjugatePair d Z)

/-- **The bending** of a map `k : Y Z → Z Y'` to `Z̄ Y → Y' Z̄`, by the cup `s` and the cap `r^*`. -/
def bend {Y Y' : C} (k : Y ⊗ Z ⟶ Z ⊗ Y') : P.dual ⊗ Y ⟶ Y' ⊗ P.dual :=
  𝟙 _ ⊗≫ (P.dual ⊗ Y) ◁ P.s ⊗≫ P.dual ◁ (k ▷ P.dual) ⊗≫ d.adjoint P.r ▷ (Y' ⊗ P.dual) ⊗≫ 𝟙 _

theorem bend_whiskerRight_comp {Y₀ Y Y' : C} (f : Y₀ ⟶ Y) (k : Y ⊗ Z ⟶ Z ⊗ Y') :
    bend P (f ▷ Z ≫ k) = P.dual ◁ f ≫ bend P k := by
  calc bend P (f ▷ Z ≫ k)
      = 𝟙 _ ⊗≫ ((P.dual ⊗ Y₀) ◁ P.s ≫ (P.dual ◁ f) ▷ (Z ⊗ P.dual)) ⊗≫ P.dual ◁ (k ▷ P.dual) ⊗≫
          d.adjoint P.r ▷ (Y' ⊗ P.dual) ⊗≫ 𝟙 _ := by unfold bend; monoidal
    _ = 𝟙 _ ⊗≫ ((P.dual ◁ f) ▷ 𝟙_ C ≫ (P.dual ⊗ Y) ◁ P.s) ⊗≫ P.dual ◁ (k ▷ P.dual) ⊗≫
          d.adjoint P.r ▷ (Y' ⊗ P.dual) ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = _ := by unfold bend; monoidal

theorem bend_comp_whiskerLeft {Y Y' Y'' : C} (k : Y ⊗ Z ⟶ Z ⊗ Y') (g : Y' ⟶ Y'') :
    bend P (k ≫ Z ◁ g) = bend P k ≫ g ▷ P.dual := by
  calc bend P (k ≫ Z ◁ g)
      = 𝟙 _ ⊗≫ (P.dual ⊗ Y) ◁ P.s ⊗≫ P.dual ◁ (k ▷ P.dual) ⊗≫
          ((P.dual ⊗ Z) ◁ (g ▷ P.dual) ≫ d.adjoint P.r ▷ (Y'' ⊗ P.dual)) ⊗≫ 𝟙 _ := by unfold bend; monoidal
    _ = 𝟙 _ ⊗≫ (P.dual ⊗ Y) ◁ P.s ⊗≫ P.dual ◁ (k ▷ P.dual) ⊗≫
          (d.adjoint P.r ▷ (Y' ⊗ P.dual) ≫ 𝟙_ C ◁ (g ▷ P.dual)) ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = _ := by unfold bend; monoidal

/-- **The cap is central** for the bending: closing the bent map with the cap is the map closed by the cap. -/
theorem bend_cap {Y Y' : C} (k : Y ⊗ Z ⟶ Z ⊗ Y') :
    bend P k ▷ Z ⊗≫ Y' ◁ d.adjoint P.r ⊗≫ 𝟙 Y' =
      𝟙 ((P.dual ⊗ Y) ⊗ Z) ⊗≫ P.dual ◁ k ⊗≫ d.adjoint P.r ▷ Y' ⊗≫ 𝟙 Y' := by
  calc bend P k ▷ Z ⊗≫ Y' ◁ d.adjoint P.r ⊗≫ 𝟙 Y'
      = 𝟙 _ ⊗≫ (P.dual ⊗ Y) ◁ (P.s ▷ Z) ⊗≫ P.dual ◁ (k ▷ (P.dual ⊗ Z)) ⊗≫
          (d.adjoint P.r ▷ (Y' ⊗ (P.dual ⊗ Z)) ≫ 𝟙_ C ◁ (Y' ◁ d.adjoint P.r)) ⊗≫ 𝟙 Y' := by
        unfold bend; monoidal
    _ = 𝟙 _ ⊗≫ (P.dual ⊗ Y) ◁ (P.s ▷ Z) ⊗≫ P.dual ◁ (k ▷ (P.dual ⊗ Z)) ⊗≫
          ((P.dual ⊗ Z) ◁ (Y' ◁ d.adjoint P.r) ≫ d.adjoint P.r ▷ (Y' ⊗ 𝟙_ C)) ⊗≫ 𝟙 Y' := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (P.dual ⊗ Y) ◁ (P.s ▷ Z) ⊗≫
          P.dual ◁ (k ▷ (P.dual ⊗ Z) ≫ (Z ⊗ Y') ◁ d.adjoint P.r) ⊗≫ d.adjoint P.r ▷ Y' ⊗≫ 𝟙 Y' := by
        monoidal
    _ = 𝟙 _ ⊗≫ (P.dual ⊗ Y) ◁ (P.s ▷ Z) ⊗≫
          P.dual ◁ ((Y ⊗ Z) ◁ d.adjoint P.r ≫ k ▷ 𝟙_ C) ⊗≫ d.adjoint P.r ▷ Y' ⊗≫ 𝟙 Y' := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ P.dual ◁ (Y ◁ (P.s ▷ Z ≫ (α_ _ _ _).hom ≫ Z ◁ d.adjoint P.r)) ⊗≫
          P.dual ◁ k ⊗≫ d.adjoint P.r ▷ Y' ⊗≫ 𝟙 Y' := by monoidal
    _ = _ := by rw [P.zag]; monoidal

/-- **The bending is determined by the cap**: a map closed by the cap as `k` is is the bending of `k`. -/
theorem eq_bend {Y Y' : C} (k : Y ⊗ Z ⟶ Z ⊗ Y') (φ : P.dual ⊗ Y ⟶ Y' ⊗ P.dual)
    (h : φ ▷ Z ⊗≫ Y' ◁ d.adjoint P.r ⊗≫ 𝟙 Y' =
      𝟙 ((P.dual ⊗ Y) ⊗ Z) ⊗≫ P.dual ◁ k ⊗≫ d.adjoint P.r ▷ Y' ⊗≫ 𝟙 Y') : φ = bend P k := by
  calc φ = φ ⊗≫ Y' ◁ (P.dual ◁ P.s ≫ (α_ _ _ _).inv ≫ d.adjoint P.r ▷ P.dual) ⊗≫ 𝟙 _ := by
        rw [P.zig]; monoidal
    _ = 𝟙 _ ⊗≫ (φ ▷ 𝟙_ C ≫ (Y' ⊗ P.dual) ◁ P.s) ⊗≫ (Y' ◁ d.adjoint P.r) ▷ P.dual ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ ((P.dual ⊗ Y) ◁ P.s ≫ φ ▷ (Z ⊗ P.dual)) ⊗≫ (Y' ◁ d.adjoint P.r) ▷ P.dual ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (P.dual ⊗ Y) ◁ P.s ⊗≫ (φ ▷ Z ⊗≫ Y' ◁ d.adjoint P.r ⊗≫ 𝟙 Y') ▷ P.dual ⊗≫ 𝟙 _ := by
        monoidal
    _ = 𝟙 _ ⊗≫ (P.dual ⊗ Y) ◁ P.s ⊗≫
          (𝟙 ((P.dual ⊗ Y) ⊗ Z) ⊗≫ P.dual ◁ k ⊗≫ d.adjoint P.r ▷ Y' ⊗≫ 𝟙 Y') ▷ P.dual ⊗≫ 𝟙 _ := by
        rw [h]
    _ = bend P k := by unfold bend; monoidal

/-- **The cup is central** for the bending. -/
theorem cup_bend {Y Y' : C} (k : Y ⊗ Z ⟶ Z ⊗ Y') :
    (λ_ Y).inv ≫ P.s ▷ Y ⊗≫ Z ◁ bend P k = 𝟙 Y ⊗≫ Y ◁ P.s ⊗≫ k ▷ P.dual ⊗≫ 𝟙 _ := by
  calc (λ_ Y).inv ≫ P.s ▷ Y ⊗≫ Z ◁ bend P k
      = 𝟙 _ ⊗≫ (P.s ▷ (Y ⊗ 𝟙_ C) ≫ (Z ⊗ P.dual) ◁ (Y ◁ P.s)) ⊗≫ (Z ⊗ P.dual) ◁ (k ▷ P.dual) ⊗≫
          Z ◁ (d.adjoint P.r ▷ (Y' ⊗ P.dual)) ⊗≫ 𝟙 _ := by unfold bend; monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ (Y ◁ P.s) ≫ P.s ▷ (Y ⊗ (Z ⊗ P.dual))) ⊗≫ (Z ⊗ P.dual) ◁ (k ▷ P.dual) ⊗≫
          Z ◁ (d.adjoint P.r ▷ (Y' ⊗ P.dual)) ⊗≫ 𝟙 _ := by rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ Y ◁ P.s ⊗≫ (P.s ▷ (Y ⊗ Z) ≫ (Z ⊗ P.dual) ◁ k) ▷ P.dual ⊗≫
          Z ◁ (d.adjoint P.r ▷ (Y' ⊗ P.dual)) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ Y ◁ P.s ⊗≫ (𝟙_ C ◁ k ≫ P.s ▷ (Z ⊗ Y')) ▷ P.dual ⊗≫
          Z ◁ (d.adjoint P.r ▷ (Y' ⊗ P.dual)) ⊗≫ 𝟙 _ := by rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ Y ◁ P.s ⊗≫ k ▷ P.dual ⊗≫
          (P.s ▷ Z ≫ (α_ _ _ _).hom ≫ Z ◁ d.adjoint P.r) ▷ (Y' ⊗ P.dual) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [P.zag]; monoidal

/-- **A wire `W` that passes `Z` passes `Z̄` by the adjoint of the bent passage.** -/
theorem bend_hb {W : C} (K : HalfBraiding d W) : bend P (K.hb Z) = d.adjoint (K.hb P.dual) := by
  have N := K.natural (d.adjoint P.r)
  rw [K.tensor, K.unit] at N
  symm
  refine eq_bend P _ _ ?_
  calc d.adjoint (K.hb P.dual) ▷ Z ⊗≫ W ◁ d.adjoint P.r ⊗≫ 𝟙 W
      = d.adjoint (K.hb P.dual) ▷ Z ⊗≫ (W ◁ d.adjoint P.r ≫ (ρ_ W).hom ≫ (λ_ W).inv) ⊗≫ 𝟙 W := by
        monoidal
    _ = d.adjoint (K.hb P.dual) ▷ Z ⊗≫ (((α_ _ _ _).inv ≫ K.hb P.dual ▷ Z ≫ (α_ _ _ _).hom ≫
          P.dual ◁ K.hb Z ≫ (α_ _ _ _).inv) ≫ d.adjoint P.r ▷ W) ⊗≫ 𝟙 W := by rw [N]
    _ = 𝟙 _ ⊗≫ (d.adjoint (K.hb P.dual) ≫ K.hb P.dual) ▷ Z ⊗≫ P.dual ◁ K.hb Z ⊗≫
          d.adjoint P.r ▷ W ⊗≫ 𝟙 W := by monoidal
    _ = _ := by rw [K.unitary]; monoidal

end Bend

section DualPassage

variable {Z : C} (P : ConjugatePair d Z) (H : HalfBraiding d Z)

theorem hbinv_natural {Y Y' : C} (f : Y ⟶ Y') :
    f ▷ Z ≫ d.adjoint (H.hb Y') = d.adjoint (H.hb Y) ≫ Z ◁ f := by
  have h := H.natural f
  calc f ▷ Z ≫ d.adjoint (H.hb Y')
      = d.adjoint (H.hb Y) ≫ (H.hb Y ≫ f ▷ Z) ≫ d.adjoint (H.hb Y') := by
        rw [← Category.assoc, ← Category.assoc, H.unitary, Category.id_comp]
    _ = d.adjoint (H.hb Y) ≫ (Z ◁ f ≫ H.hb Y') ≫ d.adjoint (H.hb Y') := by rw [h]
    _ = _ := by rw [Category.assoc, H.unitary', Category.comp_id]

theorem hbinv_tensor (Y Y' : C) : d.adjoint (H.hb (Y ⊗ Y')) =
    (α_ _ _ _).hom ≫ Y ◁ d.adjoint (H.hb Y') ≫ (α_ _ _ _).inv ≫ d.adjoint (H.hb Y) ▷ Y' ≫
      (α_ _ _ _).hom := by
  rw [H.tensor]
  simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_associator,
    MonoidalDagger.adjoint_associator_inv, Category.assoc]

theorem hbinv_unit : d.adjoint (H.hb (𝟙_ C)) = (λ_ Z).hom ≫ (ρ_ Z).inv := by
  rw [H.unit]
  simp only [d.adjoint_comp, d.adjoint_rightUnitor, MonoidalDagger.adjoint_leftUnitor_inv]

/-- **The passage of the dual**: the bending of the inverse passage. -/
def dualHb (Y : C) : P.dual ⊗ Y ⟶ Y ⊗ P.dual := bend P (d.adjoint (H.hb Y))

theorem dualHb_natural {Y Y' : C} (f : Y ⟶ Y') : P.dual ◁ f ≫ dualHb P H Y' = dualHb P H Y ≫ f ▷ P.dual := by
  rw [dualHb, dualHb, ← bend_whiskerRight_comp, ← bend_comp_whiskerLeft, hbinv_natural]

theorem dualHb_unit : dualHb P H (𝟙_ C) = (ρ_ _).hom ≫ (λ_ _).inv := by
  symm
  refine eq_bend P _ _ ?_
  rw [hbinv_unit]
  monoidal

theorem dualHb_cap (Y : C) :
    dualHb P H Y ▷ Z ⊗≫ Y ◁ d.adjoint P.r ⊗≫ 𝟙 Y =
      𝟙 ((P.dual ⊗ Y) ⊗ Z) ⊗≫ P.dual ◁ d.adjoint (H.hb Y) ⊗≫ d.adjoint P.r ▷ Y ⊗≫ 𝟙 Y :=
  bend_cap P _

theorem dualHb_tensor (Y Y' : C) : dualHb P H (Y ⊗ Y') =
    (α_ _ _ _).inv ≫ dualHb P H Y ▷ Y' ≫ (α_ _ _ _).hom ≫ Y ◁ dualHb P H Y' ≫ (α_ _ _ _).inv := by
  symm
  refine eq_bend P _ _ ?_
  calc _
      = 𝟙 _ ⊗≫ dualHb P H Y ▷ (Y' ⊗ Z) ⊗≫
          Y ◁ (dualHb P H Y' ▷ Z ⊗≫ Y' ◁ d.adjoint P.r ⊗≫ 𝟙 Y') := by monoidal
    _ = 𝟙 _ ⊗≫ dualHb P H Y ▷ (Y' ⊗ Z) ⊗≫
          Y ◁ (𝟙 ((P.dual ⊗ Y') ⊗ Z) ⊗≫ P.dual ◁ d.adjoint (H.hb Y') ⊗≫ d.adjoint P.r ▷ Y' ⊗≫ 𝟙 Y') := by
        rw [dualHb_cap]
    _ = 𝟙 _ ⊗≫ (dualHb P H Y ▷ (Y' ⊗ Z) ≫ (Y ⊗ P.dual) ◁ d.adjoint (H.hb Y')) ⊗≫
          (Y ◁ d.adjoint P.r) ▷ Y' ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ ((P.dual ⊗ Y) ◁ d.adjoint (H.hb Y') ≫ dualHb P H Y ▷ (Z ⊗ Y')) ⊗≫
          (Y ◁ d.adjoint P.r) ▷ Y' ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ P.dual ◁ (Y ◁ d.adjoint (H.hb Y')) ⊗≫
          (dualHb P H Y ▷ Z ⊗≫ Y ◁ d.adjoint P.r ⊗≫ 𝟙 Y) ▷ Y' ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ P.dual ◁ (Y ◁ d.adjoint (H.hb Y')) ⊗≫
          (𝟙 ((P.dual ⊗ Y) ⊗ Z) ⊗≫ P.dual ◁ d.adjoint (H.hb Y) ⊗≫ d.adjoint P.r ▷ Y ⊗≫ 𝟙 Y) ▷ Y' ⊗≫
            𝟙 _ := by rw [dualHb_cap]
    _ = _ := by rw [hbinv_tensor]; monoidal

/-- **The cap is central** for the passages of `Z̄` and `Z`. -/
theorem dualHb_cap_central (Y : C) :
    (α_ _ _ _).hom ≫ P.dual ◁ H.hb Y ≫ (α_ _ _ _).inv ≫ dualHb P H Y ▷ Z ≫ (α_ _ _ _).hom ≫
      Y ◁ d.adjoint P.r = d.adjoint P.r ▷ Y ≫ (λ_ Y).hom ≫ (ρ_ Y).inv := by
  calc (α_ _ _ _).hom ≫ P.dual ◁ H.hb Y ≫ (α_ _ _ _).inv ≫ dualHb P H Y ▷ Z ≫ (α_ _ _ _).hom ≫
        Y ◁ d.adjoint P.r
      = (α_ _ _ _).hom ≫ P.dual ◁ H.hb Y ≫ (α_ _ _ _).inv ≫
          (dualHb P H Y ▷ Z ⊗≫ Y ◁ d.adjoint P.r ⊗≫ 𝟙 Y) ≫ (ρ_ Y).inv := by monoidal
    _ = (α_ _ _ _).hom ≫ P.dual ◁ H.hb Y ≫ (α_ _ _ _).inv ≫
          (𝟙 ((P.dual ⊗ Y) ⊗ Z) ⊗≫ P.dual ◁ d.adjoint (H.hb Y) ⊗≫ d.adjoint P.r ▷ Y ⊗≫ 𝟙 Y) ≫
            (ρ_ Y).inv := by rw [dualHb_cap]
    _ = 𝟙 _ ⊗≫ P.dual ◁ (H.hb Y ≫ d.adjoint (H.hb Y)) ⊗≫ d.adjoint P.r ▷ Y ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [H.unitary']; monoidal

/-- **The cup is central** for the passages of `Z` and `Z̄`. -/
theorem dualHb_cup_central (Y : C) :
    P.s ▷ Y ≫ (α_ _ _ _).hom ≫ Z ◁ dualHb P H Y ≫ (α_ _ _ _).inv ≫ H.hb Y ▷ P.dual ≫
      (α_ _ _ _).hom = ((λ_ Y).hom ≫ (ρ_ Y).inv) ≫ Y ◁ P.s := by
  calc P.s ▷ Y ≫ (α_ _ _ _).hom ≫ Z ◁ dualHb P H Y ≫ (α_ _ _ _).inv ≫ H.hb Y ▷ P.dual ≫ (α_ _ _ _).hom
      = (λ_ Y).hom ≫ ((λ_ Y).inv ≫ P.s ▷ Y ⊗≫ Z ◁ bend P (d.adjoint (H.hb Y))) ≫
          (α_ _ _ _).inv ≫ H.hb Y ▷ P.dual ≫ (α_ _ _ _).hom := by unfold dualHb; monoidal
    _ = (λ_ Y).hom ≫ (𝟙 Y ⊗≫ Y ◁ P.s ⊗≫ d.adjoint (H.hb Y) ▷ P.dual ⊗≫ 𝟙 _) ≫
          (α_ _ _ _).inv ≫ H.hb Y ▷ P.dual ≫ (α_ _ _ _).hom := by rw [cup_bend]
    _ = 𝟙 _ ⊗≫ Y ◁ P.s ⊗≫ (d.adjoint (H.hb Y) ≫ H.hb Y) ▷ P.dual ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [H.unitary]; monoidal

end DualPassage

section Mates

/-- The left dual given by a conjugate pair. -/
@[instance_reducible]
def leftDualOf {X : C} (P : ConjugatePair d X) : HasLeftDual X where
  leftDual := P.dual
  exact := P.dualPair.exactPairing

variable {X X' X'' : C}

theorem lmate_eq (P : ConjugatePair d X) (P' : ConjugatePair d X') (T : X ⟶ X') :
    lmate P P' T = @leftAdjointMate C _ _ X X' (leftDualOf P) (leftDualOf P') T := rfl

theorem lmate_comp (P : ConjugatePair d X) (P' : ConjugatePair d X') (P'' : ConjugatePair d X'')
    (T : X ⟶ X') (T' : X' ⟶ X'') : lmate P P'' (T ≫ T') = lmate P' P'' T' ≫ lmate P P' T := by
  rw [lmate_eq, lmate_eq, lmate_eq]
  exact @comp_leftAdjointMate C _ _ X X' X'' (leftDualOf P) (leftDualOf P') (leftDualOf P'') T T'

theorem lmate_id (P : ConjugatePair d X) : lmate P P (𝟙 X) = 𝟙 _ := by
  rw [lmate_eq]
  exact @leftAdjointMate_id C _ _ X (leftDualOf P)

theorem adjoint_lmate (P : ConjugatePair d X) (P' : ConjugatePair d X') (T : X ⟶ X') :
    d.adjoint (lmate P P' T) = rmate P' P (d.adjoint T) := by
  simp only [lmate, rmate, d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight,
    d.adjoint_adjoint, d.adjoint_associator, d.adjoint_rightUnitor, MonoidalDagger.adjoint_leftUnitor_inv,
    Category.assoc]
  monoidal

theorem lmate_cap (P : ConjugatePair d X) (P' : ConjugatePair d X') (T : X ⟶ X') :
    X ◁ lmate P P' T ≫ d.adjoint P.s = T ▷ P'.dual ≫ d.adjoint P'.s :=
  @leftAdjointMate_comp_evaluation C _ _ X X' (leftDualOf P) (leftDualOf P') T

/-- **The bending determines the map.** -/
theorem lmate_injective (P : ConjugatePair d X) (P' : ConjugatePair d X') {T T' : X ⟶ X'}
    (h : lmate P P' T = lmate P P' T') : T = T' := by
  have z : X' ◁ P'.r ≫ (α_ _ _ _).inv ≫ d.adjoint P'.s ▷ X' = (ρ_ X').hom ≫ (λ_ X').inv :=
    P'.dualPair.zig
  have key : ∀ T : X ⟶ X', T = 𝟙 _ ⊗≫ X ◁ P'.r ⊗≫ (X ◁ lmate P P' T ≫ d.adjoint P.s) ▷ X' ⊗≫ 𝟙 _ := by
    intro T
    rw [lmate_cap]
    calc T = T ⊗≫ (X' ◁ P'.r ≫ (α_ _ _ _).inv ≫ d.adjoint P'.s ▷ X') ⊗≫ 𝟙 _ := by rw [z]; monoidal
      _ = 𝟙 _ ⊗≫ (T ▷ 𝟙_ C ≫ X' ◁ P'.r) ⊗≫ d.adjoint P'.s ▷ X' ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (X ◁ P'.r ≫ T ▷ (P'.dual ⊗ X')) ⊗≫ d.adjoint P'.s ▷ X' ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
      _ = _ := by monoidal
  rw [key T, key T', h]

theorem lmate_adjoint_std (S : StandardPairs d) {A : ConjugatePair d X} {B : ConjugatePair d X'}
    (hA : S.Std A) (hB : S.Std B) (T : X ⟶ X') : lmate B A (d.adjoint T) = d.adjoint (lmate A B T) := by
  rw [adjoint_lmate, S.balanced hB hA]

end Mates

section Unitary

variable {Z : C} (P : ConjugatePair d Z) (H : HalfBraiding d Z)

theorem zig_adjoint {Y : C} (Q : ConjugatePair d Y) :
    Q.r ▷ Q.dual ≫ (α_ _ _ _).hom ≫ Q.dual ◁ d.adjoint Q.s = (λ_ Q.dual).hom ≫ (ρ_ Q.dual).inv := by
  have h := congrArg d.adjoint Q.zig
  simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_adjoint,
    MonoidalDagger.adjoint_associator_inv, d.adjoint_rightUnitor, MonoidalDagger.adjoint_leftUnitor_inv,
    Category.assoc] at h
  exact h

theorem lmate_tensorPair_eq {Y : C} (Q : ConjugatePair d Y) (T : P.dual ⊗ Y ⟶ Y ⊗ P.dual) :
    lmate (P.dualPair.tensorPair Q) (Q.tensorPair P.dualPair) T =
      (λ_ (Z ⊗ Q.dual)).inv ≫ nest Q.r P.s ▷ (Z ⊗ Q.dual) ≫ ((Q.dual ⊗ Z) ◁ T) ▷ (Z ⊗ Q.dual) ≫
        (α_ _ _ _).hom ≫ (Q.dual ⊗ Z) ◁ d.adjoint (nest Q.s P.r) ≫ (ρ_ _).hom := rfl

/-- **The full left bending of the passage of the dual is the passage through the dual of `Y`.** -/
theorem lmate_dualHb {Y : C} (Q : ConjugatePair d Y) :
    lmate (P.dualPair.tensorPair Q) (Q.tensorPair P.dualPair) (dualHb P H Y) = H.hb Q.dual := by
  have N := H.natural Q.r
  rw [H.tensor, H.unit] at N
  rw [lmate_tensorPair_eq, adjoint_nest]
  calc _ = 𝟙 _ ⊗≫ Q.r ▷ (Z ⊗ Q.dual) ⊗≫
        Q.dual ◁ ((λ_ Y).inv ≫ P.s ▷ Y ⊗≫ Z ◁ bend P (d.adjoint (H.hb Y))) ▷ (Z ⊗ Q.dual) ⊗≫
        Q.dual ◁ (Z ◁ ((Y ◁ d.adjoint P.r) ▷ Q.dual)) ⊗≫ (Q.dual ⊗ Z) ◁ d.adjoint Q.s ⊗≫ 𝟙 _ := by
        unfold nest dualHb; monoidal
    _ = 𝟙 _ ⊗≫ Q.r ▷ (Z ⊗ Q.dual) ⊗≫
        Q.dual ◁ (𝟙 Y ⊗≫ Y ◁ P.s ⊗≫ d.adjoint (H.hb Y) ▷ P.dual ⊗≫ 𝟙 _) ▷ (Z ⊗ Q.dual) ⊗≫
        Q.dual ◁ (Z ◁ ((Y ◁ d.adjoint P.r) ▷ Q.dual)) ⊗≫ (Q.dual ⊗ Z) ◁ d.adjoint Q.s ⊗≫ 𝟙 _ := by
        rw [cup_bend]
    _ = 𝟙 _ ⊗≫ Q.r ▷ (Z ⊗ Q.dual) ⊗≫ Q.dual ◁ ((Y ◁ P.s) ▷ (Z ⊗ Q.dual)) ⊗≫
        Q.dual ◁ (d.adjoint (H.hb Y) ▷ ((P.dual ⊗ Z) ⊗ Q.dual) ≫ (Z ⊗ Y) ◁ (d.adjoint P.r ▷ Q.dual)) ⊗≫
        (Q.dual ⊗ Z) ◁ d.adjoint Q.s ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ Q.r ▷ (Z ⊗ Q.dual) ⊗≫ Q.dual ◁ ((Y ◁ P.s) ▷ (Z ⊗ Q.dual)) ⊗≫
        Q.dual ◁ ((Y ⊗ Z) ◁ (d.adjoint P.r ▷ Q.dual) ≫ d.adjoint (H.hb Y) ▷ (𝟙_ C ⊗ Q.dual)) ⊗≫
        (Q.dual ⊗ Z) ◁ d.adjoint Q.s ⊗≫ 𝟙 _ := by rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ Q.r ▷ (Z ⊗ Q.dual) ⊗≫
        Q.dual ◁ (Y ◁ ((P.s ▷ Z ≫ (α_ _ _ _).hom ≫ Z ◁ d.adjoint P.r) ▷ Q.dual)) ⊗≫
        Q.dual ◁ (d.adjoint (H.hb Y) ▷ Q.dual) ⊗≫ (Q.dual ⊗ Z) ◁ d.adjoint Q.s ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ ((ρ_ Z).hom ≫ (λ_ Z).inv ≫ Q.r ▷ Z) ▷ Q.dual ⊗≫
        Q.dual ◁ (d.adjoint (H.hb Y) ▷ Q.dual) ⊗≫ (Q.dual ⊗ Z) ◁ d.adjoint Q.s ⊗≫ 𝟙 _ := by
        rw [P.zag]; monoidal
    _ = 𝟙 _ ⊗≫ (Z ◁ Q.r ≫ (α_ _ _ _).inv ≫ H.hb Q.dual ▷ Y ≫ (α_ _ _ _).hom ≫ Q.dual ◁ H.hb Y ≫
          (α_ _ _ _).inv) ▷ Q.dual ⊗≫
        Q.dual ◁ (d.adjoint (H.hb Y) ▷ Q.dual) ⊗≫ (Q.dual ⊗ Z) ◁ d.adjoint Q.s ⊗≫ 𝟙 _ := by
        rw [← Category.assoc, ← N]
    _ = 𝟙 _ ⊗≫ (Z ◁ Q.r) ▷ Q.dual ⊗≫ H.hb Q.dual ▷ (Y ⊗ Q.dual) ⊗≫
        Q.dual ◁ ((H.hb Y ≫ d.adjoint (H.hb Y)) ▷ Q.dual) ⊗≫ (Q.dual ⊗ Z) ◁ d.adjoint Q.s ⊗≫ 𝟙 _ := by
        monoidal
    _ = 𝟙 _ ⊗≫ (Z ◁ Q.r) ▷ Q.dual ⊗≫
        (H.hb Q.dual ▷ (Y ⊗ Q.dual) ≫ (Q.dual ⊗ Z) ◁ d.adjoint Q.s) ⊗≫ 𝟙 _ := by
        rw [H.unitary']; monoidal
    _ = 𝟙 _ ⊗≫ (Z ◁ Q.r) ▷ Q.dual ⊗≫
        ((Z ⊗ Q.dual) ◁ d.adjoint Q.s ≫ H.hb Q.dual ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ Z ◁ (Q.r ▷ Q.dual ≫ (α_ _ _ _).hom ≫ Q.dual ◁ d.adjoint Q.s) ⊗≫ H.hb Q.dual ⊗≫ 𝟙 _ := by
        monoidal
    _ = H.hb Q.dual := by rw [zig_adjoint]; monoidal

/-- **The passage of the dual is unitary** for a standard conjugate pair. -/
theorem dualHb_unitary (S : StandardPairs d) (hP : S.Std P) (Y : C) :
    d.adjoint (dualHb P H Y) ≫ dualHb P H Y = 𝟙 _ ∧ dualHb P H Y ≫ d.adjoint (dualHb P H Y) = 𝟙 _ := by
  obtain ⟨Q, hQ⟩ := S.exists_std Y
  have h1 : S.Std (P.dualPair.tensorPair Q) := S.tensor (S.dual hP) hQ
  have h2 : S.Std (Q.tensorPair P.dualPair) := S.tensor hQ (S.dual hP)
  have hl := lmate_dualHb P H Q
  have ha := lmate_adjoint_std S h1 h2 (dualHb P H Y)
  constructor
  · apply lmate_injective (Q.tensorPair P.dualPair) (Q.tensorPair P.dualPair)
    rw [lmate_comp _ (P.dualPair.tensorPair Q), ha, hl, lmate_id]
    exact H.unitary' _
  · apply lmate_injective (P.dualPair.tensorPair Q) (P.dualPair.tensorPair Q)
    rw [lmate_comp _ (Q.tensorPair P.dualPair), ha, hl, lmate_id]
    exact H.unitary _

/-- **The passage of the dual** of a wire with a unitary passage, for a standard conjugate pair. -/
def dualHalfBraiding (S : StandardPairs d) (hP : S.Std P) : HalfBraiding d P.dual where
  hb := dualHb P H
  natural f := dualHb_natural P H f
  tensor Y Y' := dualHb_tensor P H Y Y'
  unit := dualHb_unit P H
  unitary Y := (dualHb_unitary P H S hP Y).1
  unitary' Y := (dualHb_unitary P H S hP Y).2

/-- **A wire that passes `Z` passes its dual** inversely to the passage of the dual. -/
theorem dualHb_symm {W : C} (K : HalfBraiding d W) (h : H.hb W ≫ K.hb Z = 𝟙 _) :
    dualHb P H W ≫ K.hb P.dual = 𝟙 _ ∧ K.hb P.dual ≫ dualHb P H W = 𝟙 _ := by
  have e : d.adjoint (H.hb W) = K.hb Z := by
    rw [← Category.comp_id (d.adjoint (H.hb W)), ← h, ← Category.assoc, H.unitary, Category.id_comp]
  have e' : dualHb P H W = d.adjoint (K.hb P.dual) := by rw [dualHb, e, bend_hb]
  rw [e']
  exact ⟨K.unitary _, K.unitary' _⟩

end Unitary

section Letters

variable {Λ : Type} {Zl : Λ → C} (Z : CentralLetters Zl d) (S : StandardPairs d)

/-- The passage of a central letter as a half-braiding. -/
def letterHB (a : Λ) : HalfBraiding d (Zl a) where
  hb := Z.hb a
  natural f := Z.natural a f
  tensor := Z.tensor a
  unit := Z.unit a
  unitary := Z.unitary a
  unitary' := Z.unitary' a

@[simp] theorem letterHB_hb (a : Λ) : (letterHB Z a).hb = Z.hb a := rfl

/-- The standard conjugate pair of a central letter. -/
def stdPair (a : Λ) : ConjugatePair d (Zl a) := (S.exists_std (Zl a)).choose

theorem stdPair_std (a : Λ) : S.Std (stdPair (Zl := Zl) S a) := (S.exists_std (Zl a)).choose_spec

/-- **The central letters and their duals.** -/
def withDuals : Λ ⊕ Λ → C
  | .inl a => Zl a
  | .inr a => (stdPair (Zl := Zl) S a).dual

/-- The passages of the central letters and of their duals. -/
def withDualsHB : ∀ x : Λ ⊕ Λ, HalfBraiding d (withDuals (Zl := Zl) S x)
  | .inl a => letterHB Z a
  | .inr a => dualHalfBraiding (stdPair S a) (letterHB Z a) S (stdPair_std S a)

theorem withDualsHB_symm : ∀ x y : Λ ⊕ Λ,
    (withDualsHB Z S x).hb (withDuals S y) ≫ (withDualsHB Z S y).hb (withDuals S x) = 𝟙 _
  | .inl a, .inl b => Z.symm a b
  | .inr a, .inl b => (dualHb_symm (stdPair S a) (letterHB Z a) (letterHB Z b) (Z.symm a b)).1
  | .inl a, .inr b => (dualHb_symm (stdPair S b) (letterHB Z b) (letterHB Z a) (Z.symm b a)).2
  | .inr a, .inr b => (dualHb_symm (stdPair S a) (letterHB Z a) (withDualsHB Z S (.inr b))
      ((dualHb_symm (stdPair S b) (letterHB Z b) (letterHB Z a) (Z.symm b a)).2)).1

/-- **The central letters together with their duals**, with the passages of the duals. -/
def centralWithDuals : CentralLetters (withDuals (Zl := Zl) S) d where
  hb x := (withDualsHB Z S x).hb
  natural x _ _ f := (withDualsHB Z S x).natural f
  tensor x := (withDualsHB Z S x).tensor
  unit x := (withDualsHB Z S x).unit
  unitary x := (withDualsHB Z S x).unitary
  unitary' x := (withDualsHB Z S x).unitary'
  symm := withDualsHB_symm Z S

theorem cap_central (a : Λ) :
    IsCentral (centralWithDuals Z S) (U := .tensor (.letter (.inr a)) (.letter (.inl a))) (W := .empty)
      (d.adjoint (stdPair S a).r) := fun Y => by
  have h := dualHb_cap_central (stdPair S a) (letterHB Z a) Y
  change d.adjoint (stdPair S a).r ▷ Y ≫ ((λ_ Y).hom ≫ (ρ_ Y).inv) =
    ((α_ _ _ _).hom ≫ (stdPair S a).dual ◁ Z.hb a Y ≫ (α_ _ _ _).inv ≫
      dualHb (stdPair S a) (letterHB Z a) Y ▷ Zl a ≫ (α_ _ _ _).hom) ≫ Y ◁ d.adjoint (stdPair S a).r
  simpa only [Category.assoc, letterHB_hb] using h.symm

theorem cup_central (a : Λ) :
    IsCentral (centralWithDuals Z S) (U := .empty) (W := .tensor (.letter (.inl a)) (.letter (.inr a)))
      (stdPair S a).s := fun Y => by
  have h := dualHb_cup_central (stdPair S a) (letterHB Z a) Y
  change (stdPair S a).s ▷ Y ≫ ((α_ _ _ _).hom ≫ Zl a ◁ dualHb (stdPair S a) (letterHB Z a) Y ≫
      (α_ _ _ _).inv ≫ Z.hb a Y ▷ (stdPair S a).dual ≫ (α_ _ _ _).hom) =
    ((λ_ Y).hom ≫ (ρ_ Y).inv) ≫ Y ◁ (stdPair S a).s
  simpa only [Category.assoc, letterHB_hb] using h

/-- **The duals of the central letters**: each letter and its dual are paired by central cups and caps. -/
def withDualsDuals : CentralDuals (centralWithDuals Z S) where
  conj := Sum.swap
  coev
    | .inl a => (stdPair S a).s
    | .inr a => (stdPair S a).r
  ev
    | .inl a => d.adjoint (stdPair S a).r
    | .inr a => d.adjoint (stdPair S a).s
  coev_central
    | .inl a => cup_central Z S a
    | .inr a => by
      show IsCentral (centralWithDuals Z S) (U := .empty)
        (W := .tensor (.letter (.inr a)) (.letter (.inl a))) (stdPair S a).r
      have h := isCentral_adjoint (cap_central Z S a)
      intro Y
      have hY := h Y
      erw [d.adjoint_adjoint] at hY
      exact hY
  ev_central
    | .inl a => cap_central Z S a
    | .inr a => isCentral_adjoint (cup_central Z S a)
  zig
    | .inl a => (stdPair S a).zig
    | .inr a => (stdPair S a).dualPair.zig
  zag
    | .inl a => (stdPair S a).zag
    | .inr a => (stdPair S a).dualPair.zag

end Letters

end SymPlGH.Paper.OddMoment
