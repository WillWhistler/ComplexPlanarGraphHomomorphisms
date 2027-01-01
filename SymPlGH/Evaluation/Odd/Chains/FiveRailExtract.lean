module

public import SymPlGH.Evaluation.Odd.Chains.FiveRail

/-!
# The five-rail relation (in the proof of Lemma 15.16)

See the proof of Lemma 15.16, with `E_5(z) := z (x) eta_Q (x) eta_P`, `E'_5(z) := z (x) eta_P (x) eta_Q`,
`F_5 := eta_P^* (x) eta_Q^* (x) I` and `F'_5 := eta_Q^* (x) eta_P^* (x) I`. As in the proof of Theorem 15.11,
`F'_5 A'_5 Omega A_5 E_5 = (r I)(I s)`, `F_5 A_5 Omega^* A'_5 E'_5 = (s I)(I r)`, `Omega E_5 = E'_5 (C_0 I)` and
`F'_5 Omega = (I C_0^*) F_5`; applying `F'_5` and `E_5` to the commutation identity gives, on `P_e Q_e Z`, the
five-rail relation `(I C_0)(r I)(I s) = (s I)(I r)(C_0 I)`.

On the uncut rails, with the cut by `e` carried by the corner crossing `X`:

* `insert` (`E_5`), `contractL` (`F_5`; the mirror's is `F'_5`) and `pass = (R ⊗ 1)(1 ⊗ S)`;
* `extract`: `F'_5 A'_5 Ω A_5 E_5` is the passage cut by `e` on both sides;
* `insert_omega`, `omega_contractL`: `Ω E_5 = E'_5 (X ⊗ 1)` and `F'_5 Ω = (1 ⊗ X^*) F_5`, cut by `e`;
* `relation`: **the five-rail relation** `e(PQ T)e ((1 ⊗ X)(R ⊗ 1)(1 ⊗ S)) = e(PQ T)e ((S ⊗ 1)(1 ⊗ R)(X ⊗ 1))`, from the
  commutation of the rail with the conjugated mirror rail whenever the nested cups do not vanish; when they vanish,
  `e (P ⊗ Q) = 0` and both sides vanish.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains.FiveRail.Data

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.LiftDagger

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} (D : Data d)

/-- The input `(P ⊗ Q) ⊗ T` of the passage of the pair. -/
abbrev In : C := (D.P.obj ⊗ D.Q.obj) ⊗ D.T

/-- **The passage of the pair** `(R ⊗ 1)(1 ⊗ S) : (P ⊗ Q) ⊗ T → T ⊗ (P ⊗ Q)`. -/
def pass : D.In ⟶ D.T ⊗ (D.P.obj ⊗ D.Q.obj) := (D.R.tensorLeft D.S).map

/-- `E_5`: the units `η_Q ⊗ η_P` inserted on the right. -/
def insert : D.In ⟶ D.Y :=
  (ρ_ D.In).inv ≫ (D.In ◁ ((λ_ (𝟙_ C)).inv ≫ (D.Q.unit ⊗ₘ D.P.unit))) ≫
    (α_ (D.P.obj ⊗ D.Q.obj) D.T (D.Q.obj ⊗ D.P.obj)).hom

/-- `F_5`: the counits `ε_P ⊗ ε_Q` on the left legs. -/
def contractL : D.Y ⟶ D.T ⊗ (D.Q.obj ⊗ D.P.obj) :=
  (((d.adjoint D.P.unit ⊗ₘ d.adjoint D.Q.unit) ≫ (λ_ (𝟙_ C)).hom) ▷ (D.T ⊗ (D.Q.obj ⊗ D.P.obj))) ≫ (λ_ _).hom

/-! ### Local laws -/

/-- The counit of `Q` through `X`, cut by `e`. -/
theorem X_counitQ : D.X ≫ (d.adjoint D.Q.unit ▷ D.P.obj) ≫ (λ_ D.P.obj).hom =
    (D.P.obj ◁ d.adjoint D.Q.unit) ≫ (ρ_ D.P.obj).hom ≫ lact D.e D.P.obj := by
  have h := congrArg d.adjoint D.adjX_unitQ
  simp only [adjoint_comp', adjoint_whiskerRight', adjoint_whiskerLeft', adjoint_leftUnitor_inv,
    adjoint_rightUnitor_inv, adjoint_adjoint', CornerCross.adjoint_lact D.e D.e_adjoint, Category.assoc] at h
  exact h

/-- Both units through `X^*`. -/
theorem units_adjX : (λ_ (𝟙_ C)).inv ≫ (D.Q.unit ⊗ₘ D.P.unit) ≫ d.adjoint D.X =
    D.e ≫ D.Q.unit ≫ (λ_ D.Q.obj).inv ≫ (D.P.unit ▷ D.Q.obj) := by
  rw [unitors_inv_equal, rightUnitor_inv_comp_tensorHom_assoc, D.adjX_unitP, ← Category.assoc D.Q.unit,
    CornerCross.state_lact, Category.assoc]

/-- Both counits through `X`. -/
theorem X_counits : D.X ≫ (d.adjoint D.Q.unit ⊗ₘ d.adjoint D.P.unit) ≫ (λ_ (𝟙_ C)).hom =
    ((d.adjoint D.P.unit ⊗ₘ d.adjoint D.Q.unit) ≫ (λ_ (𝟙_ C)).hom) ≫ D.e := by
  have hε : (d.adjoint D.P.unit ⊗ₘ d.adjoint D.Q.unit) ≫ (λ_ (𝟙_ C)).hom =
      (D.P.obj ◁ d.adjoint D.Q.unit) ≫ (ρ_ D.P.obj).hom ≫ d.adjoint D.P.unit := by
    rw [tensorHom_def', Category.assoc, unitors_equal, rightUnitor_naturality]
  have hε' : (d.adjoint D.Q.unit ⊗ₘ d.adjoint D.P.unit) ≫ (λ_ (𝟙_ C)).hom =
      (d.adjoint D.Q.unit ▷ D.P.obj) ≫ (λ_ D.P.obj).hom ≫ d.adjoint D.P.unit := by
    rw [MonoidalCategory.tensorHom_def, Category.assoc, leftUnitor_naturality]
  rw [hε', reassoc_of% D.X_counitQ, hε, Category.assoc, Category.assoc, lact_natural, lact_unit]

/-- The left actions of `e` on `P` and `Q` combine into the cut. -/
theorem lact_ract_split : lact D.e D.P.obj ▷ (D.T ⊗ D.Q.obj) ⊗≫ (D.P.obj ⊗ D.T) ◁ lact D.e D.Q.obj =
    D.cut (D.P.obj ⊗ (D.T ⊗ D.Q.obj)) ⊗≫ 𝟙 ((D.P.obj ⊗ D.T) ⊗ D.Q.obj) := by
  rw [← lact_tensor, D.e_Q, ← ract_tensor]
  unfold cut
  simp only [monoidalComp]
  rw [← ract_natural]
  simp only [Category.assoc, Category.comp_id]

/-- The right action of `e` fixes the cut. -/
theorem ract_cut (Z : C) : ract D.e Z ≫ D.cut Z = D.cut Z := by
  unfold cut
  rw [← Category.assoc, ← lact_ract, Category.assoc, CornerCross.ract_idem D.e D.e_idem]

/-- The cut on `Z` is idempotent. -/
theorem cut_idem (Z : C) : D.cut Z ≫ D.cut Z = D.cut Z := by
  unfold cut
  rw [Category.assoc, ← Category.assoc (ract D.e Z), ← lact_ract, Category.assoc,
    CornerCross.ract_idem D.e D.e_idem, ← Category.assoc, CornerCross.lact_idem D.e D.e_idem]

/-- The adjoint of `omega` is the `omega` of the mirror. -/
theorem adjoint_omega : d.adjoint D.omega = D.mirror.omega := by
  unfold omega
  rw [ReadWords.adjoint_tensorHom', adjoint_whiskerLeft']

/-! ### The four identities of the extraction -/

/-- `A_5 E_5`: split `Q`, pass its right leg through `T`, and insert the unit of `P`. -/
theorem insert_rail : D.insert ≫ D.rail =
    𝟙 D.In ⊗≫ D.P.obj ◁ (d.adjoint D.Q.mul ▷ D.T) ⊗≫ D.P.obj ◁ D.Q.obj ◁ D.S.map ⊗≫
      (D.P.obj ⊗ (D.Q.obj ⊗ (D.T ⊗ D.Q.obj))) ◁ D.P.unit ⊗≫ 𝟙 D.Y := by
  calc D.insert ≫ D.rail
      = 𝟙 D.In ⊗≫ D.P.obj ◁ (D.Q.obj ◁ ((ρ_ D.T).inv ≫ D.T ◁ D.Q.unit)) ⊗≫
          ((D.P.obj ⊗ (D.Q.obj ⊗ (D.T ⊗ D.Q.obj))) ◁ D.P.unit ≫
            (D.P.obj ◁ control D.Q D.S) ▷ D.P.obj) ⊗≫ 𝟙 D.Y := by
        unfold insert rail beta
        rw [MonoidalCategory.tensorHom_def]
        simp only [adjoint_comp', adjoint_whiskerLeft', adjoint_associator_hom, adjoint_associator_inv]
        monoidal
    _ = 𝟙 D.In ⊗≫ D.P.obj ◁ (D.Q.obj ◁ ((ρ_ D.T).inv ≫ D.T ◁ D.Q.unit)) ⊗≫
          ((D.P.obj ◁ control D.Q D.S) ▷ 𝟙_ C ≫
            (D.P.obj ⊗ (D.Q.obj ⊗ (D.T ⊗ D.Q.obj))) ◁ D.P.unit) ⊗≫ 𝟙 D.Y := by
        rw [whisker_exchange]
    _ = 𝟙 D.In ⊗≫ D.P.obj ◁ ((D.Q.obj ◁ ((ρ_ D.T).inv ≫ D.T ◁ D.Q.unit)) ≫ control D.Q D.S) ⊗≫
          (D.P.obj ⊗ (D.Q.obj ⊗ (D.T ⊗ D.Q.obj))) ◁ D.P.unit ⊗≫ 𝟙 D.Y := by
        monoidal
    _ = _ := by
        rw [control_unit]
        monoidal

/-- `F_5 A_5`: the counit of `P` on the left, and the action of `Q` through `T` in the middle. -/
theorem rail_contractL : D.rail ≫ D.contractL =
    𝟙 D.Y ⊗≫ D.P.obj ◁ (act D.Q D.S ▷ D.P.obj) ⊗≫ d.adjoint D.P.unit ▷ ((D.T ⊗ D.Q.obj) ⊗ D.P.obj) ⊗≫
      𝟙 (D.T ⊗ (D.Q.obj ⊗ D.P.obj)) := by
  calc D.rail ≫ D.contractL
      = 𝟙 D.Y ⊗≫ D.P.obj ◁ ((control D.Q D.S ≫ (d.adjoint D.Q.unit ▷ (D.T ⊗ D.Q.obj)) ≫
          (λ_ (D.T ⊗ D.Q.obj)).hom) ▷ D.P.obj) ⊗≫ d.adjoint D.P.unit ▷ ((D.T ⊗ D.Q.obj) ⊗ D.P.obj) ⊗≫
          𝟙 (D.T ⊗ (D.Q.obj ⊗ D.P.obj)) := by
        unfold rail beta contractL
        rw [tensorHom_def']
        simp only [adjoint_comp', adjoint_whiskerLeft', adjoint_associator_hom, adjoint_associator_inv]
        monoidal
    _ = _ := by rw [counit_control]

/-- **`F'_5 A'_5 Ω A_5 E_5` is the passage of the pair cut by `e`** (Section 15): the unit flip of `X^*`, the
action of the unit through `R`, the counit of `X` and the counit of `Q` remove the inserted units and the counits. -/
theorem extract : D.insert ≫ D.rail ≫ D.omega ≫ D.mirror.rail ≫ D.mirror.contractL = D.cut D.In ≫ D.pass := by
  have hr := D.mirror.rail_contractL
  calc D.insert ≫ D.rail ≫ D.omega ≫ D.mirror.rail ≫ D.mirror.contractL
      = (D.insert ≫ D.rail) ≫ D.omega ≫ (D.mirror.rail ≫ D.mirror.contractL) := by simp only [Category.assoc]
    _ = 𝟙 D.In ⊗≫ D.P.obj ◁ (d.adjoint D.Q.mul ▷ D.T) ⊗≫ D.P.obj ◁ D.Q.obj ◁ D.S.map ⊗≫
          (((D.P.obj ⊗ D.Q.obj) ⊗ (D.T ⊗ D.Q.obj)) ◁ D.P.unit ≫ (D.X ▷ (D.T ⊗ D.Q.obj)) ▷ D.P.obj) ⊗≫
          (D.Q.obj ⊗ D.P.obj) ◁ D.T ◁ d.adjoint D.X ⊗≫ D.Q.obj ◁ (act D.P D.R ▷ D.Q.obj) ⊗≫
          d.adjoint D.Q.unit ▷ ((D.T ⊗ D.P.obj) ⊗ D.Q.obj) ⊗≫ 𝟙 (D.T ⊗ (D.P.obj ⊗ D.Q.obj)) := by
        rw [insert_rail, hr]
        unfold omega
        rw [MonoidalCategory.tensorHom_def]
        monoidal
    _ = 𝟙 D.In ⊗≫ D.P.obj ◁ (d.adjoint D.Q.mul ▷ D.T) ⊗≫ D.P.obj ◁ D.Q.obj ◁ D.S.map ⊗≫
          ((D.X ▷ (D.T ⊗ D.Q.obj)) ▷ 𝟙_ C ≫ ((D.Q.obj ⊗ D.P.obj) ⊗ (D.T ⊗ D.Q.obj)) ◁ D.P.unit) ⊗≫
          (D.Q.obj ⊗ D.P.obj) ◁ D.T ◁ d.adjoint D.X ⊗≫ D.Q.obj ◁ (act D.P D.R ▷ D.Q.obj) ⊗≫
          d.adjoint D.Q.unit ▷ ((D.T ⊗ D.P.obj) ⊗ D.Q.obj) ⊗≫ 𝟙 (D.T ⊗ (D.P.obj ⊗ D.Q.obj)) := by
        rw [whisker_exchange]
    _ = 𝟙 D.In ⊗≫ D.P.obj ◁ (d.adjoint D.Q.mul ▷ D.T) ⊗≫ D.P.obj ◁ D.Q.obj ◁ D.S.map ⊗≫
          D.X ▷ (D.T ⊗ D.Q.obj) ⊗≫
          (D.Q.obj ⊗ D.P.obj) ◁ D.T ◁ ((ρ_ D.Q.obj).inv ≫ D.Q.obj ◁ D.P.unit ≫ d.adjoint D.X) ⊗≫
          D.Q.obj ◁ (act D.P D.R ▷ D.Q.obj) ⊗≫
          d.adjoint D.Q.unit ▷ ((D.T ⊗ D.P.obj) ⊗ D.Q.obj) ⊗≫ 𝟙 (D.T ⊗ (D.P.obj ⊗ D.Q.obj)) := by
        monoidal
    _ = 𝟙 D.In ⊗≫ D.P.obj ◁ (d.adjoint D.Q.mul ▷ D.T) ⊗≫ D.P.obj ◁ D.Q.obj ◁ D.S.map ⊗≫
          D.X ▷ (D.T ⊗ D.Q.obj) ⊗≫
          (D.Q.obj ⊗ D.P.obj) ◁ D.T ◁ (lact D.e D.Q.obj ≫ (λ_ D.Q.obj).inv ≫ D.P.unit ▷ D.Q.obj) ⊗≫
          D.Q.obj ◁ (act D.P D.R ▷ D.Q.obj) ⊗≫
          d.adjoint D.Q.unit ▷ ((D.T ⊗ D.P.obj) ⊗ D.Q.obj) ⊗≫ 𝟙 (D.T ⊗ (D.P.obj ⊗ D.Q.obj)) := by
        rw [D.adjX_unitP]
    _ = 𝟙 D.In ⊗≫ D.P.obj ◁ (d.adjoint D.Q.mul ▷ D.T) ⊗≫ D.P.obj ◁ D.Q.obj ◁ D.S.map ⊗≫
          D.X ▷ (D.T ⊗ D.Q.obj) ⊗≫ (D.Q.obj ⊗ D.P.obj) ◁ D.T ◁ lact D.e D.Q.obj ⊗≫
          D.Q.obj ◁ ((D.P.obj ◁ ((ρ_ D.T).inv ≫ D.T ◁ D.P.unit) ≫ act D.P D.R) ▷ D.Q.obj) ⊗≫
          d.adjoint D.Q.unit ▷ ((D.T ⊗ D.P.obj) ⊗ D.Q.obj) ⊗≫ 𝟙 (D.T ⊗ (D.P.obj ⊗ D.Q.obj)) := by
        monoidal
    _ = 𝟙 D.In ⊗≫ D.P.obj ◁ (d.adjoint D.Q.mul ▷ D.T) ⊗≫ D.P.obj ◁ D.Q.obj ◁ D.S.map ⊗≫
          D.X ▷ (D.T ⊗ D.Q.obj) ⊗≫ (D.Q.obj ⊗ D.P.obj) ◁ D.T ◁ lact D.e D.Q.obj ⊗≫
          D.Q.obj ◁ (D.R.map ▷ D.Q.obj) ⊗≫
          d.adjoint D.Q.unit ▷ ((D.T ⊗ D.P.obj) ⊗ D.Q.obj) ⊗≫ 𝟙 (D.T ⊗ (D.P.obj ⊗ D.Q.obj)) := by
        rw [act_unitRight]
    _ = 𝟙 D.In ⊗≫ D.P.obj ◁ (d.adjoint D.Q.mul ▷ D.T) ⊗≫ D.P.obj ◁ D.Q.obj ◁ D.S.map ⊗≫
          D.X ▷ (D.T ⊗ D.Q.obj) ⊗≫
          (D.Q.obj ◁ ((D.P.obj ⊗ D.T) ◁ lact D.e D.Q.obj ⊗≫ D.R.map ▷ D.Q.obj) ≫
            d.adjoint D.Q.unit ▷ ((D.T ⊗ D.P.obj) ⊗ D.Q.obj)) ⊗≫ 𝟙 (D.T ⊗ (D.P.obj ⊗ D.Q.obj)) := by
        monoidal
    _ = 𝟙 D.In ⊗≫ D.P.obj ◁ (d.adjoint D.Q.mul ▷ D.T) ⊗≫ D.P.obj ◁ D.Q.obj ◁ D.S.map ⊗≫
          D.X ▷ (D.T ⊗ D.Q.obj) ⊗≫
          (d.adjoint D.Q.unit ▷ ((D.P.obj ⊗ D.T) ⊗ D.Q.obj) ≫
            𝟙_ C ◁ ((D.P.obj ⊗ D.T) ◁ lact D.e D.Q.obj ⊗≫ D.R.map ▷ D.Q.obj)) ⊗≫
          𝟙 (D.T ⊗ (D.P.obj ⊗ D.Q.obj)) := by
        rw [whisker_exchange]
    _ = 𝟙 D.In ⊗≫ D.P.obj ◁ (d.adjoint D.Q.mul ▷ D.T) ⊗≫ D.P.obj ◁ D.Q.obj ◁ D.S.map ⊗≫
          (D.X ≫ (d.adjoint D.Q.unit ▷ D.P.obj) ≫ (λ_ D.P.obj).hom) ▷ (D.T ⊗ D.Q.obj) ⊗≫
          (D.P.obj ⊗ D.T) ◁ lact D.e D.Q.obj ⊗≫ D.R.map ▷ D.Q.obj ⊗≫ 𝟙 (D.T ⊗ (D.P.obj ⊗ D.Q.obj)) := by
        monoidal
    _ = 𝟙 D.In ⊗≫ D.P.obj ◁ (d.adjoint D.Q.mul ▷ D.T) ⊗≫ D.P.obj ◁ D.Q.obj ◁ D.S.map ⊗≫
          ((D.P.obj ◁ d.adjoint D.Q.unit) ≫ (ρ_ D.P.obj).hom ≫ lact D.e D.P.obj) ▷ (D.T ⊗ D.Q.obj) ⊗≫
          (D.P.obj ⊗ D.T) ◁ lact D.e D.Q.obj ⊗≫ D.R.map ▷ D.Q.obj ⊗≫ 𝟙 (D.T ⊗ (D.P.obj ⊗ D.Q.obj)) := by
        rw [D.X_counitQ]
    _ = 𝟙 D.In ⊗≫ D.P.obj ◁ (d.adjoint D.Q.mul ▷ D.T) ⊗≫
          D.P.obj ◁ (D.Q.obj ◁ D.S.map ≫ d.adjoint D.Q.unit ▷ (D.T ⊗ D.Q.obj)) ⊗≫
          lact D.e D.P.obj ▷ (D.T ⊗ D.Q.obj) ⊗≫ (D.P.obj ⊗ D.T) ◁ lact D.e D.Q.obj ⊗≫ D.R.map ▷ D.Q.obj ⊗≫
          𝟙 (D.T ⊗ (D.P.obj ⊗ D.Q.obj)) := by
        monoidal
    _ = 𝟙 D.In ⊗≫ D.P.obj ◁ (d.adjoint D.Q.mul ▷ D.T) ⊗≫
          D.P.obj ◁ (d.adjoint D.Q.unit ▷ (D.Q.obj ⊗ D.T) ≫ 𝟙_ C ◁ D.S.map) ⊗≫
          lact D.e D.P.obj ▷ (D.T ⊗ D.Q.obj) ⊗≫ (D.P.obj ⊗ D.T) ◁ lact D.e D.Q.obj ⊗≫ D.R.map ▷ D.Q.obj ⊗≫
          𝟙 (D.T ⊗ (D.P.obj ⊗ D.Q.obj)) := by
        rw [whisker_exchange]
    _ = 𝟙 D.In ⊗≫ D.P.obj ◁ ((d.adjoint D.Q.mul ≫ d.adjoint D.Q.unit ▷ D.Q.obj) ▷ D.T) ⊗≫ D.P.obj ◁ D.S.map ⊗≫
          lact D.e D.P.obj ▷ (D.T ⊗ D.Q.obj) ⊗≫ (D.P.obj ⊗ D.T) ◁ lact D.e D.Q.obj ⊗≫ D.R.map ▷ D.Q.obj ⊗≫
          𝟙 (D.T ⊗ (D.P.obj ⊗ D.Q.obj)) := by
        monoidal
    _ = 𝟙 D.In ⊗≫ D.P.obj ◁ D.S.map ⊗≫
          (lact D.e D.P.obj ▷ (D.T ⊗ D.Q.obj) ⊗≫ (D.P.obj ⊗ D.T) ◁ lact D.e D.Q.obj) ⊗≫ D.R.map ▷ D.Q.obj ⊗≫
          𝟙 (D.T ⊗ (D.P.obj ⊗ D.Q.obj)) := by
        rw [comul_counit_left' D.Q]
        monoidal
    _ = 𝟙 D.In ⊗≫ D.P.obj ◁ D.S.map ⊗≫
          (D.cut (D.P.obj ⊗ (D.T ⊗ D.Q.obj)) ⊗≫ 𝟙 ((D.P.obj ⊗ D.T) ⊗ D.Q.obj)) ⊗≫ D.R.map ▷ D.Q.obj ⊗≫
          𝟙 (D.T ⊗ (D.P.obj ⊗ D.Q.obj)) := by
        rw [lact_ract_split]
    _ = ((𝟙 D.In ⊗≫ D.P.obj ◁ D.S.map) ≫ D.cut (D.P.obj ⊗ (D.T ⊗ D.Q.obj))) ≫
          (𝟙 (D.P.obj ⊗ (D.T ⊗ D.Q.obj)) ⊗≫ D.R.map ▷ D.Q.obj ⊗≫ 𝟙 (D.T ⊗ (D.P.obj ⊗ D.Q.obj))) := by
        monoidal
    _ = D.cut D.In ≫ D.pass := by
        rw [← D.cut_natural]
        unfold pass Passage.tensorLeft
        simp only [Category.assoc]
        congr 1
        monoidal

/-- **`Ω E_5 = E'_5 (X ⊗ 1)`**, cut by `e`: the units pass `X^*` by its unit flips. -/
theorem insert_omega : D.insert ≫ D.omega =
    (D.X ▷ D.T) ≫ ract D.e ((D.Q.obj ⊗ D.P.obj) ⊗ D.T) ≫ D.mirror.insert := by
  calc D.insert ≫ D.omega
      = 𝟙 D.In ⊗≫ (((D.P.obj ⊗ D.Q.obj) ⊗ D.T) ◁ ((λ_ (𝟙_ C)).inv ≫ (D.Q.unit ⊗ₘ D.P.unit)) ≫
          (D.X ▷ D.T) ▷ (D.Q.obj ⊗ D.P.obj)) ⊗≫ (D.Q.obj ⊗ D.P.obj) ◁ D.T ◁ d.adjoint D.X ⊗≫
          𝟙 D.mirror.Y := by
        unfold insert omega
        rw [MonoidalCategory.tensorHom_def D.X]
        monoidal
    _ = 𝟙 D.In ⊗≫ ((D.X ▷ D.T) ▷ 𝟙_ C ≫
          ((D.Q.obj ⊗ D.P.obj) ⊗ D.T) ◁ ((λ_ (𝟙_ C)).inv ≫ (D.Q.unit ⊗ₘ D.P.unit))) ⊗≫
          (D.Q.obj ⊗ D.P.obj) ◁ D.T ◁ d.adjoint D.X ⊗≫ 𝟙 D.mirror.Y := by
        rw [whisker_exchange]
    _ = 𝟙 D.In ⊗≫ D.X ▷ D.T ⊗≫
          ((D.Q.obj ⊗ D.P.obj) ⊗ D.T) ◁ ((λ_ (𝟙_ C)).inv ≫ (D.Q.unit ⊗ₘ D.P.unit) ≫ d.adjoint D.X) ⊗≫
          𝟙 D.mirror.Y := by
        monoidal
    _ = 𝟙 D.In ⊗≫ D.X ▷ D.T ⊗≫
          ((D.Q.obj ⊗ D.P.obj) ⊗ D.T) ◁ (D.e ≫ D.Q.unit ≫ (λ_ D.Q.obj).inv ≫ (D.P.unit ▷ D.Q.obj)) ⊗≫
          𝟙 D.mirror.Y := by
        rw [units_adjX]
    _ = (D.X ▷ D.T) ≫ ract D.e ((D.Q.obj ⊗ D.P.obj) ⊗ D.T) ≫ D.mirror.insert := by
        unfold insert ract
        rw [tensorHom_def']
        monoidal

/-- **`F'_5 Ω = (1 ⊗ X^*) F_5`**, cut by `e`: the counits pass `X` by its counit flips. -/
theorem omega_contractL : D.omega ≫ D.mirror.contractL =
    D.contractL ≫ (D.T ◁ d.adjoint D.X) ≫ lact D.e (D.T ⊗ (D.P.obj ⊗ D.Q.obj)) := by
  have hlu : ∀ Z : C, (D.e ▷ Z) ≫ (λ_ Z).hom = (λ_ Z).hom ≫ lact D.e Z := fun Z => by
    unfold lact; simp
  calc D.omega ≫ D.mirror.contractL
      = ((D.X ≫ (d.adjoint D.Q.unit ⊗ₘ d.adjoint D.P.unit) ≫ (λ_ (𝟙_ C)).hom) ▷
          (D.T ⊗ (D.Q.obj ⊗ D.P.obj))) ≫ (λ_ _).hom ≫ (D.T ◁ d.adjoint D.X) := by
        unfold omega contractL
        rw [MonoidalCategory.tensorHom_def D.X, Category.assoc, whisker_exchange_assoc, leftUnitor_naturality,
          ← comp_whiskerRight_assoc]
    _ = (((d.adjoint D.P.unit ⊗ₘ d.adjoint D.Q.unit) ≫ (λ_ (𝟙_ C)).hom) ▷ (D.T ⊗ (D.Q.obj ⊗ D.P.obj))) ≫
          ((D.e ▷ (D.T ⊗ (D.Q.obj ⊗ D.P.obj))) ≫ (λ_ _).hom) ≫ (D.T ◁ d.adjoint D.X) := by
        rw [D.X_counits, comp_whiskerRight_assoc, Category.assoc]
    _ = D.contractL ≫ (D.T ◁ d.adjoint D.X) ≫ lact D.e (D.T ⊗ (D.P.obj ⊗ D.Q.obj)) := by
        rw [hlu, Category.assoc, lact_natural]
        unfold contractL
        simp only [Category.assoc]

/-- **The five-rail relation** (in the proof of Lemma 15.16) on the rails cut by `e`:
`(1 ⊗ X)(R ⊗ 1)(1 ⊗ S) = (S ⊗ 1)(1 ⊗ R)(X ⊗ 1)` on `e ((P ⊗ Q) ⊗ T) e`. The commutation of the rail with the
conjugated mirror rail is needed only when the nested cups do not vanish. -/
theorem relation (powers : D.nested ≠ 0 → D.rail ≫ D.cross5 = D.cross5 ≫ D.rail) :
    D.cut D.In ≫ D.pass ≫ (D.T ◁ D.X) = D.cut D.In ≫ (D.X ▷ D.T) ≫ D.mirror.pass := by
  by_cases h0 : D.nested = 0
  · have hz : D.cut D.In = 0 := by
      unfold cut
      rw [lact_tensor, D.lact_eq_zero_of_nested h0]
      simp
    rw [hz]
    simp
  · have ex := D.exchange (powers h0)
    have m := D.mirror.extract
    rw [← D.adjoint_omega] at m
    change D.mirror.insert ≫ D.mirror.rail ≫ d.adjoint D.omega ≫ D.rail ≫ D.contractL =
      D.cut D.mirror.In ≫ D.mirror.pass at m
    have t1 : lact D.e (D.T ⊗ (D.P.obj ⊗ D.Q.obj)) ≫ (D.T ◁ D.X) =
        (D.T ◁ D.X) ≫ lact D.e (D.T ⊗ (D.Q.obj ⊗ D.P.obj)) := lact_natural _ _
    have t2 : (D.T ◁ d.adjoint D.X) ≫ (D.T ◁ D.X) = ract D.e (D.T ⊗ (D.Q.obj ⊗ D.P.obj)) := by
      rw [← MonoidalCategory.whiskerLeft_comp, D.X_coiso, D.e_QP, ← ract_tensor]
    have t3 : D.mirror.pass ≫ ract D.e (D.T ⊗ (D.Q.obj ⊗ D.P.obj)) ≫ lact D.e (D.T ⊗ (D.Q.obj ⊗ D.P.obj)) =
        D.cut D.mirror.In ≫ D.mirror.pass := by
      rw [← lact_ract]
      exact (D.cut_natural _).symm
    calc D.cut D.In ≫ D.pass ≫ (D.T ◁ D.X)
        = (D.insert ≫ (D.rail ≫ D.omega ≫ D.mirror.rail) ≫ D.mirror.contractL) ≫ (D.T ◁ D.X) := by
          rw [← Category.assoc, ← D.extract]
          simp only [Category.assoc]
      _ = ((D.insert ≫ D.omega) ≫ D.mirror.rail ≫ d.adjoint D.omega ≫ D.rail ≫
            (D.omega ≫ D.mirror.contractL)) ≫ (D.T ◁ D.X) := by
          rw [ex]
          simp only [Category.assoc]
      _ = (D.X ▷ D.T) ≫ ract D.e ((D.Q.obj ⊗ D.P.obj) ⊗ D.T) ≫
            (D.mirror.insert ≫ D.mirror.rail ≫ d.adjoint D.omega ≫ D.rail ≫ D.contractL) ≫
            (D.T ◁ d.adjoint D.X) ≫ (D.T ◁ D.X) ≫ lact D.e (D.T ⊗ (D.Q.obj ⊗ D.P.obj)) := by
          rw [insert_omega, omega_contractL]
          simp only [Category.assoc]
          rw [t1]
      _ = (D.X ▷ D.T) ≫ (ract D.e D.mirror.In ≫ D.cut D.mirror.In) ≫ D.cut D.mirror.In ≫ D.mirror.pass := by
          rw [m, reassoc_of% t2]
          simp only [Category.assoc]
          rw [t3]
      _ = D.cut D.In ≫ (D.X ▷ D.T) ≫ D.mirror.pass := by
          rw [ract_cut, reassoc_of% D.cut_idem, ← cut_natural_assoc]

end SymPlGH.Evaluation.Odd.Chains.FiveRail.Data
