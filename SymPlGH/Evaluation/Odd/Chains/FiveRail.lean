module

public import SymPlGH.Evaluation.Odd.Chains.FiveRailControl

/-!
# The five-rail relation of the joint crossing (in the proof of Lemma 15.16)

See the proof of Lemma 15.16: on `P_e Q_e Z Q_e P_e` and `Q_e P_e Z P_e Q_e` the maps `A_5 := I L_s I`,
`A'_5 := I L_r I` fix the nested cups `w_5`, `w'_5` around `xi`, with `Omega := C_0 I_Z C_0^*`, `Omega w_5 = w'_5` and
`w_5 ≠ 0`; the map `X := A_5 Omega^* A'_5 Omega A_5` and its powers are actual opened maps at a fixed boundary, so
they lie on finitely many rays; hence `X` is a projection and `A_5` and `Omega^* A'_5 Omega` commute (as in the proof
of Theorem 15.11).

The data (`Data`): two special dagger Frobenius algebras `P`, `Q` with unitary passages `R`, `S` through a carrier
`T`, natural for products and units, a state `ξ` of `T` transparent for both with a left inverse, a central projection
`e` of the unit commuting with `P` and `Q`, and a partial isometry `X : P ⊗ Q → Q ⊗ P` (the corner crossing) with
initial and final projections the actions of `e`, its unit flips and its nested cups, all cut by `e`. The rails are
kept uncut: the cut by `e` is carried by `X`, so that `Ω = X ⊗ 1_T ⊗ X^*` is a partial isometry whose initial and
final projections are the two-sided actions of `e` (`omega_iso`, `omega_coiso`).

* `Data.rail`: `A_5 = 1 ⊗ L_S ⊗ 1` on `Y = (P ⊗ Q) ⊗ (T ⊗ (Q ⊗ P))`, an orthogonal projection (`rail_idem`,
  `rail_adjoint`);
* `Data.mirror`: the data with `P`, `Q`, `R`, `S` exchanged and `X^*` in place of `X`; its rail is `A'_5`;
* `Data.cross5`: `Ω^* A'_5 Ω`, an orthogonal projection (`cross5_idem`, `cross5_adjoint`);
* `Data.nested`: the nested cups around `ξ` cut by `e`, fixed by both projections (`nested_rail`, `nested_cross5`);
* `Data.lact_eq_zero_of_nested`: if the nested cups vanish, then `e (P ⊗ Q) = 0`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains.FiveRail

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.LiftDagger

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- **The data of the five-rail relation** (in the proof of Lemma 15.16). -/
structure Data (d : MonoidalDagger C) where
  P : FrobeniusAlgebra d
  Q : FrobeniusAlgebra d
  T : C
  R : Passage d P.obj T
  S : Passage d Q.obj T
  R_mul : R.MulNatural P
  R_unit : R.UnitFlip P
  S_mul : S.MulNatural Q
  S_unit : S.UnitFlip Q
  /-- The transparent state of the carrier. -/
  ξ : 𝟙_ C ⟶ T
  /-- Its left inverse. -/
  ξ' : T ⟶ 𝟙_ C
  R_ξ : R.Transparent ξ
  S_ξ : S.Transparent ξ
  retract : ξ ≫ ξ' = 𝟙 _
  /-- The central projection of the corner. -/
  e : 𝟙_ C ⟶ 𝟙_ C
  e_idem : e ≫ e = e
  e_adjoint : d.adjoint e = e
  e_P : lact e P.obj = ract e P.obj
  e_Q : lact e Q.obj = ract e Q.obj
  /-- The corner crossing. -/
  X : P.obj ⊗ Q.obj ⟶ Q.obj ⊗ P.obj
  X_iso : X ≫ d.adjoint X = lact e (P.obj ⊗ Q.obj)
  X_coiso : d.adjoint X ≫ X = lact e (Q.obj ⊗ P.obj)
  lact_X : lact e (P.obj ⊗ Q.obj) ≫ X = X
  X_unitP : (λ_ Q.obj).inv ≫ (P.unit ▷ Q.obj) ≫ X = lact e Q.obj ≫ (ρ_ Q.obj).inv ≫ (Q.obj ◁ P.unit)
  X_unitQ : (ρ_ P.obj).inv ≫ (P.obj ◁ Q.unit) ≫ X = lact e P.obj ≫ (λ_ P.obj).inv ≫ (Q.unit ▷ P.obj)
  X_nest : nestCup (P.unit ≫ d.adjoint P.mul) (Q.unit ≫ d.adjoint Q.mul) ≫ (X ⊗ₘ d.adjoint X) =
    e ≫ nestCup (Q.unit ≫ d.adjoint Q.mul) (P.unit ≫ d.adjoint P.mul)

namespace Data

variable {d : MonoidalDagger C} (D : Data d)

/-! ### The cut by `e` -/

/-- The projection `e` acts equally on the left and the right of `P ⊗ Q`. -/
theorem e_PQ : lact D.e (D.P.obj ⊗ D.Q.obj) = ract D.e (D.P.obj ⊗ D.Q.obj) := by
  rw [lact_tensor, D.e_P, ← whiskerLeft_lact, D.e_Q, ← ract_tensor]

/-- The projection `e` acts equally on the left and the right of `Q ⊗ P`. -/
theorem e_QP : lact D.e (D.Q.obj ⊗ D.P.obj) = ract D.e (D.Q.obj ⊗ D.P.obj) := by
  rw [lact_tensor, D.e_Q, ← whiskerLeft_lact, D.e_P, ← ract_tensor]

/-- The crossing `X` is fixed by the left action of `e` on its target. -/
theorem X_lact : D.X ≫ lact D.e (D.Q.obj ⊗ D.P.obj) = D.X := by
  rw [← lact_natural, D.lact_X]

/-- The adjoint crossing absorbs the left action of `e` on its source. -/
theorem lact_adjX : lact D.e (D.Q.obj ⊗ D.P.obj) ≫ d.adjoint D.X = d.adjoint D.X := by
  have h := congrArg d.adjoint D.X_lact
  rwa [adjoint_comp', CornerCross.adjoint_lact D.e D.e_adjoint] at h

/-- The unit flip of `Q` through `X^*`, cut by `e`. -/
theorem adjX_unitQ :
    (λ_ D.P.obj).inv ≫ (D.Q.unit ▷ D.P.obj) ≫ d.adjoint D.X =
      lact D.e D.P.obj ≫ (ρ_ D.P.obj).inv ≫ (D.P.obj ◁ D.Q.unit) := by
  have nat1 : ((λ_ D.P.obj).inv ≫ (D.Q.unit ▷ D.P.obj)) ≫ lact D.e (D.Q.obj ⊗ D.P.obj) =
      lact D.e D.P.obj ≫ (λ_ D.P.obj).inv ≫ (D.Q.unit ▷ D.P.obj) := (lact_natural _ _).symm
  have nat2 : ((ρ_ D.P.obj).inv ≫ (D.P.obj ◁ D.Q.unit)) ≫ lact D.e (D.P.obj ⊗ D.Q.obj) =
      lact D.e D.P.obj ≫ (ρ_ D.P.obj).inv ≫ (D.P.obj ◁ D.Q.unit) := (lact_natural _ _).symm
  calc (λ_ D.P.obj).inv ≫ (D.Q.unit ▷ D.P.obj) ≫ d.adjoint D.X
      = (((λ_ D.P.obj).inv ≫ (D.Q.unit ▷ D.P.obj)) ≫ lact D.e (D.Q.obj ⊗ D.P.obj)) ≫ d.adjoint D.X := by
        rw [Category.assoc, Category.assoc, lact_adjX]
    _ = ((ρ_ D.P.obj).inv ≫ (D.P.obj ◁ D.Q.unit) ≫ D.X) ≫ d.adjoint D.X := by
        rw [nat1, ← D.X_unitQ]
    _ = lact D.e D.P.obj ≫ (ρ_ D.P.obj).inv ≫ (D.P.obj ◁ D.Q.unit) := by
        rw [Category.assoc, Category.assoc, D.X_iso, ← Category.assoc, nat2]

/-- The unit flip of `P` through `X^*`, cut by `e`. -/
theorem adjX_unitP :
    (ρ_ D.Q.obj).inv ≫ (D.Q.obj ◁ D.P.unit) ≫ d.adjoint D.X =
      lact D.e D.Q.obj ≫ (λ_ D.Q.obj).inv ≫ (D.P.unit ▷ D.Q.obj) := by
  have nat1 : ((ρ_ D.Q.obj).inv ≫ (D.Q.obj ◁ D.P.unit)) ≫ lact D.e (D.Q.obj ⊗ D.P.obj) =
      lact D.e D.Q.obj ≫ (ρ_ D.Q.obj).inv ≫ (D.Q.obj ◁ D.P.unit) := (lact_natural _ _).symm
  have nat2 : ((λ_ D.Q.obj).inv ≫ (D.P.unit ▷ D.Q.obj)) ≫ lact D.e (D.P.obj ⊗ D.Q.obj) =
      lact D.e D.Q.obj ≫ (λ_ D.Q.obj).inv ≫ (D.P.unit ▷ D.Q.obj) := (lact_natural _ _).symm
  calc (ρ_ D.Q.obj).inv ≫ (D.Q.obj ◁ D.P.unit) ≫ d.adjoint D.X
      = (((ρ_ D.Q.obj).inv ≫ (D.Q.obj ◁ D.P.unit)) ≫ lact D.e (D.Q.obj ⊗ D.P.obj)) ≫ d.adjoint D.X := by
        rw [Category.assoc, Category.assoc, lact_adjX]
    _ = ((λ_ D.Q.obj).inv ≫ (D.P.unit ▷ D.Q.obj) ≫ D.X) ≫ d.adjoint D.X := by
        rw [nat1, ← D.X_unitP]
    _ = lact D.e D.Q.obj ≫ (λ_ D.Q.obj).inv ≫ (D.P.unit ▷ D.Q.obj) := by
        rw [Category.assoc, Category.assoc, D.X_iso, ← Category.assoc, nat2]

/-- The cut of a state of `(Q ⊗ P) ⊗ (P ⊗ Q)` by the action of `e` on `Q ⊗ P` is `e` times the state. -/
theorem state_lact_left {Z : C} (f : 𝟙_ C ⟶ (D.Q.obj ⊗ D.P.obj) ⊗ Z) :
    f ≫ (lact D.e (D.Q.obj ⊗ D.P.obj) ▷ Z) = D.e ≫ f := by
  rw [← lact_tensor, CornerCross.state_lact]

/-- The nested cups through `X^* ⊗ X` are the reversed nested cups cut by `e`. -/
theorem adjX_nest : nestCup (D.Q.unit ≫ d.adjoint D.Q.mul) (D.P.unit ≫ d.adjoint D.P.mul) ≫
      (d.adjoint D.X ⊗ₘ d.adjoint (d.adjoint D.X)) =
    D.e ≫ nestCup (D.P.unit ≫ d.adjoint D.P.mul) (D.Q.unit ≫ d.adjoint D.Q.mul) := by
  rw [adjoint_adjoint']
  have cut : nestCup (D.Q.unit ≫ d.adjoint D.Q.mul) (D.P.unit ≫ d.adjoint D.P.mul) ≫
      (d.adjoint D.X ⊗ₘ D.X) = D.e ≫ nestCup (D.Q.unit ≫ d.adjoint D.Q.mul) (D.P.unit ≫ d.adjoint D.P.mul) ≫
      (d.adjoint D.X ⊗ₘ D.X) := by
    calc nestCup (D.Q.unit ≫ d.adjoint D.Q.mul) (D.P.unit ≫ d.adjoint D.P.mul) ≫ (d.adjoint D.X ⊗ₘ D.X)
        = nestCup (D.Q.unit ≫ d.adjoint D.Q.mul) (D.P.unit ≫ d.adjoint D.P.mul) ≫
            ((lact D.e (D.Q.obj ⊗ D.P.obj) ≫ d.adjoint D.X) ⊗ₘ D.X) := by rw [lact_adjX]
      _ = (nestCup (D.Q.unit ≫ d.adjoint D.Q.mul) (D.P.unit ≫ d.adjoint D.P.mul) ≫
            (lact D.e (D.Q.obj ⊗ D.P.obj) ▷ (D.P.obj ⊗ D.Q.obj))) ≫ (d.adjoint D.X ⊗ₘ D.X) := by
          rw [Category.assoc, whiskerRight_comp_tensorHom]
      _ = _ := by rw [state_lact_left, Category.assoc]
  have whole : nestCup (D.P.unit ≫ d.adjoint D.P.mul) (D.Q.unit ≫ d.adjoint D.Q.mul) ≫
      ((D.X ⊗ₘ d.adjoint D.X) ≫ (d.adjoint D.X ⊗ₘ D.X)) =
      D.e ≫ nestCup (D.P.unit ≫ d.adjoint D.P.mul) (D.Q.unit ≫ d.adjoint D.Q.mul) := by
    rw [tensorHom_comp_tensorHom, D.X_iso, D.X_coiso, CornerCross.lact_tensorHom D.e D.e_idem D.e_PQ,
      CornerCross.state_lact]
  calc nestCup (D.Q.unit ≫ d.adjoint D.Q.mul) (D.P.unit ≫ d.adjoint D.P.mul) ≫ (d.adjoint D.X ⊗ₘ D.X)
      = D.e ≫ (nestCup (D.Q.unit ≫ d.adjoint D.Q.mul) (D.P.unit ≫ d.adjoint D.P.mul) ≫
          (d.adjoint D.X ⊗ₘ D.X)) := cut
    _ = (D.e ≫ nestCup (D.Q.unit ≫ d.adjoint D.Q.mul) (D.P.unit ≫ d.adjoint D.P.mul)) ≫
          (d.adjoint D.X ⊗ₘ D.X) := by rw [Category.assoc]
    _ = D.e ≫ nestCup (D.P.unit ≫ d.adjoint D.P.mul) (D.Q.unit ≫ d.adjoint D.Q.mul) := by
        rw [← D.X_nest, Category.assoc, whole]

/-- **The mirrored data**: `P`, `Q`, `R`, `S` exchanged and `X^*` in place of `X`. -/
abbrev mirror : Data d where
  P := D.Q
  Q := D.P
  T := D.T
  R := D.S
  S := D.R
  R_mul := D.S_mul
  R_unit := D.S_unit
  S_mul := D.R_mul
  S_unit := D.R_unit
  ξ := D.ξ
  ξ' := D.ξ'
  R_ξ := D.S_ξ
  S_ξ := D.R_ξ
  retract := D.retract
  e := D.e
  e_idem := D.e_idem
  e_adjoint := D.e_adjoint
  e_P := D.e_Q
  e_Q := D.e_P
  X := d.adjoint D.X
  X_iso := by rw [adjoint_adjoint']; exact D.X_coiso
  X_coiso := by rw [adjoint_adjoint']; exact D.X_iso
  lact_X := D.lact_adjX
  X_unitP := D.adjX_unitQ
  X_unitQ := D.adjX_unitP
  X_nest := D.adjX_nest

/-! ### The rails, the crossing and the cut on the boundary -/

/-- The five-rail boundary `(P ⊗ Q) ⊗ (T ⊗ (Q ⊗ P))`. -/
abbrev Y : C := (D.P.obj ⊗ D.Q.obj) ⊗ (D.T ⊗ (D.Q.obj ⊗ D.P.obj))

/-- The reassociation of the boundary around the middle rails `Q ⊗ (T ⊗ Q)`. -/
def beta : D.Y ⟶ D.P.obj ⊗ ((D.Q.obj ⊗ (D.T ⊗ D.Q.obj)) ⊗ D.P.obj) :=
  (α_ D.P.obj D.Q.obj (D.T ⊗ (D.Q.obj ⊗ D.P.obj))).hom ≫
    (D.P.obj ◁ (D.Q.obj ◁ (α_ D.T D.Q.obj D.P.obj).inv)) ≫ (D.P.obj ◁ (α_ D.Q.obj (D.T ⊗ D.Q.obj) D.P.obj).inv)

/-- The comparison `beta` is an isometry. -/
theorem beta_iso : D.beta ≫ d.adjoint D.beta = 𝟙 _ := by
  unfold beta
  simp only [adjoint_comp', adjoint_whiskerLeft', adjoint_associator_hom, adjoint_associator_inv,
    Category.assoc]
  simp

/-- The comparison `beta` is a coisometry. -/
theorem beta_coiso : d.adjoint D.beta ≫ D.beta = 𝟙 _ := by
  unfold beta
  simp only [adjoint_comp', adjoint_whiskerLeft', adjoint_associator_hom, adjoint_associator_inv,
    Category.assoc]
  simp

/-- **The rail** `A_5 = 1_P ⊗ L_S ⊗ 1_P` on the boundary. -/
def rail : D.Y ⟶ D.Y := D.beta ≫ (D.P.obj ◁ (control D.Q D.S ▷ D.P.obj)) ≫ d.adjoint D.beta

/-- The rail projection is idempotent. -/
theorem rail_idem : D.rail ≫ D.rail = D.rail := by
  unfold rail
  simp only [Category.assoc]
  rw [reassoc_of% D.beta_coiso, ← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.comp_whiskerRight,
    control_idem _ _ D.S_mul]

/-- The rail projection is self-adjoint in a positive dagger category. -/
theorem rail_adjoint (pos : ∀ {X Y : C} (f : X ⟶ Y), f ≫ d.adjoint f = 0 → f = 0) :
    d.adjoint D.rail = D.rail := by
  unfold rail
  rw [adjoint_comp', adjoint_comp', adjoint_adjoint', adjoint_whiskerLeft', adjoint_whiskerRight',
    control_adjoint _ _ pos D.S_mul, Category.assoc]

/-- The two-sided cut by `e`. -/
def cut (Z : C) : Z ⟶ Z := lact D.e Z ≫ ract D.e Z

/-- The cut is natural. -/
theorem cut_natural {Z Z' : C} (f : Z ⟶ Z') : D.cut Z ≫ f = f ≫ D.cut Z' := by
  unfold cut
  rw [Category.assoc, ract_natural, ← Category.assoc, lact_natural, Category.assoc]

/-- The cut is natural, in composite form. -/
theorem cut_natural_assoc {Z Z' W : C} (f : Z ⟶ Z') (g : Z' ⟶ W) : D.cut Z ≫ f ≫ g = f ≫ D.cut Z' ≫ g := by
  rw [← Category.assoc, cut_natural, Category.assoc]

/-- **The crossing** `Ω = X ⊗ 1_T ⊗ X^*` from the boundary to the mirrored boundary. -/
def omega : D.Y ⟶ D.mirror.Y := D.X ⊗ₘ (D.T ◁ d.adjoint D.X)

/-- The initial projection of `Ω` is the two-sided cut. -/
theorem omega_iso : D.omega ≫ d.adjoint D.omega = D.cut D.Y := by
  unfold omega cut
  rw [ReadWords.adjoint_tensorHom', adjoint_whiskerLeft', adjoint_adjoint', tensorHom_comp_tensorHom, D.X_iso,
    ← MonoidalCategory.whiskerLeft_comp, D.X_coiso, MonoidalCategory.tensorHom_def, ← lact_tensor, D.e_QP, ← ract_tensor,
    ← ract_tensor]

/-- The final projection of `Ω` is the two-sided cut. -/
theorem omega_coiso : d.adjoint D.omega ≫ D.omega = D.cut D.mirror.Y := by
  unfold omega cut
  rw [ReadWords.adjoint_tensorHom', adjoint_whiskerLeft', adjoint_adjoint', tensorHom_comp_tensorHom,
    D.X_coiso, ← MonoidalCategory.whiskerLeft_comp, D.X_iso, MonoidalCategory.tensorHom_def, ← lact_tensor, D.e_PQ,
    ← ract_tensor, ← ract_tensor]

/-- `Ω` is a partial isometry. -/
theorem omega_partial : D.omega ≫ d.adjoint D.omega ≫ D.omega = D.omega := by
  unfold omega
  rw [ReadWords.adjoint_tensorHom', adjoint_whiskerLeft', adjoint_adjoint', tensorHom_comp_tensorHom,
    tensorHom_comp_tensorHom]
  simp only [← MonoidalCategory.whiskerLeft_comp]
  rw [reassoc_of% D.X_iso, D.lact_X, reassoc_of% D.X_coiso, D.lact_adjX]

/-- The cut fixes `omega` on its source. -/
theorem cut_omega : D.cut D.Y ≫ D.omega = D.omega := by
  rw [← omega_iso, Category.assoc, omega_partial]

/-- The cut fixes `omega` on its target. -/
theorem omega_cut : D.omega ≫ D.cut D.mirror.Y = D.omega := by
  rw [← cut_natural, cut_omega]

/-- **The conjugated mirror rail** `Ω^* A'_5 Ω`. -/
def cross5 : D.Y ⟶ D.Y := D.omega ≫ D.mirror.rail ≫ d.adjoint D.omega

/-- The five-rail crossing projection is idempotent. -/
theorem cross5_idem : D.cross5 ≫ D.cross5 = D.cross5 := by
  unfold cross5
  simp only [Category.assoc]
  rw [reassoc_of% D.omega_coiso, ← D.cut_natural_assoc, ← Category.assoc D.omega, omega_cut,
    reassoc_of% D.mirror.rail_idem]

/-- The five-rail crossing projection is self-adjoint in a positive dagger category. -/
theorem cross5_adjoint (pos : ∀ {X Y : C} (f : X ⟶ Y), f ≫ d.adjoint f = 0 → f = 0) :
    d.adjoint D.cross5 = D.cross5 := by
  unfold cross5
  rw [adjoint_comp', adjoint_comp', adjoint_adjoint', D.mirror.rail_adjoint pos, Category.assoc]

/-! ### The nested cups around the transparent state -/

/-- The insertion of the transparent state on the left. -/
def insXi (Z : C) : Z ⟶ D.T ⊗ Z := (λ_ Z).inv ≫ (D.ξ ▷ Z)

/-- Inserting `ξ` is natural. -/
theorem insXi_natural {Z Z' : C} (f : Z ⟶ Z') : D.insXi Z ≫ (D.T ◁ f) = f ≫ D.insXi Z' := by
  unfold insXi
  rw [Category.assoc, ← whisker_exchange, ← Category.assoc, ← leftUnitor_inv_naturality, Category.assoc]

/-- Inserting `ξ` followed by `ξ'` is the identity. -/
theorem insXi_retract (Z : C) : D.insXi Z ≫ (D.ξ' ▷ Z) ≫ (λ_ Z).hom = 𝟙 Z := by
  unfold insXi
  rw [Category.assoc, ← comp_whiskerRight_assoc, D.retract, id_whiskerRight, Category.id_comp,
    Iso.inv_hom_id]

/-- The nested cups of `P` and `Q` around the transparent state. -/
def nested0 : 𝟙_ C ⟶ D.Y :=
  nestCup (D.P.unit ≫ d.adjoint D.P.mul) (D.Q.unit ≫ d.adjoint D.Q.mul) ≫
    ((D.P.obj ⊗ D.Q.obj) ◁ D.insXi (D.Q.obj ⊗ D.P.obj))

/-- **The fixed vector**: the nested cups around the transparent state, cut by `e`. -/
def nested : 𝟙_ C ⟶ D.Y := D.nested0 ≫ D.cut D.Y

/-- The nested state followed by `beta` is the comultiplied unit of `P` followed by the cup around
    `Q` with `ξ`, inserted after the first factor. -/
theorem nested0_beta : D.nested0 ≫ D.beta =
    (D.P.unit ≫ d.adjoint D.P.mul) ≫ (D.P.obj ◁ ((λ_ D.P.obj).inv ≫ (cupAround D.Q D.ξ ▷ D.P.obj))) := by
  unfold nested0 nestCup beta cupAround insXi
  monoidal

/-- The nested state lies under the rail projection. -/
theorem nested0_rail : D.nested0 ≫ D.rail = D.nested0 := by
  calc D.nested0 ≫ D.rail
      = (D.nested0 ≫ D.beta) ≫ (D.P.obj ◁ (control D.Q D.S ▷ D.P.obj)) ≫ d.adjoint D.beta := by
        unfold rail; simp only [Category.assoc]
    _ = ((D.P.unit ≫ d.adjoint D.P.mul) ≫ (D.P.obj ◁ ((λ_ D.P.obj).inv ≫
          ((cupAround D.Q D.ξ ≫ control D.Q D.S) ▷ D.P.obj)))) ≫ d.adjoint D.beta := by
        rw [nested0_beta]
        simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight, Category.assoc]
    _ = (D.nested0 ≫ D.beta) ≫ d.adjoint D.beta := by
        rw [cupAround_control _ _ D.S_ξ, nested0_beta]
    _ = D.nested0 := by rw [Category.assoc, beta_iso, Category.comp_id]

/-- The nested projection lies under the rail projection. -/
theorem nested_rail : D.nested ≫ D.rail = D.nested := by
  unfold nested
  rw [Category.assoc, cut_natural, ← Category.assoc, nested0_rail]

/-- The nested state followed by `omega` is `e` followed by the nested state of the mirror. -/
theorem nested0_omega : D.nested0 ≫ D.omega = D.e ≫ D.mirror.nested0 := by
  unfold nested0 omega
  rw [Category.assoc, whiskerLeft_comp_tensorHom, insXi_natural, ← tensorHom_comp_whiskerLeft,
    ← Category.assoc, D.X_nest, Category.assoc]
  rfl

/-- The nested projection lies under the five-rail crossing projection
    (in the proof of Lemma 15.16). -/
theorem nested_cross5 : D.nested ≫ D.cross5 = D.nested := by
  unfold nested cross5
  rw [Category.assoc, reassoc_of% D.cut_omega, reassoc_of% D.nested0_omega, reassoc_of% D.mirror.nested0_rail,
    ← reassoc_of% D.nested0_omega, omega_iso]

/-! ### The vanishing of the nested cups -/

/-- The contraction of the boundary to `P ⊗ Q` by `ξ'` and the counits. -/
def contract : D.Y ⟶ D.P.obj ⊗ D.Q.obj :=
  ((D.P.obj ⊗ D.Q.obj) ◁ ((D.ξ' ▷ (D.Q.obj ⊗ D.P.obj)) ≫ (λ_ (D.Q.obj ⊗ D.P.obj)).hom ≫
    (d.adjoint D.Q.unit ⊗ₘ d.adjoint D.P.unit) ≫ (λ_ (𝟙_ C)).hom)) ≫ (ρ_ (D.P.obj ⊗ D.Q.obj)).hom

/-- The nested state contracts to the tensor of the units. -/
theorem nested0_contract :
    D.nested0 ≫ D.contract = D.P.unit ≫ (ρ_ D.P.obj).inv ≫ (D.P.obj ◁ D.Q.unit) := by
  have h1 : D.nested0 ≫ D.contract =
      nestCup (D.P.unit ≫ d.adjoint D.P.mul) (D.Q.unit ≫ d.adjoint D.Q.mul) ≫
        ((D.P.obj ⊗ D.Q.obj) ◁ ((d.adjoint D.Q.unit ⊗ₘ d.adjoint D.P.unit) ≫ (λ_ (𝟙_ C)).hom)) ≫
        (ρ_ (D.P.obj ⊗ D.Q.obj)).hom := by
    unfold nested0 contract
    rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, reassoc_of% (D.insXi_retract _)]
  rw [h1]
  calc nestCup (D.P.unit ≫ d.adjoint D.P.mul) (D.Q.unit ≫ d.adjoint D.Q.mul) ≫
        ((D.P.obj ⊗ D.Q.obj) ◁ ((d.adjoint D.Q.unit ⊗ₘ d.adjoint D.P.unit) ≫ (λ_ (𝟙_ C)).hom)) ≫
        (ρ_ (D.P.obj ⊗ D.Q.obj)).hom
      = 𝟙 (𝟙_ C) ⊗≫ (D.P.unit ≫ d.adjoint D.P.mul) ⊗≫
          D.P.obj ◁ ((D.Q.unit ≫ d.adjoint D.Q.mul ≫ (D.Q.obj ◁ d.adjoint D.Q.unit)) ▷ D.P.obj) ⊗≫
          D.P.obj ◁ D.Q.obj ◁ d.adjoint D.P.unit ⊗≫ 𝟙 (D.P.obj ⊗ D.Q.obj) := by
        unfold nestCup
        simp only [MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight,
          Category.assoc]
        monoidal
    _ = 𝟙 (𝟙_ C) ⊗≫ (D.P.unit ≫ d.adjoint D.P.mul) ⊗≫
          D.P.obj ◁ (D.Q.unit ▷ D.P.obj ≫ D.Q.obj ◁ d.adjoint D.P.unit) ⊗≫ 𝟙 (D.P.obj ⊗ D.Q.obj) := by
        rw [comul_counit_right' D.Q]
        monoidal
    _ = 𝟙 (𝟙_ C) ⊗≫ (D.P.unit ≫ d.adjoint D.P.mul) ⊗≫
          D.P.obj ◁ (𝟙_ C ◁ d.adjoint D.P.unit ≫ D.Q.unit ▷ 𝟙_ C) ⊗≫ 𝟙 (D.P.obj ⊗ D.Q.obj) := by
        rw [whisker_exchange]
    _ = D.P.unit ≫ (d.adjoint D.P.mul ≫ (D.P.obj ◁ d.adjoint D.P.unit)) ⊗≫ D.P.obj ◁ D.Q.unit := by
        monoidal
    _ = D.P.unit ≫ (ρ_ D.P.obj).inv ≫ (D.P.obj ◁ D.Q.unit) := by
        rw [comul_counit_right' D.P]
        monoidal

/-- **If the nested cups vanish, then `e (P ⊗ Q) = 0`**: the unit `η_P ⊗ η_Q` of `P ⊗ Q` is cut to zero, and the
identity of `P ⊗ Q` factors through it. -/
theorem lact_eq_zero_of_nested (h : D.nested = 0) : lact D.e (D.P.obj ⊗ D.Q.obj) = 0 := by
  have cutPQ : D.cut (D.P.obj ⊗ D.Q.obj) = lact D.e (D.P.obj ⊗ D.Q.obj) := by
    unfold cut
    rw [← D.e_PQ, CornerCross.lact_idem D.e D.e_idem]
  have hu : D.e ≫ D.P.unit ≫ (ρ_ D.P.obj).inv ≫ (D.P.obj ◁ D.Q.unit) = 0 := by
    have h0 := congrArg (· ≫ D.contract) h
    simp only [CategoryTheory.Limits.zero_comp] at h0
    unfold nested at h0
    rw [Category.assoc, cut_natural, ← Category.assoc, nested0_contract, cutPQ] at h0
    rw [← CornerCross.state_lact]
    simpa only [Category.assoc] using h0
  calc lact D.e (D.P.obj ⊗ D.Q.obj)
      = ((ract D.e D.P.obj ≫ (ρ_ D.P.obj).inv ≫ (D.P.obj ◁ D.P.unit) ≫ D.P.mul) ⊗ₘ
          ((λ_ D.Q.obj).inv ≫ (D.Q.unit ▷ D.Q.obj) ≫ D.Q.mul)) := by
        rw [D.P.mul_unit, D.Q.unit_mul, Category.comp_id, tensorHom_id, ← D.e_P, lact_tensor]
    _ = (((ρ_ D.P.obj).inv ≫ (D.P.obj ◁ (D.e ≫ D.P.unit))) ⊗ₘ ((λ_ D.Q.obj).inv ≫ (D.Q.unit ▷ D.Q.obj))) ≫
          (D.P.mul ⊗ₘ D.Q.mul) := by
        rw [tensorHom_comp_tensorHom]
        congr 1
        · unfold ract
          simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, Iso.hom_inv_id_assoc]
        · simp only [Category.assoc]
    _ = (𝟙 (D.P.obj ⊗ D.Q.obj) ⊗≫ D.P.obj ◁ ((D.e ≫ D.P.unit ≫ (ρ_ D.P.obj).inv ≫ (D.P.obj ◁ D.Q.unit)) ▷
          D.Q.obj) ⊗≫ 𝟙 ((D.P.obj ⊗ D.P.obj) ⊗ (D.Q.obj ⊗ D.Q.obj))) ≫ (D.P.mul ⊗ₘ D.Q.mul) := by
        congr 1
        simp only [MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight,
          Category.assoc]
        monoidal
    _ = 0 := by
        rw [hu]
        simp [monoidalComp]

/-- **The exchange identity** from the commutation of the rail with the conjugated mirror rail:
`A'_5 Ω A_5 = Ω A_5 Ω^* A'_5 Ω` (operator order). -/
theorem exchange (comm : D.rail ≫ D.cross5 = D.cross5 ≫ D.rail) :
    D.rail ≫ D.omega ≫ D.mirror.rail = D.omega ≫ D.mirror.rail ≫ d.adjoint D.omega ≫ D.rail ≫ D.omega := by
  have h := congrArg (· ≫ D.omega) comm
  simp only [cross5, Category.assoc] at h
  rw [omega_coiso, ← cut_natural, ← Category.assoc D.omega, omega_cut] at h
  exact h

end Data

end SymPlGH.Evaluation.Odd.Chains.FiveRail
