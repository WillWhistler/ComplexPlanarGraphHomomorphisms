module

public import SymPlGH.Evaluation.Odd.Chains.JointCorner
public import SymPlGH.Evaluation.Odd.Fine.ComponentFusion
public import Mathlib
public import Mathlib.Algebra.Group.MinimalAxioms

/-!
# The control projections of the five-rail relation (in the proof of Lemma 15.16)

See the proof of Lemma 15.16: `L_r := (I I m_P)(I r I)(Delta_P I I)` on `P_e Z P_e` is idempotent,
by coassociativity, associativity, the product naturality of `r` and `m_P Delta_P = I`. It is a
contraction, a composite of the isometry `Delta_P`, the unitary `r`
and the coisometry `m_P`, so it is an orthogonal projection (as in the proof of Theorem 15.11).

For a special dagger Frobenius algebra `P` and a unitary passage `r` of `P` through a carrier `T`, natural for the
product and the unit:

* `act P r : P ⊗ (T ⊗ P) → T ⊗ P`, pass `T` and multiply: a left action of `P` (`act_assoc`, `act_unit`);
* `proj P ρ = (1 ⊗ ρ)(Δ ⊗ 1)` for a left action `ρ` is idempotent (`proj_idem`), by coassociativity, the action law
  and specialness;
* `control P r = proj P (act P r)` is `Φ Ψ^*` for two isometries (`control_eq`), so with a faithful Gram it is an
  orthogonal projection (`control_adjoint`): an idempotent `Φ Ψ^*` of two isometries is self-adjoint
  (`adjoint_eq_of_idem`);
* `control_unit`: with the unit on the right input, `control` is `(1 ⊗ r)(Δ ⊗ 1)`; `counit_control`: with the counit
  on the left output, it is `act`;
* `cupAround_control`: the cup of `P` around a transparent state is fixed, by the Frobenius law and specialness.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains.FiveRail

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors.LiftDagger

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-! ### Laws of a special dagger Frobenius algebra -/

section Frobenius

variable (P : FrobeniusAlgebra d)

/-- The coproduct is coassociative. -/
theorem comul_coassoc : d.adjoint P.mul ≫ (d.adjoint P.mul ▷ P.obj) =
    d.adjoint P.mul ≫ (P.obj ◁ d.adjoint P.mul) ≫ (α_ P.obj P.obj P.obj).inv := by
  have h := congrArg d.adjoint P.mul_assoc
  simp only [adjoint_comp', adjoint_whiskerRight', adjoint_whiskerLeft', adjoint_associator_hom,
    Category.assoc] at h
  exact h

/-- The counit on the left leg of the coproduct. -/
alias comul_counit_left := SymPlGH.Evaluation.Odd.Fine.copy_counit_left

/-- The counit on the right leg of the coproduct. -/
alias comul_counit_right := SymPlGH.Evaluation.Odd.Fine.copy_counit_right

/-- The comultiplication followed by the counit on the left is the inverse left unitor. -/
theorem comul_counit_left' : d.adjoint P.mul ≫ (d.adjoint P.unit ▷ P.obj) = (λ_ P.obj).inv := by
  rw [← Category.comp_id (d.adjoint P.mul ≫ (d.adjoint P.unit ▷ P.obj)), ← (λ_ P.obj).hom_inv_id,
    ← Category.assoc, Category.assoc (d.adjoint P.mul), comul_counit_left, Category.id_comp]

/-- The comultiplication followed by the counit on the right is the inverse right unitor. -/
theorem comul_counit_right' : d.adjoint P.mul ≫ (P.obj ◁ d.adjoint P.unit) = (ρ_ P.obj).inv := by
  rw [← Category.comp_id (d.adjoint P.mul ≫ (P.obj ◁ d.adjoint P.unit)), ← (ρ_ P.obj).hom_inv_id,
    ← Category.assoc, Category.assoc (d.adjoint P.mul), comul_counit_right, Category.id_comp]

/-- The Frobenius law with the coproduct on the left. -/
theorem frobenius_left : (d.adjoint P.mul ▷ P.obj) ≫ (α_ P.obj P.obj P.obj).hom ≫ (P.obj ◁ P.mul) =
    P.mul ≫ d.adjoint P.mul := by
  have h := congrArg d.adjoint P.frobenius
  simp only [adjoint_comp', adjoint_whiskerRight', adjoint_whiskerLeft', adjoint_associator_inv,
    adjoint_adjoint', Category.assoc] at h
  exact h

end Frobenius

/-! ### Idempotents of two isometries -/

/-- **An idempotent `Φ Ψ^*` of two isometries is self-adjoint** when the Gram is faithful (Theorem 15.11): with
`N = E Ψ - E Φ`, `N N^* = E E^* - E E^* E^* - E E E^* + E E^* = 0`. -/
theorem adjoint_eq_of_idem (pos : ∀ {X Y : C} (f : X ⟶ Y), f ≫ d.adjoint f = 0 → f = 0) {X Y : C}
    {E : X ⟶ X} {Φ Ψ : X ⟶ Y} (hΦ : Φ ≫ d.adjoint Φ = 𝟙 X) (hΨ : Ψ ≫ d.adjoint Ψ = 𝟙 X)
    (hE : E = Φ ≫ d.adjoint Ψ) (idem : E ≫ E = E) : d.adjoint E = E := by
  have hE' : d.adjoint E = Ψ ≫ d.adjoint Φ := by rw [hE, adjoint_comp', adjoint_adjoint']
  have ee : E ≫ d.adjoint E ≫ d.adjoint E = E ≫ d.adjoint E := by
    rw [← adjoint_comp', idem]
  have key : E ≫ Ψ = E ≫ Φ := by
    have h0 : (E ≫ Ψ - E ≫ Φ) ≫ d.adjoint (E ≫ Ψ - E ≫ Φ) = 0 := by
      simp only [map_sub, adjoint_comp', Preadditive.sub_comp, Preadditive.comp_sub, Category.assoc]
      rw [reassoc_of% hΨ, reassoc_of% hΦ, ← reassoc_of% hE, ← reassoc_of% hE']
      rw [ee, reassoc_of% idem]
      abel
    exact sub_eq_zero.mp (pos _ h0)
  have h1 : E ≫ d.adjoint E = E := by
    rw [hE', ← Category.assoc, key, Category.assoc, hΦ, Category.comp_id]
  rw [← h1, adjoint_comp', adjoint_adjoint']

/-! ### Projections of left actions -/

section Proj

variable (P : FrobeniusAlgebra d) {V : C} (ρ : P.obj ⊗ V ⟶ V)

/-- The projection `(1 ⊗ ρ)(Δ ⊗ 1)` of `P ⊗ V` of a left action `ρ`. -/
def proj : P.obj ⊗ V ⟶ P.obj ⊗ V := (d.adjoint P.mul ▷ V) ≫ (α_ P.obj P.obj V).hom ≫ (P.obj ◁ ρ)

/-- **The projection of a left action is idempotent**, by coassociativity, the action law and specialness. -/
theorem proj_idem (hassoc : (P.mul ▷ V) ≫ ρ = (α_ P.obj P.obj V).hom ≫ (P.obj ◁ ρ) ≫ ρ) :
    proj P ρ ≫ proj P ρ = proj P ρ := by
  calc proj P ρ ≫ proj P ρ
      = 𝟙 _ ⊗≫ ((d.adjoint P.mul ≫ (d.adjoint P.mul ▷ P.obj)) ▷ V) ⊗≫ ((P.obj ⊗ P.obj) ◁ ρ) ⊗≫
          (P.obj ◁ ρ) := by
        unfold proj
        simp only [Category.assoc]
        rw [whisker_exchange_assoc]
        monoidal
    _ = 𝟙 _ ⊗≫ (d.adjoint P.mul ▷ V) ⊗≫ P.obj ◁ ((d.adjoint P.mul ▷ V) ≫ (α_ P.obj P.obj V).hom ≫
          (P.obj ◁ ρ) ≫ ρ) := by
        rw [comul_coassoc]
        monoidal
    _ = 𝟙 _ ⊗≫ (d.adjoint P.mul ▷ V) ⊗≫ P.obj ◁ (((d.adjoint P.mul ≫ P.mul) ▷ V) ≫ ρ) := by
        rw [← hassoc, MonoidalCategory.comp_whiskerRight_assoc]
    _ = proj P ρ := by
        rw [P.special]
        unfold proj
        monoidal

end Proj

/-! ### The action through a passage -/

section Act

variable (P : FrobeniusAlgebra d) {T : C} (r : Passage d P.obj T)

/-- **The left action of `P` on `T ⊗ P` through the passage**: pass `T`, then multiply. -/
def act : P.obj ⊗ (T ⊗ P.obj) ⟶ T ⊗ P.obj :=
  (α_ P.obj T P.obj).inv ≫ (r.map ▷ P.obj) ≫ (α_ T P.obj P.obj).hom ≫ (T ◁ P.mul)

/-- The action law, from the product naturality of the passage and associativity. -/
theorem act_assoc (hr : r.MulNatural P) :
    (P.mul ▷ (T ⊗ P.obj)) ≫ act P r = (α_ P.obj P.obj (T ⊗ P.obj)).hom ≫ (P.obj ◁ act P r) ≫ act P r := by
  unfold Passage.MulNatural at hr
  calc (P.mul ▷ (T ⊗ P.obj)) ≫ act P r
      = 𝟙 _ ⊗≫ (((P.mul ▷ T) ≫ r.map) ▷ P.obj) ⊗≫ (T ◁ P.mul) := by
        unfold act; monoidal
    _ = 𝟙 _ ⊗≫ ((P.obj ◁ r.map) ▷ P.obj) ⊗≫ ((r.map ▷ P.obj) ▷ P.obj) ⊗≫
          T ◁ ((P.mul ▷ P.obj) ≫ P.mul) := by
        rw [hr]; monoidal
    _ = 𝟙 _ ⊗≫ ((P.obj ◁ r.map) ▷ P.obj) ⊗≫ (r.map ▷ (P.obj ⊗ P.obj) ≫ (T ⊗ P.obj) ◁ P.mul) ⊗≫
          T ◁ P.mul := by
        rw [P.mul_assoc]; monoidal
    _ = 𝟙 _ ⊗≫ ((P.obj ◁ r.map) ▷ P.obj) ⊗≫ ((P.obj ⊗ T) ◁ P.mul ≫ r.map ▷ P.obj) ⊗≫
          T ◁ P.mul := by
        rw [whisker_exchange]
    _ = (α_ P.obj P.obj (T ⊗ P.obj)).hom ≫ (P.obj ◁ act P r) ≫ act P r := by
        unfold act; monoidal

/-- The unit acts as the identity. -/
theorem act_unit (hu : r.UnitFlip P) :
    (λ_ (T ⊗ P.obj)).inv ≫ (P.unit ▷ (T ⊗ P.obj)) ≫ act P r = 𝟙 (T ⊗ P.obj) := by
  unfold Passage.UnitFlip at hu
  calc (λ_ (T ⊗ P.obj)).inv ≫ (P.unit ▷ (T ⊗ P.obj)) ≫ act P r
      = 𝟙 _ ⊗≫ (((λ_ T).inv ≫ (P.unit ▷ T) ≫ r.map) ▷ P.obj) ⊗≫ (T ◁ P.mul) := by
        unfold act; monoidal
    _ = T ◁ ((λ_ P.obj).inv ≫ (P.unit ▷ P.obj) ≫ P.mul) := by
        rw [hu]; monoidal
    _ = 𝟙 _ := by rw [P.unit_mul, MonoidalCategory.whiskerLeft_id]

/-- With the unit on the right, the action is the passage. -/
theorem act_unitRight : (P.obj ◁ ((ρ_ T).inv ≫ (T ◁ P.unit))) ≫ act P r = r.map := by
  calc (P.obj ◁ ((ρ_ T).inv ≫ (T ◁ P.unit))) ≫ act P r
      = 𝟙 _ ⊗≫ ((P.obj ⊗ T) ◁ P.unit ≫ r.map ▷ P.obj) ⊗≫ (T ◁ P.mul) := by
        unfold act; monoidal
    _ = 𝟙 _ ⊗≫ (r.map ▷ 𝟙_ C ≫ (T ⊗ P.obj) ◁ P.unit) ⊗≫ (T ◁ P.mul) := by
        rw [whisker_exchange]
    _ = r.map ⊗≫ T ◁ ((ρ_ P.obj).inv ≫ (P.obj ◁ P.unit) ≫ P.mul) := by
        monoidal
    _ = r.map := by
        rw [P.mul_unit]; monoidal

/-- With a transparent state in the middle, the action is the product. -/
theorem act_transparent {ξ : 𝟙_ C ⟶ T} (hξ : r.Transparent ξ) :
    (P.obj ◁ ((λ_ P.obj).inv ≫ (ξ ▷ P.obj))) ≫ act P r = P.mul ≫ (λ_ P.obj).inv ≫ (ξ ▷ P.obj) := by
  unfold Passage.Transparent at hξ
  calc (P.obj ◁ ((λ_ P.obj).inv ≫ (ξ ▷ P.obj))) ≫ act P r
      = 𝟙 _ ⊗≫ (((ρ_ P.obj).inv ≫ (P.obj ◁ ξ) ≫ r.map) ▷ P.obj) ⊗≫ (T ◁ P.mul) := by
        unfold act; monoidal
    _ = 𝟙 _ ⊗≫ (ξ ▷ (P.obj ⊗ P.obj) ≫ T ◁ P.mul) ⊗≫ 𝟙 _ := by
        rw [hξ]; monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ P.mul ≫ ξ ▷ P.obj) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = P.mul ≫ (λ_ P.obj).inv ≫ (ξ ▷ P.obj) := by monoidal

end Act

/-! ### The control projection -/

section Control

variable (P : FrobeniusAlgebra d) {T : C} (r : Passage d P.obj T)

/-- **The control projection** `L_r = (1 ⊗ 1 ⊗ m)(1 ⊗ r ⊗ 1)(Δ ⊗ 1 ⊗ 1)` on `P ⊗ (T ⊗ P)`. -/
def control : P.obj ⊗ (T ⊗ P.obj) ⟶ P.obj ⊗ (T ⊗ P.obj) := proj P (act P r)

/-- The control projection of a passage natural for multiplication is idempotent. -/
theorem control_idem (hr : r.MulNatural P) : control P r ≫ control P r = control P r :=
  proj_idem P (act P r) (act_assoc P r hr)

/-- The first isometry of the control: split, then pass. -/
def controlSplit : P.obj ⊗ (T ⊗ P.obj) ⟶ P.obj ⊗ (T ⊗ (P.obj ⊗ P.obj)) :=
  (d.adjoint P.mul ▷ (T ⊗ P.obj)) ≫ (α_ P.obj P.obj (T ⊗ P.obj)).hom ≫
    (P.obj ◁ ((α_ P.obj T P.obj).inv ≫ (r.map ▷ P.obj) ≫ (α_ T P.obj P.obj).hom))

/-- The second isometry of the control: split the right leg. -/
def controlCosplit (T : C) : P.obj ⊗ (T ⊗ P.obj) ⟶ P.obj ⊗ (T ⊗ (P.obj ⊗ P.obj)) :=
  P.obj ◁ (T ◁ d.adjoint P.mul)

/-- The control projection factors through the split and the cosplit. -/
theorem control_eq : control P r = controlSplit P r ≫ d.adjoint (controlCosplit P T) := by
  unfold control proj act controlSplit controlCosplit
  simp only [adjoint_whiskerLeft', adjoint_adjoint', MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- The control split is an isometry. -/
theorem controlSplit_iso : controlSplit P r ≫ d.adjoint (controlSplit P r) = 𝟙 _ := by
  have hU : ((α_ P.obj T P.obj).inv ≫ (r.map ▷ P.obj) ≫ (α_ T P.obj P.obj).hom) ≫
      d.adjoint ((α_ P.obj T P.obj).inv ≫ (r.map ▷ P.obj) ≫ (α_ T P.obj P.obj).hom) = 𝟙 _ := by
    simp only [adjoint_comp', adjoint_whiskerRight', adjoint_associator_hom, adjoint_associator_inv,
      Category.assoc, Iso.hom_inv_id_assoc]
    rw [← MonoidalCategory.comp_whiskerRight_assoc, r.unitary_left, MonoidalCategory.id_whiskerRight,
      Category.id_comp, Iso.inv_hom_id]
  have ha : ((d.adjoint P.mul ▷ (T ⊗ P.obj)) ≫ (α_ P.obj P.obj (T ⊗ P.obj)).hom) ≫
      d.adjoint ((d.adjoint P.mul ▷ (T ⊗ P.obj)) ≫ (α_ P.obj P.obj (T ⊗ P.obj)).hom) = 𝟙 _ := by
    simp only [adjoint_comp', adjoint_whiskerRight', adjoint_associator_hom, adjoint_adjoint',
      Category.assoc, Iso.hom_inv_id_assoc]
    rw [← MonoidalCategory.comp_whiskerRight, P.special, MonoidalCategory.id_whiskerRight]
  have e : controlSplit P r = ((d.adjoint P.mul ▷ (T ⊗ P.obj)) ≫ (α_ P.obj P.obj (T ⊗ P.obj)).hom) ≫
      (P.obj ◁ ((α_ P.obj T P.obj).inv ≫ (r.map ▷ P.obj) ≫ (α_ T P.obj P.obj).hom)) := by
    unfold controlSplit; simp only [Category.assoc]
  rw [e, adjoint_comp', adjoint_whiskerLeft', Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hU,
    MonoidalCategory.whiskerLeft_id, Category.id_comp, ha]

/-- The control cosplit is an isometry. -/
theorem controlCosplit_iso : controlCosplit P T ≫ d.adjoint (controlCosplit P T) = 𝟙 _ := by
  unfold controlCosplit
  simp only [adjoint_whiskerLeft', adjoint_adjoint', ← MonoidalCategory.whiskerLeft_comp, P.special,
    MonoidalCategory.whiskerLeft_id]

/-- **The control is an orthogonal projection** when the Gram is faithful. -/
theorem control_adjoint (pos : ∀ {X Y : C} (f : X ⟶ Y), f ≫ d.adjoint f = 0 → f = 0) (hr : r.MulNatural P) :
    d.adjoint (control P r) = control P r :=
  adjoint_eq_of_idem pos (controlSplit_iso P r) (controlCosplit_iso P) (control_eq P r) (control_idem P r hr)

/-- With the unit on the right input, the control is `(1 ⊗ r)(Δ ⊗ 1)`. -/
theorem control_unit :
    (P.obj ◁ ((ρ_ T).inv ≫ (T ◁ P.unit))) ≫ control P r =
      (d.adjoint P.mul ▷ T) ≫ (α_ P.obj P.obj T).hom ≫ (P.obj ◁ r.map) := by
  have h := act_unitRight P r
  calc (P.obj ◁ ((ρ_ T).inv ≫ (T ◁ P.unit))) ≫ control P r
      = (d.adjoint P.mul ▷ T) ≫ (α_ P.obj P.obj T).hom ≫
          (P.obj ◁ ((P.obj ◁ ((ρ_ T).inv ≫ (T ◁ P.unit))) ≫ act P r)) := by
        unfold control proj
        rw [whisker_exchange_assoc, associator_naturality_right_assoc]
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = _ := by rw [h]

/-- With the counit on the left output, the control is the action. -/
theorem counit_control :
    control P r ≫ (d.adjoint P.unit ▷ (T ⊗ P.obj)) ≫ (λ_ (T ⊗ P.obj)).hom = act P r := by
  calc control P r ≫ (d.adjoint P.unit ▷ (T ⊗ P.obj)) ≫ (λ_ (T ⊗ P.obj)).hom
      = ((d.adjoint P.mul ≫ (d.adjoint P.unit ▷ P.obj) ≫ (λ_ P.obj).hom) ▷ (T ⊗ P.obj)) ≫ act P r := by
        unfold control proj
        simp only [Category.assoc]
        rw [whisker_exchange_assoc]
        monoidal
    _ = act P r := by rw [comul_counit_left, MonoidalCategory.id_whiskerRight, Category.id_comp]

/-- The cup of `P` around a state of `T`. -/
def cupAround (ξ : 𝟙_ C ⟶ T) : 𝟙_ C ⟶ P.obj ⊗ (T ⊗ P.obj) :=
  (P.unit ≫ d.adjoint P.mul) ≫ (P.obj ◁ ((λ_ P.obj).inv ≫ (ξ ▷ P.obj)))

/-- **The control fixes the cup around a transparent state**, by the Frobenius law and specialness. -/
theorem cupAround_control {ξ : 𝟙_ C ⟶ T} (hξ : r.Transparent ξ) :
    cupAround P ξ ≫ control P r = cupAround P ξ := by
  calc cupAround P ξ ≫ control P r
      = P.unit ≫ (d.adjoint P.mul ≫ (d.adjoint P.mul ▷ P.obj) ≫ (α_ P.obj P.obj P.obj).hom) ≫
          (P.obj ◁ ((P.obj ◁ ((λ_ P.obj).inv ≫ (ξ ▷ P.obj))) ≫ act P r)) := by
        unfold cupAround control proj
        simp only [Category.assoc]
        rw [whisker_exchange_assoc, associator_naturality_right_assoc]
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = P.unit ≫ (d.adjoint P.mul ≫ ((d.adjoint P.mul ▷ P.obj) ≫ (α_ P.obj P.obj P.obj).hom ≫
          (P.obj ◁ P.mul))) ≫ (P.obj ◁ ((λ_ P.obj).inv ≫ (ξ ▷ P.obj))) := by
        rw [act_transparent P r hξ]
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = cupAround P ξ := by
        rw [frobenius_left, ← Category.assoc (d.adjoint P.mul), P.special, Category.id_comp]
        unfold cupAround
        simp only [Category.assoc]

end Control

end SymPlGH.Evaluation.Odd.Chains.FiveRail
