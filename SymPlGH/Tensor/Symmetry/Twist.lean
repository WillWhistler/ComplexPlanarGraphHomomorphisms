module

public import SymPlGH.Tensor.Symmetry.Signs
public import SymPlGH.Tensor.Symmetry.Braid

/-!
# The twist value and its product rule

See Theorem 13.32. Write `θ X = t_X(𝟙)` for the trace of the symmetry at the identity
(`twist`), read as a complex number through the scalar-simple unit; it does not depend on
the conjugate cups. On a scalar-simple object `θ X = ε ‖s‖²` with `ε` the real sign of
`c r = ε s` (`twist_eq_sign_mul`), so `θ X` is real and nonzero. Two scalar-simple objects
joined by a nonzero arrow have the same twist (`twist_eq_of_ne_zero`): this is the
comparison of choices and the independence of the sign.

**Product rule** (`twist_summand`): for scalar-simple `X`, `Y` and a scalar-simple `Z`
with an isometry `v : Z ⟶ X ⊗ Y`, the real number `θ Z · θ X · θ Y` is positive. The proof
is the text's: the nested cups `r_{XY}`, `s_{XY}` form a conjugate pair (`tensorPair`), the
four-leg identity `nest_braiding` gives `c r_{XY} = ε_X ε_Y s_{XY}`, and
`t_Z(𝟙) = t_Z(v* v) = t_{XY}(v v*) = ε_X ε_Y ‖(v* 1) s_{XY}‖²`, the norm being nonzero by
the snake.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Tensor.Symmetry

open CategoryTheory MonoidalCategory SymPlGH.CompactOpening

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

section Adjoint

variable (d)

/-- The dagger of the inverse associator is the associator. -/
@[simp] theorem MonoidalDagger.adjoint_associator_inv (X Y Z : C) :
    d.adjoint (α_ X Y Z).inv = (α_ X Y Z).hom := by
  rw [← d.adjoint_associator, d.adjoint_adjoint]

/-- The dagger of the inverse left unitor is the left unitor. -/
@[simp] theorem MonoidalDagger.adjoint_leftUnitor_inv (X : C) :
    d.adjoint (λ_ X).inv = (λ_ X).hom := by
  rw [← d.adjoint_leftUnitor, d.adjoint_adjoint]

/-- The dagger of the inverse right unitor is the right unitor. -/
@[simp] theorem MonoidalDagger.adjoint_rightUnitor_inv (X : C) :
    d.adjoint (ρ_ X).inv = (ρ_ X).hom := by
  rw [← d.adjoint_rightUnitor, d.adjoint_adjoint]

end Adjoint

/-- The adjoint of a nested state. -/
theorem adjoint_nest {P Q R S : C} (μ : 𝟙_ C ⟶ P ⊗ Q) (ν : 𝟙_ C ⟶ R ⊗ S) :
    d.adjoint (nest μ ν) = (α_ (P ⊗ R) S Q).inv ≫ (α_ P R S).hom ▷ Q ≫
      (α_ P (R ⊗ S) Q).hom ≫ P ◁ d.adjoint ν ▷ Q ≫ P ◁ (λ_ Q).hom ≫ d.adjoint μ := by
  simp only [nest, d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight,
    d.adjoint_associator, MonoidalDagger.adjoint_associator_inv,
    MonoidalDagger.adjoint_leftUnitor_inv, Category.assoc]

/-- Nesting scalar multiples multiplies the scalars. -/
theorem nest_smul {P Q R S : C} (a b : ℂ) (μ : 𝟙_ C ⟶ P ⊗ Q) (ν : 𝟙_ C ⟶ R ⊗ S) :
    nest (a • μ) (b • ν) = (a * b) • nest μ ν := by
  simp only [nest, Linear.smul_comp, MonoidalLinear.whiskerLeft_smul,
    MonoidalLinear.smul_whiskerRight, Linear.comp_smul, smul_smul, mul_comm]

namespace ConjugatePair

variable {X Y Z : C}

/-- **The nested cups** of a tensor product: `s_{XY} = (1_X s_Y 1_X̄) s_X` and
`r_{XY} = (1_Ȳ r_X 1_Y) r_Y` form a conjugate pair for `X ⊗ Y` with conjugate `Ȳ ⊗ X̄`. -/
def tensorPair (P : ConjugatePair d X) (Q : ConjugatePair d Y) : ConjugatePair d (X ⊗ Y) where
  dual := Q.dual ⊗ P.dual
  s := nest P.s Q.s
  r := nest Q.r P.r
  zig := by
    have h := (@ExactPairing.tensor C _ _ X Y P.dual Q.dual P.exactPairing
      Q.exactPairing).coevaluation_evaluation'
    rw [adjoint_nest]
    refine Eq.trans ?_ h
    change _ = (Q.dual ⊗ P.dual) ◁ (P.s ⊗≫ (X ◁ Q.s) ▷ P.dual ⊗≫ 𝟙 _) ≫ _ ≫
      (𝟙 _ ⊗≫ Q.dual ◁ (d.adjoint P.r ▷ Y) ⊗≫ d.adjoint Q.r) ▷ (Q.dual ⊗ P.dual)
    unfold nest
    monoidal
  zag := by
    have h := (@ExactPairing.tensor C _ _ X Y P.dual Q.dual P.exactPairing
      Q.exactPairing).evaluation_coevaluation'
    rw [adjoint_nest]
    refine Eq.trans ?_ h
    change _ = (P.s ⊗≫ (X ◁ Q.s) ▷ P.dual ⊗≫ 𝟙 _) ▷ (X ⊗ Y) ≫ _ ≫
      (X ⊗ Y) ◁ (𝟙 _ ⊗≫ Q.dual ◁ (d.adjoint P.r ▷ Y) ⊗≫ d.adjoint Q.r)
    unfold nest
    monoidal

/-- The cup of a tensor pair is the nested cup. -/
@[simp] theorem tensorPair_s (P : ConjugatePair d X) (Q : ConjugatePair d Y) :
    (P.tensorPair Q).s = nest P.s Q.s := rfl
/-- The reversed cup of a tensor pair is the nested reversed cup in the opposite order. -/
@[simp] theorem tensorPair_r (P : ConjugatePair d X) (Q : ConjugatePair d Y) :
    (P.tensorPair Q).r = nest Q.r P.r := rfl
/-- The dual of a tensor pair is the tensor of the duals in the opposite order. -/
@[simp] theorem tensorPair_dual (P : ConjugatePair d X) (Q : ConjugatePair d Y) :
    (P.tensorPair Q).dual = Q.dual ⊗ P.dual := rfl

end ConjugatePair

variable [SymmetricCategory C] [RightRigidCategory C]

variable (d) in
/-- The twist value `θ X = t_X(𝟙)`, through the scalar-simple unit Theorem 13.32. -/
def twist (unit : ScalarSimple (𝟙_ C)) (X : C) : ℂ :=
  scal unit ((ConjugatePair.ofRightDual (d := d) X).trace (𝟙 X))

/-- The trace of the identity of an object with a conjugate pair is its twist times the unit
    identity. -/
theorem trace_id_eq_twist (unit : ScalarSimple (𝟙_ C)) {X : C} (P : ConjugatePair d X) :
    P.trace (𝟙 X) = twist d unit X • 𝟙 (𝟙_ C) := by
  rw [twist, ← ConjugatePair.trace_eq (ConjugatePair.ofRightDual X) P]
  exact scal_spec unit _

/-- On a scalar-simple object the twist is the real sign times a positive norm. -/
theorem twist_eq_sign_mul (unitary : ∀ A B : C, d.adjoint (β_ A B).hom = (β_ A B).inv)
    (unit : ScalarSimple (𝟙_ C)) (τ : d.toComplexDagger.RowState (𝟙_ C)) {X : C}
    (hX : ScalarSimple X) (P : ConjugatePair d X) :
    ∃ ε κ : ℝ, ε ≠ 0 ∧ 0 < κ ∧ P.r ≫ (β_ P.dual X).hom = (ε : ℂ) • P.s ∧
      twist d unit X = ((ε * κ : ℝ) : ℂ) := by
  obtain ⟨ε, ε0, hε⟩ := P.exists_sign unitary hX
  have s0 : P.s ≠ 0 := by
    intro z
    apply ConjugatePair.zag_ne_zero (C := C) hX.id_ne_zero
    rw [← P.zag, z, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp]
  obtain ⟨κ, κ0, hκ⟩ := ScalarSimple.square_eq_positive_scalar unit τ P.s s0
  refine ⟨ε, κ, ε0, κ0, hε, ?_⟩
  have tr : P.trace (𝟙 X) = ((ε * κ : ℝ) : ℂ) • 𝟙 (𝟙_ C) := by
    rw [ConjugatePair.trace, ← Category.assoc, hε, id_whiskerRight, Category.id_comp,
      Linear.smul_comp, hκ, smul_smul]
    push_cast; rfl
  rw [trace_id_eq_twist unit P] at tr
  exact smul_left_injective ℂ unit.id_ne_zero tr

/-- **Comparison of choices** (Theorem 13.32): scalar-simple objects joined by a nonzero
arrow have the same twist. -/
theorem twist_eq_of_ne_zero (unit : ScalarSimple (𝟙_ C)) (rows : ∀ A : C, d.toComplexDagger.RowState A)
    {X Y : C} (hX : ScalarSimple X) (hY : ScalarSimple Y) (a : X ⟶ Y) (ha : a ≠ 0) :
    twist d unit X = twist d unit Y := by
  obtain ⟨c, c0, hc⟩ := ScalarSimple.square_eq_positive_scalar hX (rows X) a ha
  obtain ⟨c', hc'⟩ := hY.scalar (d.adjoint a ≫ a)
  have cc : (c : ℂ) = c' := by
    have e : a ≫ d.adjoint a ≫ a = (c : ℂ) • a := by
      rw [← Category.assoc, hc, Linear.smul_comp, Category.id_comp]
    rw [hc', Linear.comp_smul, Category.comp_id] at e
    exact (smul_left_injective ℂ ha e).symm
  have t := ConjugatePair.trace_comm (ConjugatePair.ofRightDual (d := d) X)
    (ConjugatePair.ofRightDual (d := d) Y) a (d.adjoint a)
  rw [hc, hc', ← cc, ConjugatePair.trace_smul, ConjugatePair.trace_smul, trace_id_eq_twist unit,
    trace_id_eq_twist unit, smul_smul, smul_smul] at t
  have := smul_left_injective ℂ unit.id_ne_zero t
  exact mul_left_cancel₀ (by exact_mod_cast c0.ne') this

/-- **Product rule** (Theorem 13.32): the twist of a simple summand of `X ⊗ Y` has the product
sign. -/
theorem twist_summand (unitary : ∀ A B : C, d.adjoint (β_ A B).hom = (β_ A B).inv)
    (unit : ScalarSimple (𝟙_ C)) (rows : ∀ A : C, d.toComplexDagger.RowState A)
    {X Y Z : C} (hX : ScalarSimple X) (hY : ScalarSimple Y) (hZ : ScalarSimple Z)
    (v : Z ⟶ X ⊗ Y) (iso : v ≫ d.adjoint v = 𝟙 Z) :
    ∃ εX εY κ : ℝ, 0 < κ ∧ twist d unit Z = ((εX * εY * κ : ℝ) : ℂ) ∧
      0 < εX * (twist d unit X).re ∧ 0 < εY * (twist d unit Y).re := by
  let P := ConjugatePair.ofRightDual (d := d) X
  let Q := ConjugatePair.ofRightDual (d := d) Y
  obtain ⟨εX, κX, εX0, κX0, hεX, tX⟩ := twist_eq_sign_mul unitary unit (rows _) hX P
  obtain ⟨εY, κY, εY0, κY0, hεY, tY⟩ := twist_eq_sign_mul unitary unit (rows _) hY Q
  let N := P.tensorPair Q
  have hN : N.r ≫ (β_ N.dual (X ⊗ Y)).hom = ((εX * εY : ℝ) : ℂ) • N.s := by
    change nest Q.r P.r ≫ (β_ (Q.dual ⊗ P.dual) (X ⊗ Y)).hom = _ • nest P.s Q.s
    rw [nest_braiding, hεX, hεY, nest_smul]
    push_cast; rfl
  let w : 𝟙_ C ⟶ Z ⊗ N.dual := N.s ≫ d.adjoint v ▷ N.dual
  have w0 : w ≠ 0 := by
    intro z
    have : d.adjoint v = 0 := by
      apply N.unbend_injective
      change w = _
      rw [z, MonoidalPreadditive.zero_whiskerRight, Limits.comp_zero]
    apply hZ.id_ne_zero
    rw [← iso, this, Limits.comp_zero]
  obtain ⟨κ, κ0, hκ⟩ := ScalarSimple.square_eq_positive_scalar unit (rows _) w w0
  have t := ConjugatePair.trace_comm (ConjugatePair.ofRightDual (d := d) Z) N v (d.adjoint v)
  rw [iso, trace_id_eq_twist unit] at t
  have tN : N.trace (d.adjoint v ≫ v) = ((εX * εY * κ : ℝ) : ℂ) • 𝟙 (𝟙_ C) := by
    rw [ConjugatePair.trace, ← Category.assoc, hN, Linear.smul_comp]
    have : N.s ≫ (d.adjoint v ≫ v) ▷ N.dual ≫ d.adjoint N.s = w ≫ d.adjoint w := by
      simp only [w, d.adjoint_comp, d.adjoint_whiskerRight, d.adjoint_adjoint, comp_whiskerRight,
        Category.assoc]
    rw [this, hκ, smul_smul]
    push_cast; rfl
  rw [tN] at t
  refine ⟨εX, εY, κ, κ0, smul_left_injective ℂ unit.id_ne_zero t, ?_, ?_⟩
  · rw [tX]; simp only [Complex.ofReal_re]
    nlinarith [mul_pos κX0 (mul_self_pos.mpr εX0)]
  · rw [tY]; simp only [Complex.ofReal_re]
    nlinarith [mul_pos κY0 (mul_self_pos.mpr εY0)]

end SymPlGH.Tensor.Symmetry
