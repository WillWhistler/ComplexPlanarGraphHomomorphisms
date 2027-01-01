module

public import SymPlGH.Evaluation.Odd.Chains.MoritaDescent
public import SymPlGH.Evaluation.Symmetric.SeparabilityCarriage

/-!
# The two actions of a vacuum block on a bimodule, as identities of maps (Lemma 15.17)

Lemma 15.17 (a dagger `B`-bimodule `X`, with the unitary passage `c` of `B` through `X` natural for the actions,
unit and product and braided with the self-passage; the crossed centralizer `L(X)` is the equalizer of `λ` and
`κ := ρ c`, the left and the converted right actions. Its actual
orthogonal projection Pi is the crossed action of the separability cup of B. On the matched centre
controls, sqrt(d_B) lambda : B (x)_Z L(X) -> X_Z is unitary. For one block the centre balance and matching disappear;
the proof uses the crossed actions `P_t` of two-leg
tensors, before any point of the code is fixed), and Lemma 15.21 (the separability tensor of `B_i` is the rank-one
projection onto the unit column).

On the opened category of `Structure/Opened.lean` (a `ℂ`-linear monoidal category with a dagger, whose
unit plays the coefficient algebra):

* `VacuumPassage D`: a special dagger Frobenius algebra `A` (the vacuum, or one of its graded blocks) with
  a self-adjoint unitary self-passage `s`, natural for the product and the unit of `A` and satisfying the
  braid relation.
* `VacuumBlock D`: a vacuum passage whose unit has squared norm `d_B > 0` and whose separability
  projection formed with `s` (`sepMorW`) is `d_B⁻¹ η^* η`: the neutral identity of Lemma 15.21 for a
  graded-simple block `B_i`.
* `BlockBimodule V`: a bimodule `X` over `A` whose two actions are dagger actions, with a unitary passage
  `c` of `A` through `X`, natural for the product and the unit of `A`, for both actions of `X` (with `s` in
  the passage of `A` through `A ⊗ X` and `X ⊗ A`) and braided with `s`.
* `BlockBimodule.loopProj`: the projection `x ↦ w₁ · ρ(c(w₂ ⊗ x))` made of the separability tensor
  `w = m^* η`, the passage and the two actions.

The facts of Lemma 15.17, each an identity of maps:

* `loopProj_passage`: the projection commutes with the passage (`L(X)` reduces it);
* `loopProj_crossed`: the left action on the range equals the right action after the passage;
* `comp_loopProj_eq_iff`: a map `f : Y ⟶ X` is fixed by the projection exactly when it is crossed-central,
  `(A ◁ f) ≫ λ = (A ◁ f) ≫ c ≫ ρ`;
* `loopProj_idem`: the projection is idempotent; `adjoint_loopProj`: it is self-adjoint as soon as the
  separability projection of `A` is (for a vacuum block by the neutral identity,
  `VacuumBlock.centre_adjoint`);
* for a vacuum block, `descent_coiso`, `descent_iso`: for `V := d_B^(1/2) • ((A ◁ Π) ≫ λ)`, `V^* ≫ V = 1_X`
  and `V ≫ V^* = A ◁ Π`; with a splitting of the projection, `A ⊗ L ⟶ X` is unitary
  (`descent_unitary`).

No simplicity of the unit or of `A` is used. The regular bimodule (`VacuumPassage.regular`) has the
separability projection as its loop projection; for a vacuum block it is `d_B⁻¹ η^* η` (the unit
column).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory
open SymPlGH.Evaluation.Symmetric (sepMorW)
open SymPlGH.Evaluation.Odd.Chains (copUnit_left copUnit_right moritaFactor_unitary)

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

section DaggerUnitors

variable {D : MonoidalDagger C}

private theorem adjoint_leftUnitor_inv' (X : C) : D.adjoint (λ_ X).inv = (λ_ X).hom := by
  rw [← D.adjoint_leftUnitor, D.adjoint_adjoint]

private theorem adjoint_rightUnitor_inv' (X : C) : D.adjoint (ρ_ X).inv = (ρ_ X).hom := by
  rw [← D.adjoint_rightUnitor, D.adjoint_adjoint]

private theorem adjoint_associator_inv' (X Y Z : C) : D.adjoint (α_ X Y Z).inv = (α_ X Y Z).hom := by
  rw [← D.adjoint_associator, D.adjoint_adjoint]

end DaggerUnitors

/-- **A vacuum with its self-passage** (Lemmas 15.17 and 15.16): a special dagger Frobenius algebra
with a self-adjoint unitary self-passage, natural for the product and the unit and satisfying the braid
relation (the symmetry of the symmetric family restricted to the vacuum). -/
structure VacuumPassage (D : MonoidalDagger C) extends FrobeniusAlgebra D where
  self : Passage D obj obj
  self_adjoint : D.adjoint self.map = self.map
  self_mul : self.MulNatural toFrobeniusAlgebra
  self_unit : self.UnitFlip toFrobeniusAlgebra
  self_braid : (self.map ▷ obj) ≫ (α_ obj obj obj).hom ≫ (obj ◁ self.map) ≫ (α_ obj obj obj).inv ≫
      (self.map ▷ obj) ≫ (α_ obj obj obj).hom =
    (α_ obj obj obj).hom ≫ (obj ◁ self.map) ≫ (α_ obj obj obj).inv ≫ (self.map ▷ obj) ≫
      (α_ obj obj obj).hom ≫ (obj ◁ self.map)

/-- **A vacuum block** (Lemmas 15.17 and 15.21): a vacuum passage whose unit has squared norm
`d_B > 0` and whose separability projection formed with the self-passage is the projection `d_B⁻¹ η^* η`
onto the unit column (the neutral identity of Lemma 15.21). -/
structure VacuumBlock (D : MonoidalDagger C) extends VacuumPassage D where
  dB : ℝ
  dB_pos : 0 < dB
  unit_norm : unit ≫ D.adjoint unit = (dB : ℂ) • 𝟙 (𝟙_ C)
  neutral : sepMorW D mul unit self.map = ((dB : ℂ)⁻¹) • (D.adjoint unit ≫ unit)

namespace VacuumPassage

variable {D : MonoidalDagger C} (V : VacuumPassage D)

/-- The self-passage is an involution. -/
theorem self_invol : V.self.map ≫ V.self.map = 𝟙 (V.obj ⊗ V.obj) := by
  have h := V.self.unitary_left
  rwa [V.self_adjoint] at h

/-- The passage of `A` past `A ⊗ A`, the second factor first: `a ⊗ (b ⊗ b') ↦ (b ⊗ b') ⊗ a`. -/
abbrev passPair : V.obj ⊗ (V.obj ⊗ V.obj) ⟶ (V.obj ⊗ V.obj) ⊗ V.obj :=
  (α_ V.obj V.obj V.obj).inv ≫ (V.self.map ▷ V.obj) ≫ (α_ V.obj V.obj V.obj).hom ≫
    (V.obj ◁ V.self.map) ≫ (α_ V.obj V.obj V.obj).inv

/-- The unit passes `A` literally from the right. -/
theorem self_unit' :
    (ρ_ V.obj).inv ≫ (V.obj ◁ V.unit) ≫ V.self.map = (λ_ V.obj).inv ≫ (V.unit ▷ V.obj) := by
  have h : (λ_ V.obj).inv ≫ (V.unit ▷ V.obj) ≫ V.self.map = (ρ_ V.obj).inv ≫ (V.obj ◁ V.unit) :=
    V.self_unit
  rw [← Category.assoc, ← h]
  simp only [Category.assoc, V.self_invol, Category.comp_id]

/-- `A` passes a product of two factors of `A` as the cable of its passages through the factors. -/
theorem self_mul' : (V.obj ◁ V.mul) ≫ V.self.map = V.passPair ≫ (V.mul ▷ V.obj) := by
  have h : (V.mul ▷ V.obj) ≫ V.self.map = (α_ V.obj V.obj V.obj).hom ≫ (V.obj ◁ V.self.map) ≫
      (α_ V.obj V.obj V.obj).inv ≫ (V.self.map ▷ V.obj) ≫ (α_ V.obj V.obj V.obj).hom ≫
        (V.obj ◁ V.mul) := V.self_mul
  have key : V.passPair ≫ (V.mul ▷ V.obj) ≫ V.self.map = V.obj ◁ V.mul := by
    rw [h]
    simp only [passPair, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, V.self_invol, MonoidalCategory.whiskerLeft_id,
      Category.id_comp, Iso.hom_inv_id_assoc, ← MonoidalCategory.comp_whiskerRight_assoc, V.self_invol,
      MonoidalCategory.id_whiskerRight, Category.id_comp, Iso.inv_hom_id_assoc]
  rw [← key]
  simp only [Category.assoc, V.self_invol, Category.comp_id]

/-- `A` passes the coproduct: `s ≫ (m^* ▷ A) = (A ◁ m^*) ≫ passPair`. -/
theorem self_comul :
    V.self.map ≫ (D.adjoint V.mul ▷ V.obj) = (V.obj ◁ D.adjoint V.mul) ≫ V.passPair := by
  have h := congrArg D.adjoint V.self_mul
  simp only [D.adjoint_comp, D.adjoint_whiskerLeft, D.adjoint_whiskerRight, D.adjoint_associator,
    adjoint_associator_inv', V.self_adjoint, Category.assoc] at h
  simpa only [passPair, Category.assoc] using h

/-- **The cup passes literally** (the transport of the cup): `A` passes the two legs of `w = m^* η` as
the identity, `ρ⁻¹ (A ◁ w) passPair = λ⁻¹ (w ▷ A)`. -/
theorem cup_pass :
    (ρ_ V.obj).inv ≫ (V.obj ◁ (V.unit ≫ D.adjoint V.mul)) ≫ V.passPair =
      (λ_ V.obj).inv ≫ ((V.unit ≫ D.adjoint V.mul) ▷ V.obj) := by
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, ← V.self_comul, ← Category.assoc,
    ← Category.assoc, Category.assoc (ρ_ V.obj).inv, V.self_unit', Category.assoc,
    ← MonoidalCategory.comp_whiskerRight]

/-- The cup with its second leg passed through an input equals the input passed through its first leg:
`λ⁻¹ (w ▷ A) α (A ◁ s) = ρ⁻¹ (A ◁ w) α⁻¹ (s ▷ A) α`. -/
theorem cup_swap :
    (λ_ V.obj).inv ≫ ((V.unit ≫ D.adjoint V.mul) ▷ V.obj) ≫ (α_ V.obj V.obj V.obj).hom ≫
        (V.obj ◁ V.self.map) =
      (ρ_ V.obj).inv ≫ (V.obj ◁ (V.unit ≫ D.adjoint V.mul)) ≫ (α_ V.obj V.obj V.obj).inv ≫
        (V.self.map ▷ V.obj) ≫ (α_ V.obj V.obj V.obj).hom := by
  rw [← Category.assoc (λ_ V.obj).inv, ← V.cup_pass]
  simp only [passPair, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← MonoidalCategory.whiskerLeft_comp, V.self_invol, MonoidalCategory.whiskerLeft_id,
    Category.comp_id]

/-- The cup of the adjoint of a loop projection: the cup `w = m^* η` with `w^o = s w` inserted between
its legs, `s` on the two inner legs, and the counit of the product on the two outer legs. -/
def cupT : 𝟙_ C ⟶ V.obj ⊗ V.obj :=
  (V.unit ≫ D.adjoint V.mul) ≫ (V.obj ◁ (λ_ V.obj).inv) ≫
    (V.obj ◁ ((V.unit ≫ D.adjoint V.mul ≫ V.self.map) ▷ V.obj)) ≫
    (V.obj ◁ (α_ V.obj V.obj V.obj).hom) ≫ (α_ V.obj V.obj (V.obj ⊗ V.obj)).inv ≫
    ((V.obj ⊗ V.obj) ◁ V.self.map) ≫ ((V.mul ≫ D.adjoint V.unit) ▷ (V.obj ⊗ V.obj)) ≫
    (λ_ (V.obj ⊗ V.obj)).hom

end VacuumPassage

/-- **A bimodule over a vacuum with a passage natural for both actions** (Lemma 15.17): a bimodule `X`
over `A` whose two actions are dagger actions (their adjoints insert the coproduct of the unit), with a
unitary passage `c` of `A` through `X`, natural for the product and the unit of `A`, for the left action
(`A` passes `a ⊗ x` through `a` by `s`, then through `x`) and for the right action (`A` passes `x ⊗ a`
through `x`, then through `a` by `s`), and braided with `s`. -/
structure BlockBimodule {D : MonoidalDagger C} (V : VacuumPassage D) extends
    Bimodule D V.toFrobeniusAlgebra V.toFrobeniusAlgebra where
  left_adjoint : D.adjoint left = (λ_ obj).inv ≫ ((V.unit ≫ D.adjoint V.mul) ▷ obj) ≫
    (α_ V.obj V.obj obj).hom ≫ (V.obj ◁ left)
  right_adjoint : D.adjoint right = (ρ_ obj).inv ≫ (obj ◁ (V.unit ≫ D.adjoint V.mul)) ≫
    (α_ obj V.obj V.obj).inv ≫ (right ▷ V.obj)
  pass : Passage D V.obj obj
  pass_mul : pass.MulNatural V.toFrobeniusAlgebra
  pass_unit : pass.UnitFlip V.toFrobeniusAlgebra
  pass_left : (V.obj ◁ left) ≫ pass.map = (α_ V.obj V.obj obj).inv ≫ (V.self.map ▷ obj) ≫
    (α_ V.obj V.obj obj).hom ≫ (V.obj ◁ pass.map) ≫ (α_ V.obj obj V.obj).inv ≫ (left ▷ V.obj)
  pass_right : (V.obj ◁ right) ≫ pass.map = (α_ V.obj obj V.obj).inv ≫ (pass.map ▷ V.obj) ≫
    (α_ obj V.obj V.obj).hom ≫ (obj ◁ V.self.map) ≫ (α_ obj V.obj V.obj).inv ≫ (right ▷ V.obj)
  pass_braid : (V.self.map ▷ obj) ≫ (α_ V.obj V.obj obj).hom ≫ (V.obj ◁ pass.map) ≫
      (α_ V.obj obj V.obj).inv ≫ (pass.map ▷ V.obj) ≫ (α_ obj V.obj V.obj).hom =
    (α_ V.obj V.obj obj).hom ≫ (V.obj ◁ pass.map) ≫ (α_ V.obj obj V.obj).inv ≫
      (pass.map ▷ V.obj) ≫ (α_ obj V.obj V.obj).hom ≫ (obj ◁ V.self.map)

namespace BlockBimodule

variable {D : MonoidalDagger C} {V : VacuumPassage D} (X : BlockBimodule V)

/-- The right action after the passage, `κ = c ≫ ρ`: a left action of the opposite of `A`. -/
def cross : V.obj ⊗ X.obj ⟶ X.obj := X.pass.map ≫ X.right

/-- **The loop projection** (Lemma 15.17): the separability tensor `w = m^* η`, its second leg acting by
the right action after the passage and its first leg by the left action, `x ↦ w₁ · κ(w₂ ⊗ x)`. -/
def loopProj : X.obj ⟶ X.obj :=
  (λ_ X.obj).inv ≫ ((V.unit ≫ D.adjoint V.mul) ▷ X.obj) ≫ (α_ V.obj V.obj X.obj).hom ≫
    (V.obj ◁ X.cross) ≫ X.left

/-- The passage of `A ⊗ A` through `X`, the second factor first. -/
abbrev cable : (V.obj ⊗ V.obj) ⊗ X.obj ⟶ X.obj ⊗ (V.obj ⊗ V.obj) :=
  (α_ V.obj V.obj X.obj).hom ≫ (V.obj ◁ X.pass.map) ≫ (α_ V.obj X.obj V.obj).inv ≫
    (X.pass.map ▷ V.obj) ≫ (α_ X.obj V.obj V.obj).hom

/-- The passage of the bimodule is natural for the vacuum product, through the cable. -/
theorem pass_mul' : (V.mul ▷ X.obj) ≫ X.pass.map = X.cable ≫ (X.obj ◁ V.mul) := by
  have h : (V.mul ▷ X.obj) ≫ X.pass.map = (α_ V.obj V.obj X.obj).hom ≫ (V.obj ◁ X.pass.map) ≫
      (α_ V.obj X.obj V.obj).inv ≫ (X.pass.map ▷ V.obj) ≫ (α_ X.obj V.obj V.obj).hom ≫
        (X.obj ◁ V.mul) := X.pass_mul
  rw [h]
  simp only [cable, Category.assoc]

/-- The cable of the vacuum is a coisometry. -/
theorem cable_unitary : D.adjoint X.cable ≫ X.cable = 𝟙 _ := by
  simp only [cable, D.adjoint_comp, D.adjoint_whiskerLeft, D.adjoint_whiskerRight,
    D.adjoint_associator, adjoint_associator_inv', Category.assoc, Iso.inv_hom_id_assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, X.pass.unitary_right, MonoidalCategory.whiskerLeft_id,
    Category.id_comp, Iso.hom_inv_id_assoc, ← MonoidalCategory.comp_whiskerRight_assoc,
    X.pass.unitary_right, MonoidalCategory.id_whiskerRight, Category.id_comp, Iso.inv_hom_id]

/-- `c` passes the coproduct of `A` as the cable of its passages. -/
theorem pass_comul :
    X.pass.map ≫ (X.obj ◁ D.adjoint V.mul) = (D.adjoint V.mul ▷ X.obj) ≫ X.cable := by
  have ha : D.adjoint X.pass.map ≫ (D.adjoint V.mul ▷ X.obj) =
      (X.obj ◁ D.adjoint V.mul) ≫ D.adjoint X.cable := by
    have h := congrArg D.adjoint X.pass_mul'
    rw [D.adjoint_comp, D.adjoint_comp, D.adjoint_whiskerRight, D.adjoint_whiskerLeft] at h
    exact h
  calc X.pass.map ≫ (X.obj ◁ D.adjoint V.mul)
      = X.pass.map ≫ (X.obj ◁ D.adjoint V.mul) ≫ D.adjoint X.cable ≫ X.cable := by
        rw [X.cable_unitary, Category.comp_id]
    _ = X.pass.map ≫ D.adjoint X.pass.map ≫ (D.adjoint V.mul ▷ X.obj) ≫ X.cable := by
        rw [← Category.assoc (X.obj ◁ D.adjoint V.mul), ← ha, Category.assoc]
    _ = (D.adjoint V.mul ▷ X.obj) ≫ X.cable := by
        rw [← Category.assoc, X.pass.unitary_left, Category.id_comp]

/-- **The cup passes `X` literally** (the transport of the cup). -/
theorem cup_pass : (λ_ X.obj).inv ≫ ((V.unit ≫ D.adjoint V.mul) ▷ X.obj) ≫ X.cable =
    (ρ_ X.obj).inv ≫ (X.obj ◁ (V.unit ≫ D.adjoint V.mul)) := by
  have hu : (λ_ X.obj).inv ≫ (V.unit ▷ X.obj) ≫ X.pass.map = (ρ_ X.obj).inv ≫ (X.obj ◁ V.unit) :=
    X.pass_unit
  rw [MonoidalCategory.comp_whiskerRight, Category.assoc, ← X.pass_comul, ← Category.assoc,
    ← Category.assoc, Category.assoc (λ_ X.obj).inv, hu, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp]

/-- The cup with its legs exchanged by `s` passes `X` literally (the braid square). -/
theorem cup_self_pass :
    (λ_ X.obj).inv ≫ ((V.unit ≫ D.adjoint V.mul ≫ V.self.map) ▷ X.obj) ≫ X.cable =
      (ρ_ X.obj).inv ≫ (X.obj ◁ (V.unit ≫ D.adjoint V.mul ≫ V.self.map)) := by
  have hb : (V.self.map ▷ X.obj) ≫ X.cable = X.cable ≫ (X.obj ◁ V.self.map) := by
    simpa only [cable, Category.assoc] using X.pass_braid
  rw [show V.unit ≫ D.adjoint V.mul ≫ V.self.map = (V.unit ≫ D.adjoint V.mul) ≫ V.self.map from
      (Category.assoc _ _ _).symm, MonoidalCategory.comp_whiskerRight, Category.assoc, hb,
    ← Category.assoc, ← Category.assoc, Category.assoc (λ_ X.obj).inv, X.cup_pass, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp]

/-- **The mixed square**: the right action after the passage, applied after the left action, is the left
action applied after it, the two factors of `A` exchanged by `s`. -/
theorem mixed : (V.obj ◁ X.left) ≫ X.cross = (α_ V.obj V.obj X.obj).inv ≫ (V.self.map ▷ X.obj) ≫
    (α_ V.obj V.obj X.obj).hom ≫ (V.obj ◁ X.cross) ≫ X.left := by
  have hc : (X.left ▷ V.obj) ≫ X.right =
      (α_ V.obj X.obj V.obj).hom ≫ (V.obj ◁ X.right) ≫ X.left := by
    rw [← X.commute, Iso.hom_inv_id_assoc]
  simp only [cross]
  rw [← Category.assoc, X.pass_left]
  simp only [Category.assoc]
  rw [hc, Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]

/-- The passage of `A` through `κ(a ⊗ x)`: through `a` by `s`, then the cable through `x`. -/
theorem cross_pass : (V.obj ◁ X.cross) ≫ X.pass.map = (α_ V.obj V.obj X.obj).inv ≫
    (V.self.map ▷ X.obj) ≫ X.cable ≫ (α_ X.obj V.obj V.obj).inv ≫ (X.right ▷ V.obj) := by
  have hb : (V.self.map ▷ X.obj) ≫ X.cable = X.cable ≫ (X.obj ◁ V.self.map) := by
    simpa only [cable, Category.assoc] using X.pass_braid
  rw [← Category.assoc (V.self.map ▷ X.obj), hb]
  simp only [cross, cable, Category.assoc, MonoidalCategory.whiskerLeft_comp]
  rw [X.pass_right]
  simp only [Iso.inv_hom_id_assoc]

/-- The product of `A` before the right action after the passage: `κ(m(b ⊗ b') ⊗ x)` passes `x` through
`b'` and `b` and acts by both on the right. -/
theorem mul_cross : (V.mul ▷ X.obj) ≫ X.cross =
    X.cable ≫ (α_ X.obj V.obj V.obj).inv ≫ (X.right ▷ V.obj) ≫ X.right := by
  rw [cross, ← Category.assoc, X.pass_mul', Category.assoc, X.right_assoc]

/-- The left action after the projection, as the coproduct of the acting element: `a · Π(x)` is
`d₁ · κ(d₂ ⊗ x)` summed over the coproduct `m^*(a)`. -/
theorem left_loopProj_comul : (V.obj ◁ X.loopProj) ≫ X.left =
    (D.adjoint V.mul ▷ X.obj) ≫ (α_ V.obj V.obj X.obj).hom ≫ (V.obj ◁ X.cross) ≫ X.left := by
  have hl : (V.obj ◁ X.left) ≫ X.left = (α_ V.obj V.obj X.obj).inv ≫ (V.mul ▷ X.obj) ≫ X.left := by
    rw [X.left_assoc, Iso.inv_hom_id_assoc]
  have hcop := copUnit_right V.toFrobeniusAlgebra
  calc (V.obj ◁ X.loopProj) ≫ X.left
      = 𝟙 _ ⊗≫ (V.obj ◁ ((V.unit ≫ D.adjoint V.mul) ▷ X.obj)) ⊗≫
          ((V.obj ⊗ V.obj) ◁ X.cross) ⊗≫ (V.obj ◁ X.left) ≫ X.left := by
        unfold loopProj; monoidal
    _ = 𝟙 _ ⊗≫ (V.obj ◁ ((V.unit ≫ D.adjoint V.mul) ▷ X.obj)) ⊗≫
          ((V.obj ⊗ V.obj) ◁ X.cross) ≫ (V.mul ▷ X.obj) ≫ X.left := by
        rw [hl]; monoidal
    _ = 𝟙 _ ⊗≫ (V.obj ◁ ((V.unit ≫ D.adjoint V.mul) ▷ X.obj)) ⊗≫
          (V.mul ▷ (V.obj ⊗ X.obj)) ≫ (V.obj ◁ X.cross) ≫ X.left := by
        rw [← MonoidalCategory.whisker_exchange_assoc]
    _ = (((ρ_ V.obj).inv ≫ (V.obj ◁ (V.unit ≫ D.adjoint V.mul)) ≫ (α_ V.obj V.obj V.obj).inv ≫
          (V.mul ▷ V.obj)) ▷ X.obj) ⊗≫ (V.obj ◁ X.cross) ≫ X.left := by
        monoidal
    _ = (D.adjoint V.mul ▷ X.obj) ≫ (α_ V.obj V.obj X.obj).hom ≫ (V.obj ◁ X.cross) ≫ X.left := by
        rw [hcop]; monoidal

/-- **The left action on the range of the projection, through the passage** (Lemma 15.17):
`a · Π(x) = Π(x₁) · a₁` with `c(a ⊗ x) = x₁ ⊗ a₁`. -/
theorem left_loopProj : (V.obj ◁ X.loopProj) ≫ X.left =
    X.pass.map ≫ (X.loopProj ▷ V.obj) ≫ X.right := by
  have hcop := copUnit_left V.toFrobeniusAlgebra
  have hc : (V.obj ◁ X.right) ≫ X.left =
      (α_ V.obj X.obj V.obj).inv ≫ (X.left ▷ V.obj) ≫ X.right := X.commute.symm
  rw [X.left_loopProj_comul, ← hcop]
  calc (((λ_ V.obj).inv ≫ ((V.unit ≫ D.adjoint V.mul) ▷ V.obj) ≫ (α_ V.obj V.obj V.obj).hom ≫
          (V.obj ◁ V.mul)) ▷ X.obj) ≫ (α_ V.obj V.obj X.obj).hom ≫ (V.obj ◁ X.cross) ≫ X.left
      = 𝟙 _ ⊗≫ ((V.unit ≫ D.adjoint V.mul) ▷ (V.obj ⊗ X.obj)) ⊗≫
          (V.obj ◁ ((V.mul ▷ X.obj) ≫ X.cross)) ≫ X.left := by
        monoidal
    _ = 𝟙 _ ⊗≫ ((V.unit ≫ D.adjoint V.mul) ▷ (V.obj ⊗ X.obj)) ⊗≫
          (V.obj ◁ (X.cable ≫ (α_ X.obj V.obj V.obj).inv ≫ (X.right ▷ V.obj))) ≫
            (V.obj ◁ X.right) ≫ X.left := by
        rw [X.mul_cross]; simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = 𝟙 _ ⊗≫ (((V.unit ≫ D.adjoint V.mul) ▷ (V.obj ⊗ X.obj)) ≫
          ((V.obj ⊗ V.obj) ◁ X.pass.map)) ⊗≫ (V.obj ◁ (X.pass.map ▷ V.obj)) ⊗≫
            (V.obj ◁ (X.right ▷ V.obj)) ⊗≫ (X.left ▷ V.obj) ≫ X.right := by
        rw [hc]; monoidal
    _ = 𝟙 _ ⊗≫ ((𝟙_ C ◁ X.pass.map) ≫ ((V.unit ≫ D.adjoint V.mul) ▷ (X.obj ⊗ V.obj))) ⊗≫
          (V.obj ◁ (X.pass.map ▷ V.obj)) ⊗≫ (V.obj ◁ (X.right ▷ V.obj)) ⊗≫
            (X.left ▷ V.obj) ≫ X.right := by
        rw [← MonoidalCategory.whisker_exchange]
    _ = X.pass.map ≫ (X.loopProj ▷ V.obj) ≫ X.right := by
        unfold loopProj cross; monoidal

/-- **`L(X)` reduces the passage** (for Lemma 15.17; moving another vacuum strand past `P_w` gives `P_w` on the
far side: move it past the two actions by naturality, exchange the passages by the braid equation and use naturality
of `w`): the projection commutes with the passage of `A`. -/
theorem loopProj_passage : (V.obj ◁ X.loopProj) ≫ X.pass.map = X.pass.map ≫ (X.loopProj ▷ V.obj) := by
  have hcup := V.cup_pass
  calc (V.obj ◁ X.loopProj) ≫ X.pass.map
      = ((V.obj ◁ (λ_ X.obj).inv) ≫ (V.obj ◁ ((V.unit ≫ D.adjoint V.mul) ▷ X.obj)) ≫
          (V.obj ◁ (α_ V.obj V.obj X.obj).hom) ≫ (V.obj ◁ (V.obj ◁ X.cross))) ≫
            (V.obj ◁ X.left) ≫ X.pass.map := by
        unfold loopProj; simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = 𝟙 _ ⊗≫ (V.obj ◁ ((V.unit ≫ D.adjoint V.mul) ▷ X.obj)) ⊗≫
          (((V.obj ⊗ V.obj) ◁ X.cross) ≫ (V.self.map ▷ X.obj)) ⊗≫ (V.obj ◁ X.pass.map) ⊗≫
            (X.left ▷ V.obj) := by
        rw [X.pass_left]; monoidal
    _ = 𝟙 _ ⊗≫ (V.obj ◁ ((V.unit ≫ D.adjoint V.mul) ▷ X.obj)) ⊗≫
          ((V.self.map ▷ (V.obj ⊗ X.obj)) ≫ ((V.obj ⊗ V.obj) ◁ X.cross)) ⊗≫
            (V.obj ◁ X.pass.map) ⊗≫ (X.left ▷ V.obj) := by
        rw [← MonoidalCategory.whisker_exchange]
    _ = 𝟙 _ ⊗≫ (V.obj ◁ ((V.unit ≫ D.adjoint V.mul) ▷ X.obj)) ⊗≫
          (V.self.map ▷ (V.obj ⊗ X.obj)) ⊗≫ (V.obj ◁ ((V.obj ◁ X.cross) ≫ X.pass.map)) ⊗≫
            (X.left ▷ V.obj) := by
        monoidal
    _ = ((((ρ_ V.obj).inv ≫ (V.obj ◁ (V.unit ≫ D.adjoint V.mul)) ≫ V.passPair) ▷ X.obj) ⊗≫
          (V.obj ◁ X.cable) ⊗≫ (V.obj ◁ (X.right ▷ V.obj)) ⊗≫ (X.left ▷ V.obj)) := by
        rw [X.cross_pass]; unfold VacuumPassage.passPair; monoidal
    _ = 𝟙 _ ⊗≫ (((V.unit ≫ D.adjoint V.mul) ▷ (V.obj ⊗ X.obj)) ≫
          ((V.obj ⊗ V.obj) ◁ X.pass.map)) ⊗≫ (V.obj ◁ (X.pass.map ▷ V.obj)) ⊗≫
            (V.obj ◁ (X.right ▷ V.obj)) ⊗≫ (X.left ▷ V.obj) := by
        rw [hcup]; unfold cable; monoidal
    _ = 𝟙 _ ⊗≫ ((𝟙_ C ◁ X.pass.map) ≫ ((V.unit ≫ D.adjoint V.mul) ▷ (X.obj ⊗ V.obj))) ⊗≫
          (V.obj ◁ (X.pass.map ▷ V.obj)) ⊗≫ (V.obj ◁ (X.right ▷ V.obj)) ⊗≫ (X.left ▷ V.obj) := by
        rw [← MonoidalCategory.whisker_exchange]
    _ = X.pass.map ≫ (X.loopProj ▷ V.obj) := by
        unfold loopProj cross; monoidal

/-- **The range of the projection is crossed-central** (Lemma 15.17): on it the left action equals the right
action after the passage. -/
theorem loopProj_crossed : (V.obj ◁ X.loopProj) ≫ X.left = (V.obj ◁ X.loopProj) ≫ X.cross := by
  rw [X.left_loopProj, cross, show (V.obj ◁ X.loopProj) ≫ X.pass.map ≫ X.right =
    ((V.obj ◁ X.loopProj) ≫ X.pass.map) ≫ X.right from (Category.assoc _ _ _).symm,
    X.loopProj_passage, Category.assoc]

/-- **A crossed-central map is fixed by the projection** (for Lemma 15.17; on an equalizing input
`x`, `P_t x = m(t) · x` for every `t`, and since `mw = η` this gives the range and idempotence
assertions). -/
theorem comp_loopProj_of_crossed {Y : C} (f : Y ⟶ X.obj)
    (hf : (V.obj ◁ f) ≫ X.left = (V.obj ◁ f) ≫ X.cross) : f ≫ X.loopProj = f := by
  have hl : (V.obj ◁ X.left) ≫ X.left = (α_ V.obj V.obj X.obj).inv ≫ (V.mul ▷ X.obj) ≫ X.left := by
    rw [X.left_assoc, Iso.inv_hom_id_assoc]
  have hw : V.unit ≫ D.adjoint V.mul ≫ V.mul = V.unit := by rw [V.special, Category.comp_id]
  have hu : (λ_ X.obj).inv ≫ (V.unit ▷ X.obj) ≫ X.left = 𝟙 X.obj := X.left_unit
  calc f ≫ X.loopProj
      = 𝟙 _ ⊗≫ ((𝟙_ C ◁ f) ≫ ((V.unit ≫ D.adjoint V.mul) ▷ X.obj)) ⊗≫ (V.obj ◁ X.cross) ≫
          X.left := by
        unfold loopProj; monoidal
    _ = 𝟙 _ ⊗≫ (((V.unit ≫ D.adjoint V.mul) ▷ Y) ≫ ((V.obj ⊗ V.obj) ◁ f)) ⊗≫
          (V.obj ◁ X.cross) ≫ X.left := by
        rw [MonoidalCategory.whisker_exchange]
    _ = 𝟙 _ ⊗≫ ((V.unit ≫ D.adjoint V.mul) ▷ Y) ⊗≫ (V.obj ◁ ((V.obj ◁ f) ≫ X.cross)) ≫
          X.left := by
        monoidal
    _ = 𝟙 _ ⊗≫ ((V.unit ≫ D.adjoint V.mul) ▷ Y) ⊗≫ ((V.obj ⊗ V.obj) ◁ f) ⊗≫
          (V.obj ◁ X.left) ≫ X.left := by
        rw [← hf]; monoidal
    _ = 𝟙 _ ⊗≫ ((V.unit ≫ D.adjoint V.mul) ▷ Y) ⊗≫
          (((V.obj ⊗ V.obj) ◁ f) ≫ (V.mul ▷ X.obj)) ≫ X.left := by
        rw [hl]; monoidal
    _ = 𝟙 _ ⊗≫ ((V.unit ≫ D.adjoint V.mul) ▷ Y) ⊗≫ ((V.mul ▷ Y) ≫ (V.obj ◁ f)) ≫ X.left := by
        rw [MonoidalCategory.whisker_exchange]
    _ = 𝟙 _ ⊗≫ (((V.unit ≫ D.adjoint V.mul ≫ V.mul) ▷ Y) ≫ (V.obj ◁ f)) ≫ X.left := by
        monoidal
    _ = 𝟙 _ ⊗≫ ((𝟙_ C ◁ f) ≫ (V.unit ▷ X.obj)) ≫ X.left := by
        rw [hw, MonoidalCategory.whisker_exchange]
    _ = f ≫ (λ_ X.obj).inv ≫ (V.unit ▷ X.obj) ≫ X.left := by
        monoidal
    _ = f := by rw [hu, Category.comp_id]

/-- **Crossed centrality is the fixed-point condition of the projection** (Lemma 15.17). -/
theorem comp_loopProj_eq_iff {Y : C} (f : Y ⟶ X.obj) :
    f ≫ X.loopProj = f ↔ (V.obj ◁ f) ≫ X.left = (V.obj ◁ f) ≫ X.cross := by
  constructor
  · intro h
    rw [← h, MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc, X.loopProj_crossed]
  · exact X.comp_loopProj_of_crossed f

/-- **The projection is idempotent.** -/
theorem loopProj_idem : X.loopProj ≫ X.loopProj = X.loopProj :=
  X.comp_loopProj_of_crossed _ X.loopProj_crossed

/-- The crossed projection formed with an arbitrary cup `t : 1 ⟶ A ⊗ A` in place of `m^* η`. -/
def crossProj (t : 𝟙_ C ⟶ V.obj ⊗ V.obj) : X.obj ⟶ X.obj :=
  (λ_ X.obj).inv ≫ (t ▷ X.obj) ≫ (α_ V.obj V.obj X.obj).hom ≫ (V.obj ◁ X.cross) ≫ X.left

/-- On a crossed-central map the crossed projection formed with `t` acts by the product of `t`. -/
theorem comp_crossProj_of_crossed (t : 𝟙_ C ⟶ V.obj ⊗ V.obj) {Y : C} (f : Y ⟶ X.obj)
    (hf : (V.obj ◁ f) ≫ X.left = (V.obj ◁ f) ≫ X.cross) :
    f ≫ X.crossProj t = f ≫ (λ_ X.obj).inv ≫ ((t ≫ V.mul) ▷ X.obj) ≫ X.left := by
  have hl : (V.obj ◁ X.left) ≫ X.left = (α_ V.obj V.obj X.obj).inv ≫ (V.mul ▷ X.obj) ≫ X.left := by
    rw [X.left_assoc, Iso.inv_hom_id_assoc]
  calc f ≫ X.crossProj t
      = 𝟙 _ ⊗≫ ((𝟙_ C ◁ f) ≫ (t ▷ X.obj)) ⊗≫ (V.obj ◁ X.cross) ≫ X.left := by
        unfold crossProj; monoidal
    _ = 𝟙 _ ⊗≫ ((t ▷ Y) ≫ ((V.obj ⊗ V.obj) ◁ f)) ⊗≫ (V.obj ◁ X.cross) ≫ X.left := by
        rw [MonoidalCategory.whisker_exchange]
    _ = 𝟙 _ ⊗≫ (t ▷ Y) ⊗≫ (V.obj ◁ ((V.obj ◁ f) ≫ X.cross)) ≫ X.left := by
        monoidal
    _ = 𝟙 _ ⊗≫ (t ▷ Y) ⊗≫ ((V.obj ⊗ V.obj) ◁ f) ⊗≫ (V.obj ◁ X.left) ≫ X.left := by
        rw [← hf]; monoidal
    _ = 𝟙 _ ⊗≫ (t ▷ Y) ⊗≫ (((V.obj ⊗ V.obj) ◁ f) ≫ (V.mul ▷ X.obj)) ≫ X.left := by
        rw [hl]; monoidal
    _ = 𝟙 _ ⊗≫ (t ▷ Y) ⊗≫ ((V.mul ▷ Y) ≫ (V.obj ◁ f)) ≫ X.left := by
        rw [MonoidalCategory.whisker_exchange]
    _ = 𝟙 _ ⊗≫ (((t ≫ V.mul) ▷ Y) ≫ (V.obj ◁ f)) ≫ X.left := by
        monoidal
    _ = 𝟙 _ ⊗≫ ((𝟙_ C ◁ f) ≫ ((t ≫ V.mul) ▷ X.obj)) ≫ X.left := by
        rw [MonoidalCategory.whisker_exchange]
    _ = f ≫ (λ_ X.obj).inv ≫ ((t ≫ V.mul) ▷ X.obj) ≫ X.left := by
        monoidal

/-- **The adjoint of the right action after the passage** (Lemma 15.17: `(ρ c)^* = (1 ⊗ ρ c)(w^o ⊗
1_X)`, with `w^o = s w`): the converted action is a dagger action of the opposite. -/
theorem cross_adjoint : D.adjoint X.cross = (λ_ X.obj).inv ≫
    ((V.unit ≫ D.adjoint V.mul ≫ V.self.map) ▷ X.obj) ≫ (α_ V.obj V.obj X.obj).hom ≫
      (V.obj ◁ X.cross) := by
  have step1 : ((α_ X.obj V.obj V.obj).hom ≫ (X.obj ◁ V.self.map) ≫ (α_ X.obj V.obj V.obj).inv ≫
      (D.adjoint X.pass.map ▷ V.obj) ≫ (α_ V.obj X.obj V.obj).hom) ≫ (V.obj ◁ X.right) ≫
        X.pass.map = X.right ▷ V.obj := by
    rw [X.pass_right]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← MonoidalCategory.comp_whiskerRight_assoc, X.pass.unitary_right,
      MonoidalCategory.id_whiskerRight, Category.id_comp, Iso.inv_hom_id_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, V.self_invol, MonoidalCategory.whiskerLeft_id,
      Category.id_comp, Iso.hom_inv_id_assoc]
  have step2 : (X.right ▷ V.obj) ≫ D.adjoint X.pass.map =
      (α_ X.obj V.obj V.obj).hom ≫ (X.obj ◁ V.self.map) ≫ (α_ X.obj V.obj V.obj).inv ≫
        (D.adjoint X.pass.map ▷ V.obj) ≫ (α_ V.obj X.obj V.obj).hom ≫ (V.obj ◁ X.right) := by
    rw [← step1]
    simp only [Category.assoc, X.pass.unitary_left, Category.comp_id]
  have hcup := X.cup_self_pass
  have hcc : X.cable ≫ (α_ X.obj V.obj V.obj).inv ≫ (D.adjoint X.pass.map ▷ V.obj) =
      (α_ V.obj V.obj X.obj).hom ≫ (V.obj ◁ X.pass.map) ≫ (α_ V.obj X.obj V.obj).inv := by
    simp only [cable, Category.assoc, Iso.hom_inv_id_assoc]
    rw [← MonoidalCategory.comp_whiskerRight, X.pass.unitary_left, MonoidalCategory.id_whiskerRight,
      Category.comp_id]
  calc D.adjoint X.cross
      = (ρ_ X.obj).inv ≫ (X.obj ◁ (V.unit ≫ D.adjoint V.mul)) ≫ (α_ X.obj V.obj V.obj).inv ≫
          (X.right ▷ V.obj) ≫ D.adjoint X.pass.map := by
        rw [cross, D.adjoint_comp, X.right_adjoint]; simp only [Category.assoc]
    _ = ((ρ_ X.obj).inv ≫ (X.obj ◁ (V.unit ≫ D.adjoint V.mul ≫ V.self.map))) ≫
          (α_ X.obj V.obj V.obj).inv ≫ (D.adjoint X.pass.map ▷ V.obj) ≫
            (α_ V.obj X.obj V.obj).hom ≫ (V.obj ◁ X.right) := by
        rw [step2]; simp only [Category.assoc, Iso.inv_hom_id_assoc,
          ← MonoidalCategory.whiskerLeft_comp_assoc]
    _ = (λ_ X.obj).inv ≫ ((V.unit ≫ D.adjoint V.mul ≫ V.self.map) ▷ X.obj) ≫
          (X.cable ≫ (α_ X.obj V.obj V.obj).inv ≫ (D.adjoint X.pass.map ▷ V.obj)) ≫
            (α_ V.obj X.obj V.obj).hom ≫ (V.obj ◁ X.right) := by
        rw [← hcup]; simp only [Category.assoc]
    _ = (λ_ X.obj).inv ≫ ((V.unit ≫ D.adjoint V.mul ≫ V.self.map) ▷ X.obj) ≫
          (α_ V.obj V.obj X.obj).hom ≫ (V.obj ◁ X.cross) := by
        rw [hcc]; simp only [cross, Category.assoc, Iso.inv_hom_id_assoc,
          MonoidalCategory.whiskerLeft_comp]

/-- **The adjoint of the loop projection is the crossed projection of `cupT`**: the left action of the
first leg of `w`, the converted action of `w^o` (`cross_adjoint`) and the mixed square. -/
theorem adjoint_loopProj_eq : D.adjoint X.loopProj = X.crossProj V.cupT := by
  have hl := X.left_adjoint
  have hk := X.cross_adjoint
  calc D.adjoint X.loopProj
      = D.adjoint X.left ≫ (V.obj ◁ D.adjoint X.cross) ≫ (α_ V.obj V.obj X.obj).inv ≫
          ((V.mul ≫ D.adjoint V.unit) ▷ X.obj) ≫ (λ_ X.obj).hom := by
        simp only [loopProj, D.adjoint_comp, D.adjoint_whiskerLeft, D.adjoint_whiskerRight,
          D.adjoint_associator, adjoint_leftUnitor_inv', D.adjoint_adjoint, Category.assoc]
    _ = 𝟙 _ ⊗≫ ((V.unit ≫ D.adjoint V.mul) ▷ X.obj) ⊗≫
          (V.obj ◁ ((𝟙_ C ◁ X.left) ≫ ((V.unit ≫ D.adjoint V.mul ≫ V.self.map) ▷ X.obj))) ⊗≫
          (V.obj ◁ V.obj ◁ X.cross) ⊗≫ ((V.mul ≫ D.adjoint V.unit) ▷ X.obj) ⊗≫ 𝟙 _ := by
        rw [hl, hk]; monoidal
    _ = 𝟙 _ ⊗≫ ((V.unit ≫ D.adjoint V.mul) ▷ X.obj) ⊗≫
          (V.obj ◁ (((V.unit ≫ D.adjoint V.mul ≫ V.self.map) ▷ (V.obj ⊗ X.obj)) ≫
            ((V.obj ⊗ V.obj) ◁ X.left))) ⊗≫
          (V.obj ◁ V.obj ◁ X.cross) ⊗≫ ((V.mul ≫ D.adjoint V.unit) ▷ X.obj) ⊗≫ 𝟙 _ := by
        rw [MonoidalCategory.whisker_exchange]
    _ = 𝟙 _ ⊗≫ ((V.unit ≫ D.adjoint V.mul) ▷ X.obj) ⊗≫
          (V.obj ◁ ((V.unit ≫ D.adjoint V.mul ≫ V.self.map) ▷ (V.obj ⊗ X.obj))) ⊗≫
          (V.obj ◁ V.obj ◁ ((V.obj ◁ X.left) ≫ X.cross)) ⊗≫
          ((V.mul ≫ D.adjoint V.unit) ▷ X.obj) ⊗≫ 𝟙 _ := by
        monoidal
    _ = 𝟙 _ ⊗≫ ((V.unit ≫ D.adjoint V.mul) ▷ X.obj) ⊗≫
          (V.obj ◁ ((V.unit ≫ D.adjoint V.mul ≫ V.self.map) ▷ (V.obj ⊗ X.obj))) ⊗≫
          (V.obj ◁ V.obj ◁ (V.self.map ▷ X.obj)) ⊗≫
          (((V.obj ⊗ V.obj) ◁ ((V.obj ◁ X.cross) ≫ X.left)) ≫
            ((V.mul ≫ D.adjoint V.unit) ▷ X.obj)) ⊗≫ 𝟙 _ := by
        rw [X.mixed]; monoidal
    _ = 𝟙 _ ⊗≫ ((V.unit ≫ D.adjoint V.mul) ▷ X.obj) ⊗≫
          (V.obj ◁ ((V.unit ≫ D.adjoint V.mul ≫ V.self.map) ▷ (V.obj ⊗ X.obj))) ⊗≫
          (V.obj ◁ V.obj ◁ (V.self.map ▷ X.obj)) ⊗≫
          (((V.mul ≫ D.adjoint V.unit) ▷ (V.obj ⊗ (V.obj ⊗ X.obj))) ≫
            (𝟙_ C ◁ ((V.obj ◁ X.cross) ≫ X.left))) ⊗≫ 𝟙 _ := by
        rw [MonoidalCategory.whisker_exchange]
    _ = X.crossProj V.cupT := by
        unfold crossProj VacuumPassage.cupT; monoidal

end BlockBimodule

namespace VacuumPassage

variable {D : MonoidalDagger C} (V : VacuumPassage D)

/-- **The regular bimodule** of a vacuum: `A` acting on itself on both sides, passed by its
self-passage. -/
abbrev regular : BlockBimodule V where
  obj := V.obj
  left := V.mul
  right := V.mul
  left_assoc := V.mul_assoc
  left_unit := V.unit_mul
  right_assoc := by rw [V.mul_assoc, Iso.inv_hom_id_assoc]
  right_unit := V.mul_unit
  commute := by rw [V.mul_assoc, Iso.inv_hom_id_assoc]
  left_adjoint := (copUnit_left V.toFrobeniusAlgebra).symm
  right_adjoint := (copUnit_right V.toFrobeniusAlgebra).symm
  pass := V.self
  pass_mul := V.self_mul
  pass_unit := V.self_unit
  pass_left := by rw [V.self_mul']; simp only [passPair, Category.assoc]
  pass_right := by rw [V.self_mul']; simp only [passPair, Category.assoc]
  pass_braid := V.self_braid

/-- The loop projection of the regular bimodule is the separability projection. -/
theorem regular_loopProj : V.regular.loopProj = sepMorW D V.mul V.unit V.self.map := rfl

/-- The crossed projection of the regular bimodule formed with a cup `t`: `a ↦ t₁ · m(s(t₂ ⊗ a))`. -/
theorem regular_crossProj (t : 𝟙_ C ⟶ V.obj ⊗ V.obj) : V.regular.crossProj t =
    (λ_ V.obj).inv ≫ (t ▷ V.obj) ≫ (α_ V.obj V.obj V.obj).hom ≫ (V.obj ◁ (V.self.map ≫ V.mul)) ≫
      V.mul := rfl

/-- The unit is crossed-central in the regular bimodule. -/
theorem regular_unit_crossed :
    (V.obj ◁ V.unit) ≫ V.regular.left = (V.obj ◁ V.unit) ≫ V.regular.cross := by
  have h1 : (V.obj ◁ V.unit) ≫ V.mul = (ρ_ V.obj).hom := by
    calc (V.obj ◁ V.unit) ≫ V.mul = (ρ_ V.obj).hom ≫ ((ρ_ V.obj).inv ≫ (V.obj ◁ V.unit) ≫ V.mul) := by
          rw [Iso.hom_inv_id_assoc]
      _ = (ρ_ V.obj).hom := by rw [V.mul_unit, Category.comp_id]
  have h2 : (V.obj ◁ V.unit) ≫ V.self.map = (ρ_ V.obj).hom ≫ (λ_ V.obj).inv ≫ (V.unit ▷ V.obj) := by
    calc (V.obj ◁ V.unit) ≫ V.self.map =
          (ρ_ V.obj).hom ≫ ((ρ_ V.obj).inv ≫ (V.obj ◁ V.unit) ≫ V.self.map) := by
          rw [Iso.hom_inv_id_assoc]
      _ = (ρ_ V.obj).hom ≫ (λ_ V.obj).inv ≫ (V.unit ▷ V.obj) := by rw [V.self_unit']
  change (V.obj ◁ V.unit) ≫ V.mul = (V.obj ◁ V.unit) ≫ V.self.map ≫ V.mul
  rw [h1, ← Category.assoc, h2, Category.assoc, Category.assoc, V.unit_mul, Category.comp_id]

/-- The unit followed by the left product with a point `t` is `t`. -/
theorem unit_point_mul (t : 𝟙_ C ⟶ V.obj) : V.unit ≫ (λ_ V.obj).inv ≫ (t ▷ V.obj) ≫ V.mul = t := by
  calc V.unit ≫ (λ_ V.obj).inv ≫ (t ▷ V.obj) ≫ V.mul
      = 𝟙 _ ⊗≫ ((𝟙_ C ◁ V.unit) ≫ (t ▷ V.obj)) ⊗≫ V.mul := by monoidal
    _ = 𝟙 _ ⊗≫ ((t ▷ 𝟙_ C) ≫ (V.obj ◁ V.unit)) ⊗≫ V.mul := by
        rw [MonoidalCategory.whisker_exchange]
    _ = t ≫ (ρ_ V.obj).inv ≫ (V.obj ◁ V.unit) ≫ V.mul := by monoidal
    _ = t := by rw [V.mul_unit, Category.comp_id]

/-- On the unit, the crossed projection of the regular bimodule formed with `t` is the product of
`t`. -/
theorem unit_regular_crossProj (t : 𝟙_ C ⟶ V.obj ⊗ V.obj) :
    V.unit ≫ V.regular.crossProj t = t ≫ V.mul := by
  rw [V.regular.comp_crossProj_of_crossed t V.unit V.regular_unit_crossed]
  exact V.unit_point_mul _

/-- **The product of the adjoint cup is the unit** when the separability projection is self-adjoint:
the regular bimodule's projection then fixes the unit, which is crossed-central, and the adjoint acts on
the unit by `cupT ≫ m`. -/
theorem cupT_mul
    (hZ : D.adjoint (sepMorW D V.mul V.unit V.self.map) = sepMorW D V.mul V.unit V.self.map) :
    V.cupT ≫ V.mul = V.unit := by
  have h1 : V.unit ≫ D.adjoint V.regular.loopProj = V.cupT ≫ V.mul := by
    rw [V.regular.adjoint_loopProj_eq]
    exact V.unit_regular_crossProj _
  have h2 : V.unit ≫ D.adjoint V.regular.loopProj = V.unit := by
    rw [V.regular_loopProj, hZ, ← V.regular_loopProj]
    exact V.regular.comp_loopProj_of_crossed V.unit V.regular_unit_crossed
  rw [← h1, h2]

end VacuumPassage

namespace VacuumBlock

variable {D : MonoidalDagger C} (V : VacuumBlock D)

/-- The separability projection of a vacuum block is self-adjoint (the neutral identity). -/
theorem centre_adjoint :
    D.adjoint (sepMorW D V.mul V.unit V.self.map) = sepMorW D V.mul V.unit V.self.map := by
  have hc : (starRingEnd ℂ) ((V.dB : ℂ)⁻¹) = ((V.dB : ℂ)⁻¹) := by
    rw [map_inv₀, Complex.conj_ofReal]
  rw [V.neutral, map_smulₛₗ, hc, D.adjoint_comp, D.adjoint_adjoint]

end VacuumBlock

namespace BlockBimodule

variable {D : MonoidalDagger C} {V : VacuumPassage D} (X : BlockBimodule V)

/-- The adjoint of the loop projection fixes every crossed-central map. -/
theorem comp_adjoint_loopProj_of_crossed
    (hZ : D.adjoint (sepMorW D V.mul V.unit V.self.map) = sepMorW D V.mul V.unit V.self.map)
    {Y : C} (f : Y ⟶ X.obj) (hf : (V.obj ◁ f) ≫ X.left = (V.obj ◁ f) ≫ X.cross) :
    f ≫ D.adjoint X.loopProj = f := by
  rw [X.adjoint_loopProj_eq, X.comp_crossProj_of_crossed _ f hf, V.cupT_mul hZ, X.left_unit,
    Category.comp_id]

/-- **The loop projection is self-adjoint** (Lemma 15.17: the projection onto `L(X)` is an orthogonal
projection) as soon as the separability projection of `A` is: `Π ≫ Π^* = Π` because the range of `Π` is
crossed-central, and `Π ≫ Π^*` is self-adjoint. -/
theorem adjoint_loopProj
    (hZ : D.adjoint (sepMorW D V.mul V.unit V.self.map) = sepMorW D V.mul V.unit V.self.map) :
    D.adjoint X.loopProj = X.loopProj := by
  have h : X.loopProj ≫ D.adjoint X.loopProj = X.loopProj :=
    X.comp_adjoint_loopProj_of_crossed hZ _ X.loopProj_crossed
  have h' := congrArg D.adjoint h
  rw [D.adjoint_comp, D.adjoint_adjoint] at h'
  exact h'.symm.trans h

/-- **The crossed projection of a product with a crossed-central factor**: for a crossed-central `f`
and a cup `t`, `t₁ · κ(t₂ ⊗ a · f) = (t₁ · m(s(t₂ ⊗ a))) · f`, the crossed projection of the regular
bimodule acting on the first factor. -/
theorem left_crossProj_of_crossed (t : 𝟙_ C ⟶ V.obj ⊗ V.obj) {Y : C} (f : Y ⟶ X.obj)
    (hf : (V.obj ◁ f) ≫ X.left = (V.obj ◁ f) ≫ X.cross) :
    (V.obj ◁ f) ≫ X.left ≫ X.crossProj t = (V.regular.crossProj t ▷ Y) ≫ (V.obj ◁ f) ≫ X.left := by
  have hl : (V.obj ◁ X.left) ≫ X.left = (α_ V.obj V.obj X.obj).inv ≫ (V.mul ▷ X.obj) ≫ X.left := by
    rw [X.left_assoc, Iso.inv_hom_id_assoc]
  calc (V.obj ◁ f) ≫ X.left ≫ X.crossProj t
      = 𝟙 _ ⊗≫ ((𝟙_ C ◁ ((V.obj ◁ f) ≫ X.left)) ≫ (t ▷ X.obj)) ⊗≫
          (V.obj ◁ X.cross) ≫ X.left := by
        unfold crossProj; monoidal
    _ = 𝟙 _ ⊗≫ ((t ▷ (V.obj ⊗ Y)) ≫
          ((V.obj ⊗ V.obj) ◁ ((V.obj ◁ f) ≫ X.left))) ⊗≫ (V.obj ◁ X.cross) ≫ X.left := by
        rw [MonoidalCategory.whisker_exchange]
    _ = 𝟙 _ ⊗≫ (t ▷ (V.obj ⊗ Y)) ⊗≫ (V.obj ◁ V.obj ◁ V.obj ◁ f) ⊗≫
          (V.obj ◁ ((V.obj ◁ X.left) ≫ X.cross)) ≫ X.left := by
        monoidal
    _ = 𝟙 _ ⊗≫ (t ▷ (V.obj ⊗ Y)) ⊗≫
          (V.obj ◁ (((V.obj ⊗ V.obj) ◁ f) ≫ (V.self.map ▷ X.obj))) ⊗≫
          (V.obj ◁ V.obj ◁ X.cross) ⊗≫ (V.obj ◁ X.left) ⊗≫ X.left := by
        rw [X.mixed]; monoidal
    _ = 𝟙 _ ⊗≫ (t ▷ (V.obj ⊗ Y)) ⊗≫
          (V.obj ◁ ((V.self.map ▷ Y) ≫ ((V.obj ⊗ V.obj) ◁ f))) ⊗≫
          (V.obj ◁ V.obj ◁ X.cross) ⊗≫ (V.obj ◁ X.left) ⊗≫ X.left := by
        rw [MonoidalCategory.whisker_exchange]
    _ = 𝟙 _ ⊗≫ (t ▷ (V.obj ⊗ Y)) ⊗≫ (V.obj ◁ (V.self.map ▷ Y)) ⊗≫
          (V.obj ◁ V.obj ◁ ((V.obj ◁ f) ≫ X.cross)) ⊗≫ (V.obj ◁ X.left) ⊗≫ X.left := by
        monoidal
    _ = 𝟙 _ ⊗≫ (t ▷ (V.obj ⊗ Y)) ⊗≫ (V.obj ◁ (V.self.map ▷ Y)) ⊗≫
          (V.obj ◁ ((V.obj ⊗ V.obj) ◁ f)) ⊗≫ (V.obj ◁ ((V.obj ◁ X.left) ≫ X.left)) ⊗≫
            X.left := by
        rw [← hf]; monoidal
    _ = 𝟙 _ ⊗≫ (t ▷ (V.obj ⊗ Y)) ⊗≫ (V.obj ◁ (V.self.map ▷ Y)) ⊗≫
          (V.obj ◁ (((V.obj ⊗ V.obj) ◁ f) ≫ (V.mul ▷ X.obj))) ⊗≫ (V.obj ◁ X.left) ⊗≫
            X.left := by
        rw [hl]; monoidal
    _ = 𝟙 _ ⊗≫ (t ▷ (V.obj ⊗ Y)) ⊗≫ (V.obj ◁ (V.self.map ▷ Y)) ⊗≫
          (V.obj ◁ ((V.mul ▷ Y) ≫ (V.obj ◁ f))) ⊗≫ (V.obj ◁ X.left) ⊗≫ X.left := by
        rw [MonoidalCategory.whisker_exchange]
    _ = 𝟙 _ ⊗≫ (t ▷ (V.obj ⊗ Y)) ⊗≫ (V.obj ◁ (V.self.map ▷ Y)) ⊗≫
          (V.obj ◁ (V.mul ▷ Y)) ⊗≫ (V.obj ◁ V.obj ◁ f) ⊗≫ ((V.obj ◁ X.left) ≫ X.left) := by
        monoidal
    _ = 𝟙 _ ⊗≫ (t ▷ (V.obj ⊗ Y)) ⊗≫ (V.obj ◁ (V.self.map ▷ Y)) ⊗≫
          (V.obj ◁ (V.mul ▷ Y)) ⊗≫ (((V.obj ⊗ V.obj) ◁ f) ≫ (V.mul ▷ X.obj)) ≫ X.left := by
        rw [hl]; monoidal
    _ = 𝟙 _ ⊗≫ (t ▷ (V.obj ⊗ Y)) ⊗≫ (V.obj ◁ (V.self.map ▷ Y)) ⊗≫
          (V.obj ◁ (V.mul ▷ Y)) ⊗≫ ((V.mul ▷ Y) ≫ (V.obj ◁ f)) ≫ X.left := by
        rw [MonoidalCategory.whisker_exchange]
    _ = (V.regular.crossProj t ▷ Y) ≫ (V.obj ◁ f) ≫ X.left := by
        rw [V.regular_crossProj]; monoidal

/-- **The projection of a product with a crossed-central factor**: for a crossed-central `f`,
`Π(a · f) = Π_A(a) · f`, `Π_A` the loop projection of the regular bimodule. -/
theorem left_loopProj_of_crossed {Y : C} (f : Y ⟶ X.obj)
    (hf : (V.obj ◁ f) ≫ X.left = (V.obj ◁ f) ≫ X.cross) :
    (V.obj ◁ f) ≫ X.left ≫ X.loopProj = (V.regular.loopProj ▷ Y) ≫ (V.obj ◁ f) ≫ X.left :=
  X.left_crossProj_of_crossed _ f hf

end BlockBimodule

namespace VacuumPassage

variable {D : MonoidalDagger C} (V : VacuumPassage D)

/-- The counit `η^*` of the coproduct, on the left. -/
theorem counit_left : D.adjoint V.mul ≫ (D.adjoint V.unit ▷ V.obj) ≫ (λ_ V.obj).hom = 𝟙 V.obj := by
  have h := congrArg D.adjoint V.unit_mul
  simp only [D.adjoint_comp, D.adjoint_whiskerRight, adjoint_leftUnitor_inv', D.adjoint_id,
    Category.assoc] at h
  exact h

/-- The counit `η^*` of the coproduct, on the right. -/
theorem counit_right : D.adjoint V.mul ≫ (V.obj ◁ D.adjoint V.unit) ≫ (ρ_ V.obj).hom = 𝟙 V.obj := by
  have h := congrArg D.adjoint V.mul_unit
  simp only [D.adjoint_comp, D.adjoint_whiskerLeft, adjoint_rightUnitor_inv', D.adjoint_id,
    Category.assoc] at h
  exact h

/-- **The snake identity** of the cup and the counit form: `w₁ · η^*(w₂ a) = a`. -/
theorem snake : (λ_ V.obj).inv ≫ ((V.unit ≫ D.adjoint V.mul) ▷ V.obj) ≫ (α_ V.obj V.obj V.obj).hom ≫
    (V.obj ◁ (V.mul ≫ D.adjoint V.unit)) ≫ (ρ_ V.obj).hom = 𝟙 V.obj := by
  rw [MonoidalCategory.whiskerLeft_comp, show (λ_ V.obj).inv ≫ ((V.unit ≫ D.adjoint V.mul) ▷ V.obj) ≫
      (α_ V.obj V.obj V.obj).hom ≫ ((V.obj ◁ V.mul) ≫ (V.obj ◁ D.adjoint V.unit)) ≫ (ρ_ V.obj).hom =
      ((λ_ V.obj).inv ≫ ((V.unit ≫ D.adjoint V.mul) ▷ V.obj) ≫ (α_ V.obj V.obj V.obj).hom ≫
        (V.obj ◁ V.mul)) ≫ (V.obj ◁ D.adjoint V.unit) ≫ (ρ_ V.obj).hom by simp only [Category.assoc],
    copUnit_left V.toFrobeniusAlgebra, V.counit_right]
/-- The cup followed by the counit on its first leg is the unit. -/
theorem cup_counit :
    V.unit ≫ D.adjoint V.mul ≫ (D.adjoint V.unit ▷ V.obj) ≫ (λ_ V.obj).hom = V.unit := by
  rw [V.counit_left, Category.comp_id]


/-- **The cup of the descent computation** (Lemma 15.17, surjectivity: the `C_a C_(a')^*` span `A`): the
cup `w`, a second cup `w'` placed after its second leg, `s` exchanging the second leg of `w` with the first
leg of `w'`, and two products, is the cup `w'` with the separability projection on its first leg. -/
theorem cup_descent : (V.unit ≫ D.adjoint V.mul) ≫
    (V.obj ◁ ((ρ_ V.obj).inv ≫ (V.obj ◁ (V.unit ≫ D.adjoint V.mul)) ≫ (α_ V.obj V.obj V.obj).inv ≫
      (V.self.map ▷ V.obj))) ≫ (V.obj ◁ (V.mul ▷ V.obj)) ≫
      (α_ V.obj V.obj V.obj).inv ≫ (V.mul ▷ V.obj) =
    (V.unit ≫ D.adjoint V.mul) ≫ (V.regular.loopProj ▷ V.obj) := by
  calc (V.unit ≫ D.adjoint V.mul) ≫
        (V.obj ◁ ((ρ_ V.obj).inv ≫ (V.obj ◁ (V.unit ≫ D.adjoint V.mul)) ≫ (α_ V.obj V.obj V.obj).inv ≫
          (V.self.map ▷ V.obj))) ≫ (V.obj ◁ (V.mul ▷ V.obj)) ≫
          (α_ V.obj V.obj V.obj).inv ≫ (V.mul ▷ V.obj)
      = 𝟙 _ ⊗≫ (((V.unit ≫ D.adjoint V.mul) ▷ 𝟙_ C) ≫
          ((V.obj ⊗ V.obj) ◁ (V.unit ≫ D.adjoint V.mul))) ⊗≫ (V.obj ◁ (V.self.map ▷ V.obj)) ⊗≫
          (V.obj ◁ (V.mul ▷ V.obj)) ⊗≫ (V.mul ▷ V.obj) := by
        monoidal
    _ = 𝟙 _ ⊗≫ ((𝟙_ C ◁ (V.unit ≫ D.adjoint V.mul)) ≫
          ((V.unit ≫ D.adjoint V.mul) ▷ (V.obj ⊗ V.obj))) ⊗≫ (V.obj ◁ (V.self.map ▷ V.obj)) ⊗≫
          (V.obj ◁ (V.mul ▷ V.obj)) ⊗≫ (V.mul ▷ V.obj) := by
        rw [← MonoidalCategory.whisker_exchange]
    _ = (V.unit ≫ D.adjoint V.mul) ≫ (V.regular.loopProj ▷ V.obj) := by
        rw [V.regular_loopProj]; unfold sepMorW; monoidal

end VacuumPassage

namespace VacuumBlock

variable {D : MonoidalDagger C} (V : VacuumBlock D)

end VacuumBlock

namespace BlockBimodule

variable {D : MonoidalDagger C} {V : VacuumPassage D} (X : BlockBimodule V)

/-- The crossed projection is homogeneous. -/
theorem crossProj_smul (c : ℂ) (t : 𝟙_ C ⟶ V.obj ⊗ V.obj) :
    X.crossProj (c • t) = c • X.crossProj t := by
  simp only [crossProj, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]

/-- **The surjectivity computation** (Lemma 15.17): `x ↦ w₁ · Π(w₂ · x)` is the crossed projection of
the cup `w` with the separability projection of `A` on its first leg. -/
theorem adjoint_left_loopProj_left_eq :
    D.adjoint X.left ≫ (V.obj ◁ X.loopProj) ≫ X.left =
      X.crossProj ((V.unit ≫ D.adjoint V.mul) ≫ (V.regular.loopProj ▷ V.obj)) := by
  have hl : (V.obj ◁ X.left) ≫ X.left = (α_ V.obj V.obj X.obj).inv ≫ (V.mul ▷ X.obj) ≫ X.left := by
    rw [X.left_assoc, Iso.inv_hom_id_assoc]
  have hcs := V.cup_swap
  have key : D.adjoint X.left ≫ (V.obj ◁ X.loopProj) ≫ X.left = X.crossProj
      ((V.unit ≫ D.adjoint V.mul) ≫
        (V.obj ◁ ((ρ_ V.obj).inv ≫ (V.obj ◁ (V.unit ≫ D.adjoint V.mul)) ≫ (α_ V.obj V.obj V.obj).inv ≫
          (V.self.map ▷ V.obj))) ≫ (V.obj ◁ (V.mul ▷ V.obj)) ≫
        (α_ V.obj V.obj V.obj).inv ≫ (V.mul ▷ V.obj)) := by
    calc D.adjoint X.left ≫ (V.obj ◁ X.loopProj) ≫ X.left
        = 𝟙 _ ⊗≫ ((V.unit ≫ D.adjoint V.mul) ▷ X.obj) ⊗≫
            (V.obj ◁ ((𝟙_ C ◁ X.left) ≫ ((V.unit ≫ D.adjoint V.mul) ▷ X.obj))) ⊗≫
            (V.obj ◁ V.obj ◁ X.cross) ⊗≫ (V.obj ◁ X.left) ⊗≫ X.left := by
          rw [X.left_adjoint]; unfold loopProj; monoidal
      _ = 𝟙 _ ⊗≫ ((V.unit ≫ D.adjoint V.mul) ▷ X.obj) ⊗≫
            (V.obj ◁ (((V.unit ≫ D.adjoint V.mul) ▷ (V.obj ⊗ X.obj)) ≫
              ((V.obj ⊗ V.obj) ◁ X.left))) ⊗≫
            (V.obj ◁ V.obj ◁ X.cross) ⊗≫ (V.obj ◁ X.left) ⊗≫ X.left := by
          rw [MonoidalCategory.whisker_exchange]
      _ = 𝟙 _ ⊗≫ ((V.unit ≫ D.adjoint V.mul) ▷ X.obj) ⊗≫
            (V.obj ◁ ((V.unit ≫ D.adjoint V.mul) ▷ (V.obj ⊗ X.obj))) ⊗≫
            (V.obj ◁ V.obj ◁ ((V.obj ◁ X.left) ≫ X.cross)) ⊗≫ (V.obj ◁ X.left) ⊗≫ X.left := by
          monoidal
      _ = 𝟙 _ ⊗≫ ((V.unit ≫ D.adjoint V.mul) ▷ X.obj) ⊗≫
            (V.obj ◁ (((λ_ V.obj).inv ≫ ((V.unit ≫ D.adjoint V.mul) ▷ V.obj) ≫
              (α_ V.obj V.obj V.obj).hom ≫ (V.obj ◁ V.self.map)) ▷ X.obj)) ⊗≫
            (V.obj ◁ V.obj ◁ V.obj ◁ X.cross) ⊗≫ (V.obj ◁ V.obj ◁ X.left) ⊗≫
            (V.obj ◁ X.left) ⊗≫ X.left := by
          rw [X.mixed]; monoidal
      _ = 𝟙 _ ⊗≫ ((V.unit ≫ D.adjoint V.mul) ▷ X.obj) ⊗≫
            (V.obj ◁ (((ρ_ V.obj).inv ≫ (V.obj ◁ (V.unit ≫ D.adjoint V.mul)) ≫
              (α_ V.obj V.obj V.obj).inv ≫ (V.self.map ▷ V.obj) ≫ (α_ V.obj V.obj V.obj).hom) ▷
                X.obj)) ⊗≫
            (V.obj ◁ V.obj ◁ V.obj ◁ X.cross) ⊗≫ (V.obj ◁ ((V.obj ◁ X.left) ≫ X.left)) ⊗≫
              X.left := by
          rw [hcs]; monoidal
      _ = 𝟙 _ ⊗≫ ((V.unit ≫ D.adjoint V.mul) ▷ X.obj) ⊗≫
            (V.obj ◁ (((ρ_ V.obj).inv ≫ (V.obj ◁ (V.unit ≫ D.adjoint V.mul)) ≫
              (α_ V.obj V.obj V.obj).inv ≫ (V.self.map ▷ V.obj) ≫ (α_ V.obj V.obj V.obj).hom) ▷
                X.obj)) ⊗≫
            (V.obj ◁ (((V.obj ⊗ V.obj) ◁ X.cross) ≫ (V.mul ▷ X.obj))) ⊗≫ (V.obj ◁ X.left) ⊗≫
              X.left := by
          rw [hl]; monoidal
      _ = 𝟙 _ ⊗≫ ((V.unit ≫ D.adjoint V.mul) ▷ X.obj) ⊗≫
            (V.obj ◁ (((ρ_ V.obj).inv ≫ (V.obj ◁ (V.unit ≫ D.adjoint V.mul)) ≫
              (α_ V.obj V.obj V.obj).inv ≫ (V.self.map ▷ V.obj) ≫ (α_ V.obj V.obj V.obj).hom) ▷
                X.obj)) ⊗≫
            (V.obj ◁ (((V.obj ⊗ V.obj) ◁ X.cross) ≫ (V.mul ▷ X.obj))) ⊗≫ ((V.obj ◁ X.left) ≫
              X.left) := by
          monoidal
      _ = 𝟙 _ ⊗≫ ((V.unit ≫ D.adjoint V.mul) ▷ X.obj) ⊗≫
            (V.obj ◁ (((ρ_ V.obj).inv ≫ (V.obj ◁ (V.unit ≫ D.adjoint V.mul)) ≫
              (α_ V.obj V.obj V.obj).inv ≫ (V.self.map ▷ V.obj) ≫ (α_ V.obj V.obj V.obj).hom) ▷
                X.obj)) ⊗≫
            (V.obj ◁ ((V.mul ▷ (V.obj ⊗ X.obj)) ≫ (V.obj ◁ X.cross))) ⊗≫
              (V.mul ▷ X.obj) ⊗≫ X.left := by
          rw [hl, MonoidalCategory.whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ ((V.unit ≫ D.adjoint V.mul) ▷ X.obj) ⊗≫
            (V.obj ◁ (((ρ_ V.obj).inv ≫ (V.obj ◁ (V.unit ≫ D.adjoint V.mul)) ≫
              (α_ V.obj V.obj V.obj).inv ≫ (V.self.map ▷ V.obj) ≫ (α_ V.obj V.obj V.obj).hom) ▷
                X.obj)) ⊗≫
            (V.obj ◁ (V.mul ▷ (V.obj ⊗ X.obj))) ⊗≫
              (((V.obj ⊗ V.obj) ◁ X.cross) ≫ (V.mul ▷ X.obj)) ≫ X.left := by
          monoidal
      _ = 𝟙 _ ⊗≫ ((V.unit ≫ D.adjoint V.mul) ▷ X.obj) ⊗≫
            (V.obj ◁ (((ρ_ V.obj).inv ≫ (V.obj ◁ (V.unit ≫ D.adjoint V.mul)) ≫
              (α_ V.obj V.obj V.obj).inv ≫ (V.self.map ▷ V.obj) ≫ (α_ V.obj V.obj V.obj).hom) ▷
                X.obj)) ⊗≫
            (V.obj ◁ (V.mul ▷ (V.obj ⊗ X.obj))) ⊗≫
              ((V.mul ▷ (V.obj ⊗ X.obj)) ≫ (V.obj ◁ X.cross)) ≫ X.left := by
          rw [MonoidalCategory.whisker_exchange]
      _ = _ := by
          unfold crossProj; monoidal
  rw [key, V.cup_descent]

end BlockBimodule

/-! ### The descent over a vacuum block -/

namespace BlockBimodule

variable {D : MonoidalDagger C} {V : VacuumBlock D} (X : BlockBimodule V.toVacuumPassage)

/-- **The descent map** of Lemma 15.17, `a ⊗ x ↦ d_B^(1/2) a · Π(x)`. -/
def descent : V.obj ⊗ X.obj ⟶ X.obj :=
  ((Real.sqrt V.dB : ℝ) : ℂ) • ((V.obj ◁ X.loopProj) ≫ X.left)

end BlockBimodule

end SymPlGH.Evaluation.Odd.Structure
