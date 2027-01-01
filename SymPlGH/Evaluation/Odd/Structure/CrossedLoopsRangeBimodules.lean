module

public import SymPlGH.Evaluation.Odd.Structure.CrossedLoopsRanges

/-!
# Bimodules over the vacuum on ranges of projections (Lemma 15.17)

Lemma 15.17, applied to the pieces
`p_i C_g p_i` of every grade and their sums. The pieces of the opened host are ranges of projections, and
their actions and passages are maps of the host supported on those ranges.

* `RangeBimodule B Y`: over a vacuum passage `B` on the range of `e` in `H` (`RangePassage`), a projection
  `q` of an object `Y`, a left action `H ⊗ Y ⟶ Y`, a right action `Y ⊗ H ⟶ Y` and a passage
  `H ⊗ Y ⟶ Y ⊗ H` supported on the ranges, with the laws of a `BlockBimodule` written on `H` and `Y`, the
  identities of the ranges being `e` and `q`.
* `RangeBimodule.toBlockBimodule`: the bimodule of the ranges over `B.toVacuumPassage`, on `rangeObj q`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.ComplexDagger SymPlGH.CompactOpening
open SymPlGH.Decision.Spaces.Pair (rangeObj)
open SymPlGH.Evaluation.Symmetric (sepMorW)
open RangeMaps

attribute [local instance] karoubiLinear
attribute [local instance] SymPlGH.IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

namespace RangePassage

variable {D : MonoidalDagger C} {H : C} (B : RangePassage D H)

/-- The cup `η m^*` lies in the range of `e ⊗ e`. -/
theorem cup_tensor : (B.unit ≫ D.adjoint B.mul) ≫ (B.e ⊗ₘ B.e) = B.unit ≫ D.adjoint B.mul := by
  rw [Category.assoc, B.adjoint_mul_tensor]

/-- The vacuum cup is fixed by the vacuum projection on the first factor. -/
theorem cup_whiskerRight : (B.unit ≫ D.adjoint B.mul) ≫ (B.e ▷ H) = B.unit ≫ D.adjoint B.mul :=
  comp_whiskerRight_of_supp B.e_idem B.cup_tensor

/-- The vacuum cup is fixed by the vacuum projection on the second factor. -/
theorem cup_whiskerLeft : (B.unit ≫ D.adjoint B.mul) ≫ (H ◁ B.e) = B.unit ≫ D.adjoint B.mul :=
  comp_whiskerLeft_of_supp B.e_idem B.cup_tensor

end RangePassage

/-- **A bimodule over a vacuum on ranges** (Lemma 15.17): over a vacuum passage `B` on the range of `e` in
`H`, a projection `q` of `Y`, the two actions and a passage of `H` through `Y` supported on the ranges,
with the laws of a `BlockBimodule` written on `H` and `Y`, the identities of the ranges being `e` and
`q`. -/
structure RangeBimodule {D : MonoidalDagger C} {H : C} (B : RangePassage D H) (Y : C) where
  q : Y ⟶ Y
  q_idem : q ≫ q = q
  q_adj : D.adjoint q = q
  left : H ⊗ Y ⟶ Y
  left_supp : (B.e ⊗ₘ q) ≫ left ≫ q = left
  right : Y ⊗ H ⟶ Y
  right_supp : (q ⊗ₘ B.e) ≫ right ≫ q = right
  pass : H ⊗ Y ⟶ Y ⊗ H
  pass_supp : (B.e ⊗ₘ q) ≫ pass ≫ (q ⊗ₘ B.e) = pass
  left_assoc : (B.mul ▷ Y) ≫ left = (α_ H H Y).hom ≫ (H ◁ left) ≫ left
  left_unit : (λ_ Y).inv ≫ (B.unit ▷ Y) ≫ left = q
  right_assoc : (Y ◁ B.mul) ≫ right = (α_ Y H H).inv ≫ (right ▷ H) ≫ right
  right_unit : (ρ_ Y).inv ≫ (Y ◁ B.unit) ≫ right = q
  commute : (α_ H Y H).inv ≫ (left ▷ H) ≫ right = (H ◁ right) ≫ left
  left_adjoint : D.adjoint left =
    (λ_ Y).inv ≫ ((B.unit ≫ D.adjoint B.mul) ▷ Y) ≫ (α_ H H Y).hom ≫ (H ◁ left)
  right_adjoint : D.adjoint right =
    (ρ_ Y).inv ≫ (Y ◁ (B.unit ≫ D.adjoint B.mul)) ≫ (α_ Y H H).inv ≫ (right ▷ H)
  pass_unitary : pass ≫ D.adjoint pass = B.e ⊗ₘ q
  pass_unitary' : D.adjoint pass ≫ pass = q ⊗ₘ B.e
  pass_mul : (B.mul ▷ Y) ≫ pass = (α_ H H Y).hom ≫ (H ◁ pass) ≫ (α_ H Y H).inv ≫ (pass ▷ H) ≫
    (α_ Y H H).hom ≫ (Y ◁ B.mul)
  pass_unit : (λ_ Y).inv ≫ (B.unit ▷ Y) ≫ pass = q ≫ (ρ_ Y).inv ≫ (Y ◁ B.unit)
  pass_left : (H ◁ left) ≫ pass = (α_ H H Y).inv ≫ (B.self ▷ Y) ≫ (α_ H H Y).hom ≫ (H ◁ pass) ≫
    (α_ H Y H).inv ≫ (left ▷ H)
  pass_right : (H ◁ right) ≫ pass = (α_ H Y H).inv ≫ (pass ▷ H) ≫ (α_ Y H H).hom ≫ (Y ◁ B.self) ≫
    (α_ Y H H).inv ≫ (right ▷ H)
  pass_braid : (B.self ▷ Y) ≫ (α_ H H Y).hom ≫ (H ◁ pass) ≫ (α_ H Y H).inv ≫ (pass ▷ H) ≫
      (α_ Y H H).hom =
    (α_ H H Y).hom ≫ (H ◁ pass) ≫ (α_ H Y H).inv ≫ (pass ▷ H) ≫ (α_ Y H H).hom ≫ (Y ◁ B.self)

namespace RangeBimodule

variable {D : MonoidalDagger C} {H : C} {B : RangePassage D H} {Y : C} (X : RangeBimodule B Y)

/-! #### The supports -/

/-- The left action of a range bimodule absorbs the projections. -/
theorem left_tensor : (B.e ⊗ₘ X.q) ≫ X.left = X.left := by
  conv_lhs => rw [← X.left_supp]
  rw [← Category.assoc, tensorHom_comp_tensorHom, B.e_idem, X.q_idem, X.left_supp]

/-- The left action of a range bimodule lands in the range. -/
theorem left_proj : X.left ≫ X.q = X.left := by
  conv_lhs => rw [← X.left_supp]
  rw [Category.assoc, Category.assoc, X.q_idem]
  exact X.left_supp

/-- The right action of a range bimodule absorbs the projections. -/
theorem right_tensor : (X.q ⊗ₘ B.e) ≫ X.right = X.right := by
  conv_lhs => rw [← X.right_supp]
  rw [← Category.assoc, tensorHom_comp_tensorHom, B.e_idem, X.q_idem, X.right_supp]

/-- The right action of a range bimodule lands in the range. -/
theorem right_proj : X.right ≫ X.q = X.right := by
  conv_lhs => rw [← X.right_supp]
  rw [Category.assoc, Category.assoc, X.q_idem]
  exact X.right_supp

/-- The passage of a range bimodule absorbs the projections on its source. -/
theorem pass_tensor : (B.e ⊗ₘ X.q) ≫ X.pass = X.pass := by
  conv_lhs => rw [← X.pass_supp]
  rw [← Category.assoc, tensorHom_comp_tensorHom, B.e_idem, X.q_idem, X.pass_supp]

/-- The passage of a range bimodule absorbs the projections on its target. -/
theorem pass_tensor_out : X.pass ≫ (X.q ⊗ₘ B.e) = X.pass := by
  conv_lhs => rw [← X.pass_supp]
  rw [Category.assoc, Category.assoc, tensorHom_comp_tensorHom, B.e_idem, X.q_idem]
  exact X.pass_supp

/-- The left action absorbs the range projection on the module input. -/
theorem whiskerLeft_left : (H ◁ X.q) ≫ X.left = X.left :=
  whiskerLeft_comp_of_supp X.q_idem X.left_tensor

/-- The left action absorbs the unit projection of the vacuum on its input. -/
theorem whiskerRight_left : (B.e ▷ Y) ≫ X.left = X.left :=
  whiskerRight_comp_of_supp B.e_idem X.left_tensor

/-- The right action absorbs the vacuum projection. -/
theorem whiskerLeft_right : (Y ◁ B.e) ≫ X.right = X.right :=
  whiskerLeft_comp_of_supp B.e_idem X.right_tensor

/-- The right action absorbs the range projection on the module input. -/
theorem whiskerRight_right : (X.q ▷ H) ≫ X.right = X.right :=
  whiskerRight_comp_of_supp X.q_idem X.right_tensor

/-- The passage absorbs the range projection on the module input. -/
theorem whiskerLeft_pass : (H ◁ X.q) ≫ X.pass = X.pass :=
  whiskerLeft_comp_of_supp X.q_idem X.pass_tensor

/-- The passage absorbs the unit projection of the vacuum on its input. -/
theorem whiskerRight_pass : (B.e ▷ Y) ≫ X.pass = X.pass :=
  whiskerRight_comp_of_supp B.e_idem X.pass_tensor

/-- The passage is fixed by the vacuum projection on its target. -/
theorem pass_whiskerLeft : X.pass ≫ (Y ◁ B.e) = X.pass :=
  comp_whiskerLeft_of_supp B.e_idem X.pass_tensor_out

/-- The passage lands in the range on the module output. -/
theorem pass_whiskerRight : X.pass ≫ (X.q ▷ H) = X.pass :=
  comp_whiskerRight_of_supp X.q_idem X.pass_tensor_out

/-- The adjoint left action absorbs the range projection. -/
theorem proj_adjoint_left : X.q ≫ D.adjoint X.left = D.adjoint X.left := by
  rw [← X.q_adj, ← D.adjoint_comp, X.left_proj]

/-- The adjoint right action absorbs the range projection. -/
theorem proj_adjoint_right : X.q ≫ D.adjoint X.right = D.adjoint X.right := by
  rw [← X.q_adj, ← D.adjoint_comp, X.right_proj]

/-- In the left action, the range projection on the module input can be dropped. -/
theorem tensor_q_left {W : C} (f : W ⟶ H) : (f ⊗ₘ X.q) ≫ X.left = (f ▷ Y) ≫ X.left :=
  tensor_right_of_absorb f X.whiskerLeft_left

/-- In the left action, the unit projection on the vacuum input can be dropped. -/
theorem e_tensor_left {W : C} (g : W ⟶ Y) : (B.e ⊗ₘ g) ≫ X.left = (H ◁ g) ≫ X.left :=
  tensor_left_of_absorb g X.whiskerRight_left

/-- In the right action, the unit projection on the vacuum input can be dropped. -/
theorem tensor_e_right {W : C} (f : W ⟶ Y) : (f ⊗ₘ B.e) ≫ X.right = (f ▷ H) ≫ X.right :=
  tensor_right_of_absorb f X.whiskerLeft_right

/-- In the right action, the range projection on the module input can be dropped. -/
theorem q_tensor_right {W : C} (g : W ⟶ H) : (X.q ⊗ₘ g) ≫ X.right = (Y ◁ g) ≫ X.right :=
  tensor_left_of_absorb g X.whiskerRight_right

/-- In the passage, the range projection on the module input can be dropped. -/
theorem tensor_q_pass {W : C} (f : W ⟶ H) : (f ⊗ₘ X.q) ≫ X.pass = (f ▷ Y) ≫ X.pass :=
  tensor_right_of_absorb f X.whiskerLeft_pass

/-- The vacuum projection may be dropped before the passage. -/
theorem e_tensor_pass {W : C} (g : W ⟶ Y) : (B.e ⊗ₘ g) ≫ X.pass = (H ◁ g) ≫ X.pass :=
  tensor_left_of_absorb g X.whiskerRight_pass

/-! #### The ranges -/

/-- The range of `q`. -/
abbrev rObj : DaggerKaroubi D.toComplexDagger := rangeObj X.q X.q_idem X.q_adj

/-- The left action as a map of ranges. -/
def rLeft : B.rObj ⊗ X.rObj ⟶ X.rObj := rangeHom X.left X.left_supp

/-- The right action as a map of ranges. -/
def rRight : X.rObj ⊗ B.rObj ⟶ X.rObj := rangeHom X.right X.right_supp

/-- The passage as a map of ranges. -/
def rPassMap : B.rObj ⊗ X.rObj ⟶ X.rObj ⊗ B.rObj := rangeHom X.pass X.pass_supp

/-- The left action on the range is associative. -/
theorem r_left_assoc : (B.rMul ▷ X.rObj) ≫ X.rLeft =
    (α_ B.rObj B.rObj X.rObj).hom ≫ (B.rObj ◁ X.rLeft) ≫ X.rLeft := by
  apply DaggerKaroubi.underlying_injective D.toComplexDagger
  change (B.mul ⊗ₘ X.q) ≫ X.left =
    (((B.e ⊗ₘ B.e) ⊗ₘ X.q) ≫ (α_ H H Y).hom) ≫ (B.e ⊗ₘ X.left) ≫ X.left
  rw [X.e_tensor_left, Category.assoc, ← X.left_assoc, ← Category.assoc, ← tensorHom_id,
    tensorHom_comp_tensorHom, B.tensor_mul, Category.comp_id]

/-- The vacuum unit acts as the identity on the left of the range bimodule. -/
theorem r_left_unit : (λ_ X.rObj).inv ≫ (B.rUnit ▷ X.rObj) ≫ X.rLeft = 𝟙 X.rObj := by
  apply DaggerKaroubi.underlying_injective D.toComplexDagger
  change (X.q ≫ (λ_ Y).inv) ≫ (B.unit ⊗ₘ X.q) ≫ X.left = X.q
  rw [X.tensor_q_left, Category.assoc, X.left_unit, X.q_idem]

/-- The right action on the range is associative. -/
theorem r_right_assoc : (X.rObj ◁ B.rMul) ≫ X.rRight =
    (α_ X.rObj B.rObj B.rObj).inv ≫ (X.rRight ▷ B.rObj) ≫ X.rRight := by
  apply DaggerKaroubi.underlying_injective D.toComplexDagger
  change (X.q ⊗ₘ B.mul) ≫ X.right =
    ((X.q ⊗ₘ (B.e ⊗ₘ B.e)) ≫ (α_ Y H H).inv) ≫ (X.right ⊗ₘ B.e) ≫ X.right
  rw [X.tensor_e_right, Category.assoc, ← X.right_assoc, ← Category.assoc, ← id_tensorHom,
    tensorHom_comp_tensorHom, B.tensor_mul, Category.comp_id]

/-- The vacuum unit acts as the identity on the right of the range bimodule. -/
theorem r_right_unit : (ρ_ X.rObj).inv ≫ (X.rObj ◁ B.rUnit) ≫ X.rRight = 𝟙 X.rObj := by
  apply DaggerKaroubi.underlying_injective D.toComplexDagger
  change (X.q ≫ (ρ_ Y).inv) ≫ (X.q ⊗ₘ B.unit) ≫ X.right = X.q
  rw [X.q_tensor_right, Category.assoc, X.right_unit, X.q_idem]

/-- The left and right actions on the range commute. -/
theorem r_commute : (α_ B.rObj X.rObj B.rObj).inv ≫ (X.rLeft ▷ B.rObj) ≫ X.rRight =
    (B.rObj ◁ X.rRight) ≫ X.rLeft := by
  apply DaggerKaroubi.underlying_injective D.toComplexDagger
  change ((B.e ⊗ₘ (X.q ⊗ₘ B.e)) ≫ (α_ H Y H).inv) ≫ (X.left ⊗ₘ B.e) ≫ X.right =
    (B.e ⊗ₘ X.right) ≫ X.left
  rw [X.tensor_e_right, Category.assoc, X.commute, ← Category.assoc, ← id_tensorHom,
    tensorHom_comp_tensorHom, Category.comp_id, X.right_tensor]

/-- The adjoint of the left action on the range is the coproduct followed by the left action. -/
theorem r_left_adjoint : (DaggerKaroubi.monoidalDagger D).adjoint X.rLeft =
    (λ_ X.rObj).inv ≫ ((B.rUnit ≫ (DaggerKaroubi.monoidalDagger D).adjoint B.rMul) ▷ X.rObj) ≫
      (α_ B.rObj B.rObj X.rObj).hom ≫ (B.rObj ◁ X.rLeft) := by
  apply DaggerKaroubi.underlying_injective D.toComplexDagger
  change D.adjoint X.left = (X.q ≫ (λ_ Y).inv) ≫ ((B.unit ≫ D.adjoint B.mul) ⊗ₘ X.q) ≫
    (((B.e ⊗ₘ B.e) ⊗ₘ X.q) ≫ (α_ H H Y).hom) ≫ (B.e ⊗ₘ X.left)
  have h1 : ((B.unit ≫ D.adjoint B.mul) ⊗ₘ X.q) ≫ ((B.e ⊗ₘ B.e) ⊗ₘ X.q) =
      (B.unit ≫ D.adjoint B.mul) ⊗ₘ X.q := by
    rw [tensorHom_comp_tensorHom, B.cup_tensor, X.q_idem]
  have h2 : ((B.unit ≫ D.adjoint B.mul) ⊗ₘ X.q) ≫ (α_ H H Y).hom ≫ (B.e ⊗ₘ X.left) =
      ((B.unit ≫ D.adjoint B.mul) ⊗ₘ X.q) ≫ (α_ H H Y).hom ≫ (H ◁ X.left) := by
    rw [MonoidalCategory.tensorHom_def B.e X.left, ← Category.assoc (α_ H H Y).hom,
      ← MonoidalCategory.associator_naturality_left, ← Category.assoc, ← Category.assoc,
      ← tensorHom_id, tensorHom_comp_tensorHom, B.cup_whiskerRight, Category.comp_id,
      Category.assoc]
  have h3 : X.q ≫ (λ_ Y).inv ≫ ((B.unit ≫ D.adjoint B.mul) ⊗ₘ X.q) ≫ (α_ H H Y).hom ≫
      (H ◁ X.left) =
      X.q ≫ (λ_ Y).inv ≫ ((B.unit ≫ D.adjoint B.mul) ▷ Y) ≫ (α_ H H Y).hom ≫ (H ◁ X.left) := by
    rw [MonoidalCategory.tensorHom_def]
    simp only [Category.assoc]
    rw [MonoidalCategory.associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp,
      X.whiskerLeft_left]
  simp only [Category.assoc]
  rw [reassoc_of% h1, h2, h3, ← X.left_adjoint, X.proj_adjoint_left]

/-- The adjoint of the right action on the range is the coproduct followed by the right action. -/
theorem r_right_adjoint : (DaggerKaroubi.monoidalDagger D).adjoint X.rRight =
    (ρ_ X.rObj).inv ≫ (X.rObj ◁ (B.rUnit ≫ (DaggerKaroubi.monoidalDagger D).adjoint B.rMul)) ≫
      (α_ X.rObj B.rObj B.rObj).inv ≫ (X.rRight ▷ B.rObj) := by
  apply DaggerKaroubi.underlying_injective D.toComplexDagger
  change D.adjoint X.right = (X.q ≫ (ρ_ Y).inv) ≫ (X.q ⊗ₘ (B.unit ≫ D.adjoint B.mul)) ≫
    ((X.q ⊗ₘ (B.e ⊗ₘ B.e)) ≫ (α_ Y H H).inv) ≫ (X.right ⊗ₘ B.e)
  have h1 : (X.q ⊗ₘ (B.unit ≫ D.adjoint B.mul)) ≫ (X.q ⊗ₘ (B.e ⊗ₘ B.e)) =
      X.q ⊗ₘ (B.unit ≫ D.adjoint B.mul) := by
    rw [tensorHom_comp_tensorHom, B.cup_tensor, X.q_idem]
  have h2 : (X.q ⊗ₘ (B.unit ≫ D.adjoint B.mul)) ≫ (α_ Y H H).inv ≫ (X.right ⊗ₘ B.e) =
      (X.q ⊗ₘ (B.unit ≫ D.adjoint B.mul)) ≫ (α_ Y H H).inv ≫ (X.right ▷ H) := by
    rw [MonoidalCategory.tensorHom_def' X.right B.e, ← Category.assoc (α_ Y H H).inv,
      ← MonoidalCategory.associator_inv_naturality_right, ← Category.assoc, ← Category.assoc,
      ← id_tensorHom, tensorHom_comp_tensorHom, B.cup_whiskerLeft, Category.comp_id,
      Category.assoc]
  have h3 : X.q ≫ (ρ_ Y).inv ≫ (X.q ⊗ₘ (B.unit ≫ D.adjoint B.mul)) ≫ (α_ Y H H).inv ≫
      (X.right ▷ H) =
      X.q ≫ (ρ_ Y).inv ≫ (Y ◁ (B.unit ≫ D.adjoint B.mul)) ≫ (α_ Y H H).inv ≫ (X.right ▷ H) := by
    rw [MonoidalCategory.tensorHom_def']
    simp only [Category.assoc]
    rw [MonoidalCategory.associator_inv_naturality_left_assoc,
      ← MonoidalCategory.comp_whiskerRight, X.whiskerRight_right]
  simp only [Category.assoc]
  rw [reassoc_of% h1, h2, h3, ← X.right_adjoint, X.proj_adjoint_right]

/-- The passage as a passage of ranges. -/
def rPass : Passage (DaggerKaroubi.monoidalDagger D) B.rObj X.rObj where
  map := X.rPassMap
  unitary_left := by
    apply DaggerKaroubi.underlying_injective D.toComplexDagger
    change X.pass ≫ D.adjoint X.pass = B.e ⊗ₘ X.q
    exact X.pass_unitary
  unitary_right := by
    apply DaggerKaroubi.underlying_injective D.toComplexDagger
    change D.adjoint X.pass ≫ X.pass = X.q ⊗ₘ B.e
    exact X.pass_unitary'

/-- The passage on the range is natural for the vacuum product. -/
theorem r_pass_mul : X.rPass.MulNatural B.rFrob := by
  unfold Passage.MulNatural
  apply DaggerKaroubi.underlying_injective D.toComplexDagger
  change (B.mul ⊗ₘ X.q) ≫ X.pass = (((B.e ⊗ₘ B.e) ⊗ₘ X.q) ≫ (α_ H H Y).hom) ≫ (B.e ⊗ₘ X.pass) ≫
    ((B.e ⊗ₘ (X.q ⊗ₘ B.e)) ≫ (α_ H Y H).inv) ≫ (X.pass ⊗ₘ B.e) ≫
    (((X.q ⊗ₘ B.e) ⊗ₘ B.e) ≫ (α_ Y H H).hom) ≫ (X.q ⊗ₘ B.mul)
  simp only [Category.assoc]
  rw [tensorHom_comp_tensorHom_assoc, B.e_idem, X.pass_tensor_out, tensorHom_comp_tensorHom_assoc,
    X.pass_tensor_out, B.e_idem, reassoc_of% (assoc_inv_absorb B.e X.pass_whiskerLeft X.pass),
    assoc_absorb X.pass_whiskerRight B.mul, MonoidalCategory.tensorHom_def B.e X.pass]
  simp only [Category.assoc]
  rw [← MonoidalCategory.associator_naturality_left_assoc,
    ← MonoidalCategory.tensorHom_id (B.e ▷ H) Y, tensorHom_comp_tensorHom_assoc,
    tensor_whiskerRight_absorb B.e_idem, Category.comp_id, ← X.pass_mul,
    ← MonoidalCategory.tensorHom_id B.mul Y, tensorHom_comp_tensorHom_assoc, B.tensor_mul,
    Category.comp_id]

/-- The passage on the range flips the vacuum unit. -/
theorem r_pass_unit : X.rPass.UnitFlip B.rFrob := by
  unfold Passage.UnitFlip
  apply DaggerKaroubi.underlying_injective D.toComplexDagger
  change (X.q ≫ (λ_ Y).inv) ≫ (B.unit ⊗ₘ X.q) ≫ X.pass = (X.q ≫ (ρ_ Y).inv) ≫ (X.q ⊗ₘ B.unit)
  rw [X.tensor_q_pass, Category.assoc, X.pass_unit, ← Category.assoc X.q X.q, X.q_idem,
    MonoidalCategory.tensorHom_def, Category.assoc, ← Category.assoc (ρ_ Y).inv,
    ← MonoidalCategory.rightUnitor_inv_naturality, Category.assoc, ← Category.assoc X.q X.q,
    X.q_idem]

/-- The passage on the range is compatible with the left action. -/
theorem r_pass_left : (B.rObj ◁ X.rLeft) ≫ X.rPass.map =
    (α_ B.rObj B.rObj X.rObj).inv ≫ (B.rSelf ▷ X.rObj) ≫ (α_ B.rObj B.rObj X.rObj).hom ≫
      (B.rObj ◁ X.rPass.map) ≫ (α_ B.rObj X.rObj B.rObj).inv ≫ (X.rLeft ▷ B.rObj) := by
  apply DaggerKaroubi.underlying_injective D.toComplexDagger
  change (B.e ⊗ₘ X.left) ≫ X.pass = ((B.e ⊗ₘ (B.e ⊗ₘ X.q)) ≫ (α_ H H Y).inv) ≫
    (B.self ⊗ₘ X.q) ≫ (((B.e ⊗ₘ B.e) ⊗ₘ X.q) ≫ (α_ H H Y).hom) ≫ (B.e ⊗ₘ X.pass) ≫
    ((B.e ⊗ₘ (X.q ⊗ₘ B.e)) ≫ (α_ H Y H).inv) ≫ (X.left ⊗ₘ B.e)
  simp only [Category.assoc]
  rw [tensorHom_comp_tensorHom_assoc, B.self_tensor, X.q_idem, tensorHom_comp_tensorHom_assoc,
    B.e_idem, X.pass_tensor_out, assoc_inv_absorb B.e X.pass_whiskerLeft X.left,
    MonoidalCategory.tensorHom_def B.e X.pass]
  simp only [Category.assoc]
  rw [← MonoidalCategory.associator_naturality_left_assoc,
    ← MonoidalCategory.tensorHom_id (B.e ▷ H) Y, tensorHom_comp_tensorHom_assoc,
    B.self_whiskerRight, Category.comp_id, MonoidalCategory.tensorHom_def B.self X.q]
  simp only [Category.assoc]
  rw [MonoidalCategory.associator_naturality_right_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, X.whiskerLeft_pass, ← X.pass_left,
    ← MonoidalCategory.id_tensorHom H X.left, tensorHom_comp_tensorHom_assoc, Category.comp_id,
    X.left_tensor]

/-- The passage on the range is compatible with the right action. -/
theorem r_pass_right : (B.rObj ◁ X.rRight) ≫ X.rPass.map =
    (α_ B.rObj X.rObj B.rObj).inv ≫ (X.rPass.map ▷ B.rObj) ≫ (α_ X.rObj B.rObj B.rObj).hom ≫
      (X.rObj ◁ B.rSelf) ≫ (α_ X.rObj B.rObj B.rObj).inv ≫ (X.rRight ▷ B.rObj) := by
  apply DaggerKaroubi.underlying_injective D.toComplexDagger
  change (B.e ⊗ₘ X.right) ≫ X.pass = ((B.e ⊗ₘ (X.q ⊗ₘ B.e)) ≫ (α_ H Y H).inv) ≫
    (X.pass ⊗ₘ B.e) ≫ (((X.q ⊗ₘ B.e) ⊗ₘ B.e) ≫ (α_ Y H H).hom) ≫ (X.q ⊗ₘ B.self) ≫
    ((X.q ⊗ₘ (B.e ⊗ₘ B.e)) ≫ (α_ Y H H).inv) ≫ (X.right ⊗ₘ B.e)
  simp only [Category.assoc]
  rw [tensorHom_comp_tensorHom_assoc, X.pass_tensor_out, B.e_idem, tensorHom_comp_tensorHom_assoc,
    X.q_idem, B.self_tensor, assoc_inv_absorb X.q B.self_whiskerLeft X.right,
    MonoidalCategory.tensorHom_def X.pass B.e]
  simp only [Category.assoc]
  rw [MonoidalCategory.associator_naturality_right_assoc,
    ← MonoidalCategory.id_tensorHom Y (H ◁ B.e), tensorHom_comp_tensorHom_assoc, Category.id_comp,
    B.whiskerLeft_self, reassoc_of% (assoc_absorb X.pass_whiskerRight B.self), ← X.pass_right,
    ← MonoidalCategory.id_tensorHom H X.right, tensorHom_comp_tensorHom_assoc, Category.comp_id,
    X.right_tensor]

/-- The passage on the range satisfies the braid relation with the self-duality of the vacuum. -/
theorem r_pass_braid : (B.rSelf ▷ X.rObj) ≫ (α_ B.rObj B.rObj X.rObj).hom ≫
    (B.rObj ◁ X.rPass.map) ≫ (α_ B.rObj X.rObj B.rObj).inv ≫ (X.rPass.map ▷ B.rObj) ≫
      (α_ X.rObj B.rObj B.rObj).hom =
    (α_ B.rObj B.rObj X.rObj).hom ≫ (B.rObj ◁ X.rPass.map) ≫ (α_ B.rObj X.rObj B.rObj).inv ≫
      (X.rPass.map ▷ B.rObj) ≫ (α_ X.rObj B.rObj B.rObj).hom ≫ (X.rObj ◁ B.rSelf) := by
  apply DaggerKaroubi.underlying_injective D.toComplexDagger
  change (B.self ⊗ₘ X.q) ≫ (((B.e ⊗ₘ B.e) ⊗ₘ X.q) ≫ (α_ H H Y).hom) ≫ (B.e ⊗ₘ X.pass) ≫
      ((B.e ⊗ₘ (X.q ⊗ₘ B.e)) ≫ (α_ H Y H).inv) ≫ (X.pass ⊗ₘ B.e) ≫
      (((X.q ⊗ₘ B.e) ⊗ₘ B.e) ≫ (α_ Y H H).hom) =
    (((B.e ⊗ₘ B.e) ⊗ₘ X.q) ≫ (α_ H H Y).hom) ≫ (B.e ⊗ₘ X.pass) ≫
      ((B.e ⊗ₘ (X.q ⊗ₘ B.e)) ≫ (α_ H Y H).inv) ≫ (X.pass ⊗ₘ B.e) ≫
      (((X.q ⊗ₘ B.e) ⊗ₘ B.e) ≫ (α_ Y H H).hom) ≫ (X.q ⊗ₘ B.self)
  simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, B.e_idem, X.q_idem, X.pass_tensor_out,
    B.self_tensor]
  simp only [reassoc_of% (assoc_inv_absorb B.e X.pass_whiskerLeft X.pass)]
  rw [assoc_absorb X.pass_whiskerRight B.self, MonoidalCategory.tensorHom_def B.e X.pass]
  simp only [Category.assoc, ← MonoidalCategory.associator_naturality_left_assoc]
  rw [← MonoidalCategory.tensorHom_id (B.e ▷ H) Y]
  simp only [tensorHom_comp_tensorHom_assoc, B.self_whiskerRight, tensor_whiskerRight_absorb B.e_idem,
    Category.comp_id]
  rw [← X.pass_braid, ← MonoidalCategory.tensorHom_id B.self Y, tensorHom_comp_tensorHom_assoc,
    B.tensor_self, Category.comp_id]

/-- **The bimodule of the ranges** over the vacuum passage of the ranges. -/
def toBlockBimodule : BlockBimodule B.toVacuumPassage where
  obj := X.rObj
  left := X.rLeft
  right := X.rRight
  left_assoc := X.r_left_assoc
  left_unit := X.r_left_unit
  right_assoc := X.r_right_assoc
  right_unit := X.r_right_unit
  commute := X.r_commute
  left_adjoint := X.r_left_adjoint
  right_adjoint := X.r_right_adjoint
  pass := X.rPass
  pass_mul := X.r_pass_mul
  pass_unit := X.r_pass_unit
  pass_left := X.r_pass_left
  pass_right := X.r_pass_right
  pass_braid := X.r_pass_braid

/-! #### The loop projection on `Y` -/

/-- The crossed projection on `Y` formed with a cup `t` of `H`: `y ↦ t₁ · ρ(c(t₂ ⊗ y))`. -/
def crossH (t : 𝟙_ C ⟶ H ⊗ H) : Y ⟶ Y :=
  (λ_ Y).inv ≫ (t ▷ Y) ≫ (α_ H H Y).hom ≫ (H ◁ (X.pass ≫ X.right)) ≫ X.left

/-- The crossing map of a copairing `t` is fixed by the range projection. -/
theorem proj_crossH (t : 𝟙_ C ⟶ H ⊗ H) : X.q ≫ X.crossH t = X.crossH t := by
  unfold crossH
  calc X.q ≫ (λ_ Y).inv ≫ (t ▷ Y) ≫ (α_ H H Y).hom ≫ (H ◁ (X.pass ≫ X.right)) ≫ X.left
      = 𝟙 _ ⊗≫ ((𝟙_ C ◁ X.q) ≫ (t ▷ Y)) ⊗≫ (H ◁ (X.pass ≫ X.right)) ≫ X.left := by monoidal
    _ = 𝟙 _ ⊗≫ ((t ▷ Y) ≫ ((H ⊗ H) ◁ X.q)) ⊗≫ (H ◁ (X.pass ≫ X.right)) ≫ X.left := by
        rw [MonoidalCategory.whisker_exchange]
    _ = 𝟙 _ ⊗≫ (t ▷ Y) ⊗≫ (H ◁ ((H ◁ X.q) ≫ X.pass ≫ X.right)) ≫ X.left := by monoidal
    _ = (λ_ Y).inv ≫ (t ▷ Y) ≫ (α_ H H Y).hom ≫ (H ◁ (X.pass ≫ X.right)) ≫ X.left := by
        rw [reassoc_of% X.whiskerLeft_pass]; monoidal

/-- The crossed projection of the ranges formed with the range map of a cup `t` has the underlying map
`crossH t`. -/
theorem und_crossProj_rangeHom (t : 𝟙_ C ⟶ H ⊗ H)
    (ht : (𝟙_ (DaggerKaroubi D.toComplexDagger)).obj.p ≫ t ≫ (B.rObj ⊗ B.rObj).obj.p = t) :
    DaggerKaroubi.underlying D.toComplexDagger (X.toBlockBimodule.crossProj (rangeHom t ht)) =
      X.crossH t := by
  have ht' : t ≫ (B.e ⊗ₘ B.e) = t := by
    have h := ht
    change 𝟙 (𝟙_ C) ≫ t ≫ (B.e ⊗ₘ B.e) = t at h
    rwa [Category.id_comp] at h
  change (X.q ≫ (λ_ Y).inv) ≫ (t ⊗ₘ X.q) ≫ (((B.e ⊗ₘ B.e) ⊗ₘ X.q) ≫ (α_ H H Y).hom) ≫
    (B.e ⊗ₘ (X.pass ≫ X.right)) ≫ X.left = X.crossH t
  simp only [Category.assoc]
  rw [tensorHom_comp_tensorHom_assoc, ht', X.q_idem, X.e_tensor_left,
    MonoidalCategory.tensorHom_def t X.q]
  simp only [Category.assoc]
  rw [MonoidalCategory.associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    reassoc_of% X.whiskerLeft_pass]
  exact X.proj_crossH t

/-- **The loop projection on `Y`**: the underlying map of the loop projection of the ranges. -/
def loopProjH : Y ⟶ Y := DaggerKaroubi.underlying D.toComplexDagger X.toBlockBimodule.loopProj

/-- The loop projection on `Y` is `y ↦ w₁ · ρ(c(w₂ ⊗ y))`, `w = m^* η`. -/
theorem loopProjH_eq : X.loopProjH = X.crossH (B.unit ≫ D.adjoint B.mul) :=
  X.und_crossProj_rangeHom (B.unit ≫ D.adjoint B.mul) (by
    change 𝟙 (𝟙_ C) ≫ (B.unit ≫ D.adjoint B.mul) ≫ (B.e ⊗ₘ B.e) = B.unit ≫ D.adjoint B.mul
    rw [Category.id_comp, B.cup_tensor])

/-- The loop projection of a range bimodule is idempotent. -/
theorem loopProjH_idem : X.loopProjH ≫ X.loopProjH = X.loopProjH :=
  congrArg (DaggerKaroubi.underlying D.toComplexDagger) X.toBlockBimodule.loopProj_idem

/-- **The range of the loop projection on `Y` is crossed-central.** -/
theorem loopProjH_crossed :
    (H ◁ X.loopProjH) ≫ X.left = (H ◁ X.loopProjH) ≫ X.pass ≫ X.right := by
  have h : (B.e ⊗ₘ X.loopProjH) ≫ X.left = (B.e ⊗ₘ X.loopProjH) ≫ X.pass ≫ X.right :=
    congrArg (DaggerKaroubi.underlying D.toComplexDagger) X.toBlockBimodule.loopProj_crossed
  rwa [X.e_tensor_left, ← Category.assoc, X.e_tensor_pass, Category.assoc] at h

/-- **Crossed centrality is the fixed-point condition of the loop projection on `Y`** (Lemma 15.17): a map
`f` into the range of `q` is fixed by the loop projection exactly when the left action on it equals the
right action after the passage. -/
theorem comp_loopProjH_eq_iff {W : C} (f : W ⟶ Y) (hf : f ≫ X.q = f) :
    f ≫ X.loopProjH = f ↔ (H ◁ f) ≫ X.left = (H ◁ f) ≫ X.pass ≫ X.right := by
  let f' : rangeObj (𝟙 W) (Category.id_comp _) (D.adjoint_id W) ⟶ X.rObj :=
    rangeHom f (by change 𝟙 W ≫ f ≫ X.q = f; rw [Category.id_comp, hf])
  have key := X.toBlockBimodule.comp_loopProj_eq_iff f'
  constructor
  · intro h
    have h' : f' ≫ X.toBlockBimodule.loopProj = f' := by
      apply DaggerKaroubi.underlying_injective D.toComplexDagger
      exact h
    have h2 := congrArg (DaggerKaroubi.underlying D.toComplexDagger) (key.mp h')
    change (B.e ⊗ₘ f) ≫ X.left = (B.e ⊗ₘ f) ≫ X.pass ≫ X.right at h2
    rwa [X.e_tensor_left, ← Category.assoc, X.e_tensor_pass, Category.assoc] at h2
  · intro h
    have hc : (B.rObj ◁ f') ≫ X.toBlockBimodule.left = (B.rObj ◁ f') ≫ X.toBlockBimodule.cross := by
      apply DaggerKaroubi.underlying_injective D.toComplexDagger
      change (B.e ⊗ₘ f) ≫ X.left = (B.e ⊗ₘ f) ≫ X.pass ≫ X.right
      rw [X.e_tensor_left, ← Category.assoc, X.e_tensor_pass, Category.assoc]
      exact h
    exact congrArg (DaggerKaroubi.underlying D.toComplexDagger) (key.mpr hc)

end RangeBimodule

/-! ### The Z controls on `H` and on `Y` -/

namespace RangePassage

variable {D : MonoidalDagger C} {H : C} (B : RangePassage D H)

/-- The separability morphism lies in the vacuum. -/
theorem sepMorW_proj : sepMorW D B.mul B.unit B.self ≫ B.e = sepMorW D B.mul B.unit B.self := by
  unfold sepMorW
  simp only [Category.assoc, B.mul_proj]

/-- The separability map of the vacuum is supported on the range of its unit projection. -/
theorem sepMorW_supp : B.rObj.obj.p ≫ sepMorW D B.mul B.unit B.self ≫ B.rObj.obj.p =
    sepMorW D B.mul B.unit B.self := by
  change B.e ≫ sepMorW D B.mul B.unit B.self ≫ B.e = sepMorW D B.mul B.unit B.self
  rw [← Category.assoc, B.proj_sepMorW, B.sepMorW_proj]

/-- The separability projection of the ranges is the range map of `sepMorW D mul unit self`. -/
theorem sepMorW_eq_rangeHom : sepMorW (DaggerKaroubi.monoidalDagger D) B.rMul B.rUnit B.rPass.map =
    rangeHom (sepMorW D B.mul B.unit B.self) B.sepMorW_supp := by
  apply DaggerKaroubi.underlying_injective D.toComplexDagger
  exact B.und_sepMorW

/-- In the cup, the unit projection on the second factor can be dropped next to the separability
    map. -/
theorem cup_tensor_sepMorW : (B.unit ≫ D.adjoint B.mul) ≫ (sepMorW D B.mul B.unit B.self ⊗ₘ B.e) =
    (B.unit ≫ D.adjoint B.mul) ≫ (sepMorW D B.mul B.unit B.self ▷ H) := by
  rw [MonoidalCategory.tensorHom_def', ← Category.assoc (B.unit ≫ D.adjoint B.mul), B.cup_whiskerLeft]

end RangePassage

namespace RangeCentre

variable {D : MonoidalDagger C} {H : C} (B : RangeCentre D H)

/-- **The Z control on `H`**: `d_B (Z ⊗ 1) m^* η`, `Z = sepMorW D mul unit self`. -/
def zControlH : 𝟙_ C ⟶ H ⊗ H :=
  (B.dB : ℂ) • ((B.unit ≫ D.adjoint B.mul) ≫ (sepMorW D B.mul B.unit B.self ▷ H))

/-- The control map is supported on the range objects. -/
theorem zControlH_supp : (𝟙_ (DaggerKaroubi D.toComplexDagger)).obj.p ≫ B.zControlH ≫
    (B.rObj ⊗ B.rObj).obj.p = B.zControlH := by
  change 𝟙 (𝟙_ C) ≫ B.zControlH ≫ (B.e ⊗ₘ B.e) = B.zControlH
  have h : (sepMorW D B.mul B.unit B.self ▷ H) ≫ (B.e ⊗ₘ B.e) =
      sepMorW D B.mul B.unit B.self ⊗ₘ B.e := by
    rw [← MonoidalCategory.tensorHom_id, tensorHom_comp_tensorHom, B.sepMorW_proj, Category.id_comp]
  rw [Category.id_comp]
  unfold zControlH
  rw [Linear.smul_comp, Category.assoc, h, B.cup_tensor_sepMorW]

/-- The Z control of the ranges is the range map of the Z control on `H`. -/
theorem zControl_eq : B.toVacuumCentre.zControl = rangeHom B.zControlH B.zControlH_supp := by
  change (B.dB : ℂ) • ((B.rUnit ≫ (DaggerKaroubi.monoidalDagger D).adjoint B.rMul) ≫
    (sepMorW (DaggerKaroubi.monoidalDagger D) B.rMul B.rUnit B.rPass.map ▷ B.rObj)) = _
  rw [B.sepMorW_eq_rangeHom]
  apply DaggerKaroubi.underlying_injective D.toComplexDagger
  change (B.dB : ℂ) • ((B.unit ≫ D.adjoint B.mul) ≫ (sepMorW D B.mul B.unit B.self ⊗ₘ B.e)) =
    B.zControlH
  rw [B.cup_tensor_sepMorW]
  rfl

end RangeCentre

namespace RangeBimodule

variable {D : MonoidalDagger C} {H : C} {B : RangeCentre D H} {Y : C}
  (X : RangeBimodule B.toRangePassage Y)

/-- The loop projection on `Y` is self-adjoint (the centre projection is). -/
theorem adjoint_loopProjH : D.adjoint X.loopProjH = X.loopProjH :=
  congrArg (DaggerKaroubi.underlying D.toComplexDagger)
    (X.toBlockBimodule.adjoint_loopProj B.r_centre_adjoint)

/-- **The matched Z controls on `Y`**: the underlying map of the matched Z controls of the ranges. -/
def zMatchH : Y ⟶ Y :=
  DaggerKaroubi.underlying D.toComplexDagger
    (BlockBimodule.zMatch (V := B.toVacuumCentre) X.toBlockBimodule)

/-- The matched Z controls on `Y` are the crossed projection of the Z control on `H`:
`y ↦ Σ_i p_i · ρ(c(p_i ⊗ y))` in ω. -/
theorem zMatchH_eq : X.zMatchH = X.crossH B.zControlH := by
  unfold zMatchH BlockBimodule.zMatch
  rw [B.zControl_eq]
  exact X.und_crossProj_rangeHom B.zControlH B.zControlH_supp

/-- The matching projection is idempotent. -/
theorem zMatchH_idem : X.zMatchH ≫ X.zMatchH = X.zMatchH :=
  congrArg (DaggerKaroubi.underlying D.toComplexDagger)
    (BlockBimodule.zMatch_idem (V := B.toVacuumCentre) X.toBlockBimodule)

/-- The matching projection is self-adjoint. -/
theorem adjoint_zMatchH : D.adjoint X.zMatchH = X.zMatchH :=
  congrArg (DaggerKaroubi.underlying D.toComplexDagger)
    (BlockBimodule.adjoint_zMatch (V := B.toVacuumCentre) X.toBlockBimodule)

/-- The loop projection lies under the matching projection. -/
theorem loopProjH_zMatchH : X.loopProjH ≫ X.zMatchH = X.loopProjH :=
  congrArg (DaggerKaroubi.underlying D.toComplexDagger)
    (BlockBimodule.loopProj_zMatch (V := B.toVacuumCentre) X.toBlockBimodule)

/-- The matching projection fixes the loop projection. -/
theorem zMatchH_loopProjH : X.zMatchH ≫ X.loopProjH = X.loopProjH :=
  congrArg (DaggerKaroubi.underlying D.toComplexDagger)
    (BlockBimodule.zMatch_loopProj (V := B.toVacuumCentre) X.toBlockBimodule)

/-- **The descent map on `Y`**: `a ⊗ y ↦ d_B^(1/2) a · Π(y)`. -/
def descentH : H ⊗ Y ⟶ Y :=
  DaggerKaroubi.underlying D.toComplexDagger
    (BlockBimodule.descentZ (V := B.toVacuumCentre) X.toBlockBimodule)

/-- The descent map is the scaled left action on the loop projection. -/
theorem descentH_eq : X.descentH = ((Real.sqrt B.dB : ℝ) : ℂ) • ((H ◁ X.loopProjH) ≫ X.left) := by
  change ((Real.sqrt B.dB : ℝ) : ℂ) • ((B.e ⊗ₘ X.loopProjH) ≫ X.left) = _
  rw [X.e_tensor_left]

/-- **The coisometry identity on `Y`**: `V V^* = zMatch`. -/
theorem descentH_coiso : D.adjoint X.descentH ≫ X.descentH = X.zMatchH :=
  congrArg (DaggerKaroubi.underlying D.toComplexDagger)
    (BlockBimodule.descent_coiso_Z (V := B.toVacuumCentre) X.toBlockBimodule)

/-- The descent map lies under the matching projection. -/
theorem descentH_zMatchH : X.descentH ≫ X.zMatchH = X.descentH :=
  congrArg (DaggerKaroubi.underlying D.toComplexDagger)
    (BlockBimodule.descentZ_zMatch (V := B.toVacuumCentre) X.toBlockBimodule)

end RangeBimodule

end SymPlGH.Evaluation.Odd.Structure
