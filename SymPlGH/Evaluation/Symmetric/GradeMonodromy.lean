module

public import SymPlGH.Literature.CompactOpeningGradeBicharacter
public import SymPlGH.Literature.CompactOpeningGradeProjectors
public import SymPlGH.Core.IdempotentCompletionSymmetric
public import SymPlGH.Tensor.Opening.NullIdeal
public import SymPlGH.Literature.CompactOpeningStructuralKaroubiBraided

/-!
# Monodromy on grade blocks

See Section 17.

For natural grade projectors `P_g` in a braided linear category, a *block* of the double braiding
is the statement `(P_g X ⊗ P_h Y) M = c (P_g X ⊗ P_h Y)`. The grade of a tensor product is the
sum of the products of the grades of its factors, so blocks multiply under the tensor product
when the coefficients form a bicharacter.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory
open SymPlGH.CompactOpening

universe u v w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {Γ : Type w} [CommGroup Γ] [Fintype Γ] [DecidableEq Γ] (D : GradeProjectors C Γ)

omit [Linear ℂ C] [MonoidalLinear ℂ C] in
/-- The grade projector of a tensor product is the sum over the factorizations of the grade. -/
theorem projection_tensor_sum (X Y : C) (g : Γ) :
    (D.projection g).app (X ⊗ Y) =
      ∑ a, (D.projection a).app X ⊗ₘ (D.projection (a⁻¹ * g)).app Y := by
  have total : (D.projection g).app (X ⊗ Y) =
      ∑ a, ∑ b, ((D.projection a).app X ⊗ₘ (D.projection b).app Y) ≫ (D.projection g).app (X ⊗ Y) := by
    have one : 𝟙 (X ⊗ Y) = ∑ a, ∑ b, (D.projection a).app X ⊗ₘ (D.projection b).app Y := by
      rw [← id_tensorHom_id, ← D.total X, ← D.total Y]
      simp only [sum_tensor, tensor_sum]
      exact Finset.sum_comm
    calc
      _ = 𝟙 (X ⊗ Y) ≫ (D.projection g).app (X ⊗ Y) := (Category.id_comp _).symm
      _ = _ := by rw [one]; simp only [Preadditive.sum_comp]
  have block (a b : Γ) : ((D.projection a).app X ⊗ₘ (D.projection b).app Y) ≫
      (D.projection g).app (X ⊗ Y) =
        if a * b = g then (D.projection a).app X ⊗ₘ (D.projection b).app Y else 0 := by
    split_ifs with h
    · subst h
      exact D.tensor X Y a b
    · rw [← D.tensor X Y a b, Category.assoc, D.orthogonal (X ⊗ Y) h, Limits.comp_zero]
  rw [total]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [block]
  rw [Finset.sum_eq_single (a⁻¹ * g)]
  · simp
  · intro b _ hb
    split_ifs with h
    · exact absurd (by rw [← h]; group) hb
    · rfl
  · simp

omit [Fintype Γ] [DecidableEq Γ] in
/-- If closing a projector on the right of a strand gives a nonzero scalar, then tensoring any
nonzero projector of the strand with it on the left gives a nonzero map. -/
theorem tensor_ne_zero_of_closure {V : C} (cup : 𝟙_ C ⟶ V ⊗ V) (cap : V ⊗ V ⟶ 𝟙_ C)
    {P Q : V ⟶ V} {d : ℂ} (hd : d ≠ 0) (closure : cup ≫ (Q ▷ V) ≫ cap = d • 𝟙 (𝟙_ C))
    (hP : P ≠ 0) : P ⊗ₘ Q ≠ 0 := by
  intro zero
  apply hP
  have key : P ⊗ₘ (Q ▷ V) = 0 := by
    have nat := associator_inv_naturality P Q (𝟙 V)
    rw [zero, MonoidalPreadditive.zero_tensor, Limits.comp_zero, tensorHom_id] at nat
    calc P ⊗ₘ (Q ▷ V) = ((P ⊗ₘ (Q ▷ V)) ≫ (α_ V V V).inv) ≫ (α_ V V V).hom := by simp
      _ = 0 := by rw [nat, Limits.zero_comp]
  have unit : P = (ρ_ V).inv ≫ (P ▷ 𝟙_ C) ≫ (ρ_ V).hom := by
    rw [rightUnitor_naturality, Iso.inv_hom_id_assoc]
  have read : P ⊗ₘ (cup ≫ (Q ▷ V) ≫ cap) = (V ◁ cup) ≫ (P ⊗ₘ (Q ▷ V)) ≫ (V ◁ cap) := by
    rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      Category.id_comp, Category.comp_id]
  have smulRead : P ⊗ₘ (d • 𝟙 (𝟙_ C)) = d • (P ▷ 𝟙_ C) := by
    rw [tensorHom_def, MonoidalLinear.whiskerLeft_smul, whiskerLeft_id, Linear.comp_smul,
      Category.comp_id]
  rw [closure, key, Limits.zero_comp, Limits.comp_zero, smulRead] at read
  have dP : d • P = 0 := by
    calc d • P = (ρ_ V).inv ≫ (d • (P ▷ 𝟙_ C)) ≫ (ρ_ V).hom := by
          conv_lhs => rw [unit]
          simp only [Linear.smul_comp, Linear.comp_smul]
      _ = 0 := by rw [read, Limits.zero_comp, Limits.comp_zero]
  exact (smul_eq_zero.mp dP).resolve_left hd

section Braided

variable [BraidedCategory C]

/-- The hexagons multiply scalar double braids when tensoring the second argument. -/
theorem scalar_monodromy_tensor_right {X Y Z : C} {a b : ℂ}
    (xy : (β_ X Y).hom ≫ (β_ Y X).hom = a • 𝟙 (X ⊗ Y))
    (xz : (β_ X Z).hom ≫ (β_ Z X).hom = b • 𝟙 (X ⊗ Z)) :
    (β_ X (Y ⊗ Z)).hom ≫ (β_ (Y ⊗ Z) X).hom = (a * b) • 𝟙 (X ⊗ (Y ⊗ Z)) := by
  rw [BraidedCategory.braiding_tensor_right_hom, BraidedCategory.braiding_tensor_left_hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← whiskerLeft_comp_assoc, xz, MonoidalLinear.whiskerLeft_smul, whiskerLeft_id]
  simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.hom_inv_id_assoc]
  rw [← comp_whiskerRight_assoc, xy, MonoidalLinear.smul_whiskerRight, id_whiskerRight]
  simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.inv_hom_id, smul_smul,
    mul_comm]

/-- A block of the double braiding: on the grades `g` of `X` and `h` of `Y` it is the scalar `c`. -/
def Block (X Y : C) (g h : Γ) (c : ℂ) : Prop :=
  ((D.projection g).app X ⊗ₘ (D.projection h).app Y) ≫ (β_ X Y).hom ≫ (β_ Y X).hom =
    c • ((D.projection g).app X ⊗ₘ (D.projection h).app Y)

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [DecidableEq Γ] in
/-- Blocks pass to retracts. -/
theorem block_of_retract {X X' Y Y' : C} {g h : Γ} {c : ℂ}
    (i : X ⟶ X') (p : X' ⟶ X) (j : Y ⟶ Y') (q : Y' ⟶ Y)
    (ip : i ≫ p = 𝟙 X) (jq : j ≫ q = 𝟙 Y) (block : Block D X' Y' g h c) :
    Block D X Y g h c := by
  unfold Block at block ⊢
  have hx : (D.projection g).app X = i ≫ (D.projection g).app X' ≫ p := by
    have n := (D.projection g).naturality i
    simp only [Functor.id_map] at n
    rw [← Category.assoc, n, Category.assoc, ip]
    exact (Category.comp_id _).symm
  have hy : (D.projection h).app Y = j ≫ (D.projection h).app Y' ≫ q := by
    have n := (D.projection h).naturality j
    simp only [Functor.id_map] at n
    rw [← Category.assoc, n, Category.assoc, jq]
    exact (Category.comp_id _).symm
  have read : (D.projection g).app X ⊗ₘ (D.projection h).app Y =
      (i ⊗ₘ j) ≫ ((D.projection g).app X' ⊗ₘ (D.projection h).app Y') ≫ (p ⊗ₘ q) := by
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, ← hx, ← hy]
  have slide : (p ⊗ₘ q) ≫ (β_ X Y).hom ≫ (β_ Y X).hom =
      (β_ X' Y').hom ≫ (β_ Y' X').hom ≫ (p ⊗ₘ q) := by
    rw [BraidedCategory.braiding_naturality_assoc, BraidedCategory.braiding_naturality]
  rw [read]
  simp only [Category.assoc]
  rw [slide]
  slice_lhs 2 4 => rw [block]
  simp only [Linear.smul_comp, Linear.comp_smul]

omit [MonoidalLinear ℂ C] [DecidableEq Γ] in
/-- On blocks for all grades, the double braiding is the sum of its blocks. -/
theorem monodromy_of_blocks (z : Γ → Γ → ℂ) {X Y : C} (blocks : ∀ g h, Block D X Y g h (z g h)) :
    (β_ X Y).hom ≫ (β_ Y X).hom =
      ∑ g, ∑ h, z g h • ((D.projection g).app X ⊗ₘ (D.projection h).app Y) := by
  have one : 𝟙 (X ⊗ Y) = ∑ g, ∑ h, (D.projection g).app X ⊗ₘ (D.projection h).app Y := by
    rw [← id_tensorHom_id, ← D.total X, ← D.total Y]
    simp only [sum_tensor, tensor_sum]
    exact Finset.sum_comm
  calc
    _ = 𝟙 (X ⊗ Y) ≫ (β_ X Y).hom ≫ (β_ Y X).hom := (Category.id_comp _).symm
    _ = _ := by
      rw [one]
      simp only [Preadditive.sum_comp]
      exact Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => blocks g h

/-- The twist `Σ_g q(g) P_g`. -/
def gradeTwist (q : Γ → ℂ) : 𝟭 C ⟶ 𝟭 C where
  app X := ∑ g, q g • (D.projection g).app X
  naturality X Y f := by
    simp only [Functor.id_map, Preadditive.comp_sum, Preadditive.sum_comp, Linear.comp_smul,
      Linear.smul_comp]
    exact Finset.sum_congr rfl fun g _ => congrArg (q g • ·) ((D.projection g).naturality f)

omit [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [DecidableEq Γ] in
/-- The grade projection followed by the grade twist is the scalar of the grade times the
    projection. -/
theorem projection_comp_twist (q : Γ → ℂ) (X : C) (a : Γ) :
    (D.projection a).app X ≫ (gradeTwist D q).app X = q a • (D.projection a).app X := by
  change (D.projection a).app X ≫ ∑ g, q g • (D.projection g).app X = _
  rw [Preadditive.comp_sum, Finset.sum_eq_single a]
  · rw [Linear.comp_smul, D.idempotent]
  · intro b _ hb
    rw [Linear.comp_smul, D.orthogonal X (Ne.symm hb), smul_zero]
  · simp

omit [BraidedCategory C] [MonoidalLinear ℂ C] [DecidableEq Γ] [Linear ℂ C] in
/-- Two maps out of a tensor product agree if they agree on every pair of grade blocks. -/
theorem ext_of_blocks {X Y Z : C} {f g : X ⊗ Y ⟶ Z}
    (h : ∀ a b, ((D.projection a).app X ⊗ₘ (D.projection b).app Y) ≫ f =
      ((D.projection a).app X ⊗ₘ (D.projection b).app Y) ≫ g) : f = g := by
  have one : 𝟙 (X ⊗ Y) = ∑ a, ∑ b, (D.projection a).app X ⊗ₘ (D.projection b).app Y := by
    rw [← id_tensorHom_id, ← D.total X, ← D.total Y]
    simp only [sum_tensor, tensor_sum]
    exact Finset.sum_comm
  calc f = 𝟙 _ ≫ f := (Category.id_comp _).symm
    _ = 𝟙 _ ≫ g := by
      rw [one]
      simp only [Preadditive.sum_comp]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => h a b
    _ = g := Category.id_comp _

omit [DecidableEq Γ] in
/-- **The twist of a quadratic refinement is balanced** for the monodromy of a bicharacter. -/
theorem gradeTwist_balanced (z : Γ → Γ → ℂ) (q : Γ → ℂ)
    (refine : ∀ a b, q (a * b) = z a b * q a * q b)
    (blocks : ∀ X Y : C, ∀ a b, Block D X Y a b (z a b)) (X Y : C) :
    (gradeTwist D q).app (X ⊗ Y) =
      ((β_ X Y).hom ≫ (β_ Y X).hom) ≫ ((gradeTwist D q).app X ⊗ₘ (gradeTwist D q).app Y) := by
  apply ext_of_blocks D
  intro a b
  have lhs : ((D.projection a).app X ⊗ₘ (D.projection b).app Y) ≫ (gradeTwist D q).app (X ⊗ Y) =
      q (a * b) • ((D.projection a).app X ⊗ₘ (D.projection b).app Y) := by
    conv_lhs => rw [← D.tensor X Y a b]
    rw [Category.assoc, projection_comp_twist, Linear.comp_smul, D.tensor]
  have rhs : ((D.projection a).app X ⊗ₘ (D.projection b).app Y) ≫
      ((β_ X Y).hom ≫ (β_ Y X).hom) ≫ ((gradeTwist D q).app X ⊗ₘ (gradeTwist D q).app Y) =
      (z a b * q a * q b) • ((D.projection a).app X ⊗ₘ (D.projection b).app Y) := by
    rw [← Category.assoc, blocks X Y a b, Linear.smul_comp, tensorHom_comp_tensorHom,
      projection_comp_twist, projection_comp_twist, tensorHom_def, tensorHom_def,
      MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
      Linear.comp_smul, smul_smul, smul_smul, mul_assoc]
  rw [lhs, rhs, refine]

end Braided

section Karoubi

open Idempotents

variable [BraidedCategory C]

attribute [local instance] IdempotentCompletion.monoidal IdempotentCompletion.braided
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

/-- `Karoubi C` is a `ℂ`-linear category. -/
local instance gradeMonodromyInst1 : Linear ℂ (Karoubi C) := karoubiLinear ℂ

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- A scalar double braiding of two corners is a scalar block of the double braiding of the
underlying objects. -/
theorem karoubi_monodromy_iff (A B : Karoubi C) (c : ℂ) :
    (β_ A B).hom ≫ (β_ B A).hom = c • 𝟙 (A ⊗ B) ↔
      (A.p ⊗ₘ B.p) ≫ (β_ A.X B.X).hom ≫ (β_ B.X A.X).hom = c • (A.p ⊗ₘ B.p) := by
  have read : ((β_ A B).hom ≫ (β_ B A).hom).f = (A.p ⊗ₘ B.p) ≫ (β_ A.X B.X).hom ≫ (β_ B.X A.X).hom := by
    change ((A.p ⊗ₘ B.p) ≫ (β_ A.X B.X).hom) ≫ ((B.p ⊗ₘ A.p) ≫ (β_ B.X A.X).hom) = _
    rw [Category.assoc, ← Category.assoc (β_ A.X B.X).hom, ← BraidedCategory.braiding_naturality,
      ← Category.assoc, ← Category.assoc, tensorHom_comp_tensorHom, A.idem, B.idem, Category.assoc]
  constructor
  · intro h
    rw [← read, h]
    rfl
  · intro h
    apply Karoubi.hom_ext
    rw [read, h]
    rfl

/-- The grade-`g` part of an object as a corner. -/
def gradePart (X : C) (g : Γ) : Karoubi C :=
  ⟨X, (D.projection g).app X, D.idempotent X g⟩

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [DecidableEq Γ] [Linear ℂ C] [BraidedCategory C] in
private theorem part_live {X Y : C} {a b : Γ}
    (live : (D.projection a).app X ⊗ₘ (D.projection b).app Y ≠ 0) :
    𝟙 (gradePart D X a ⊗ gradePart D Y b) ≠ 0 :=
  fun h => live (congrArg Karoubi.Hom.f h)

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [DecidableEq Γ] in
/-- The two orders of a live pair of blocks have the same scalar. -/
theorem block_symm {X Y : C} {a b : Γ} {c c' : ℂ} (h₁ : Block D X Y a b c) (h₂ : Block D Y X b a c')
    (live : (D.projection a).app X ⊗ₘ (D.projection b).app Y ≠ 0) : c = c' :=
  scalar_monodromy_symmetric (part_live D live)
    ((karoubi_monodromy_iff (gradePart D X a) (gradePart D Y b) c).mpr h₁)
    ((karoubi_monodromy_iff (gradePart D Y b) (gradePart D X a) c').mpr h₂)

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [DecidableEq Γ] in
/-- The scalar of a live block is nonzero. -/
theorem block_ne_zero {X Y : C} {a b : Γ} {c : ℂ} (h : Block D X Y a b c)
    (live : (D.projection a).app X ⊗ₘ (D.projection b).app Y ≠ 0) : c ≠ 0 :=
  scalar_monodromy_ne_zero (part_live D live)
    ((karoubi_monodromy_iff (gradePart D X a) (gradePart D Y b) c).mpr h)

/-- Blocks multiply under tensoring the first argument, for a bicharacter in the first variable. -/
theorem block_tensor_left (z : Γ → Γ → ℂ) (bichar : ∀ a b h, z (a * b) h = z a h * z b h)
    {X X' Y : C} (hX : ∀ a h, Block D X Y a h (z a h)) (hX' : ∀ b h, Block D X' Y b h (z b h))
    (g h : Γ) : Block D (X ⊗ X') Y g h (z g h) := by
  unfold Block
  rw [projection_tensor_sum D, sum_tensor, Preadditive.sum_comp, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have k := scalar_monodromy_tensor_left
    ((karoubi_monodromy_iff (gradePart D X a) (gradePart D Y h) _).mpr (hX a h))
    ((karoubi_monodromy_iff (gradePart D X' (a⁻¹ * g)) (gradePart D Y h) _).mpr (hX' _ h))
  have k' := (karoubi_monodromy_iff (gradePart D X a ⊗ gradePart D X' (a⁻¹ * g)) (gradePart D Y h) _).mp k
  rw [← bichar, mul_inv_cancel_left] at k'
  exact k'

/-- Blocks multiply under tensoring the second argument, for a bicharacter in the second
variable. -/
theorem block_tensor_right (z : Γ → Γ → ℂ) (bichar : ∀ g a b, z g (a * b) = z g a * z g b)
    {X Y Y' : C} (hY : ∀ g a, Block D X Y g a (z g a)) (hY' : ∀ g b, Block D X Y' g b (z g b))
    (g h : Γ) : Block D X (Y ⊗ Y') g h (z g h) := by
  unfold Block
  rw [projection_tensor_sum D, tensor_sum, Preadditive.sum_comp, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have k := scalar_monodromy_tensor_right
    ((karoubi_monodromy_iff (gradePart D X g) (gradePart D Y a) _).mpr (hY g a))
    ((karoubi_monodromy_iff (gradePart D X g) (gradePart D Y' (a⁻¹ * h)) _).mpr (hY' g _))
  have k' := (karoubi_monodromy_iff (gradePart D X g) (gradePart D Y a ⊗ gradePart D Y' (a⁻¹ * h)) _).mp k
  rw [← bichar, mul_inv_cancel_left] at k'
  exact k'

omit [DecidableEq Γ] in
/-- **The bicharacter law from the product** (Lemma 17.16): if the product of the grade-`a` and grade-`b` parts of the
strand has a right inverse up to the scalar `s` onto the grade-`ab` part, the strand blocks multiply in the
first variable. -/
theorem block_mul_left {V : C} (z : Γ → Γ → ℂ) (blocks : ∀ a b, Block D V V a b (z a b))
    (μ : V ⊗ V ⟶ V) {a b c : Γ} (r : V ⟶ V ⊗ V)
    (inverse : r ≫ ((D.projection a).app V ⊗ₘ (D.projection b).app V) ≫ μ =
      (D.projection (a * b)).app V)
    (live : (D.projection (a * b)).app V ⊗ₘ (D.projection c).app V ≠ 0) :
    z (a * b) c = z a c * z b c := by
  let g := ((D.projection a).app V ⊗ₘ (D.projection b).app V) ≫ μ
  have lands : g ≫ (D.projection (a * b)).app V = g := by
    have n := (D.projection (a * b)).naturality μ
    simp only [Functor.id_map] at n
    change (((D.projection a).app V ⊗ₘ (D.projection b).app V) ≫ μ) ≫ _ = _
    rw [Category.assoc, n, ← Category.assoc, D.tensor]
  have outer := scalar_monodromy_tensor_left
    ((karoubi_monodromy_iff (gradePart D V a) (gradePart D V c) _).mpr (blocks a c))
    ((karoubi_monodromy_iff (gradePart D V b) (gradePart D V c) _).mpr (blocks b c))
  have outer' : (((D.projection a).app V ⊗ₘ (D.projection b).app V) ⊗ₘ (D.projection c).app V) ≫
      (β_ (V ⊗ V) V).hom ≫ (β_ V (V ⊗ V)).hom =
      (z a c * z b c) • (((D.projection a).app V ⊗ₘ (D.projection b).app V) ⊗ₘ (D.projection c).app V) :=
    (karoubi_monodromy_iff (gradePart D V a ⊗ gradePart D V b) (gradePart D V c) _).mp outer
  -- the two readings of `(g ⊗ P_c) M`
  have first : (g ⊗ₘ (D.projection c).app V) ≫ (β_ V V).hom ≫ (β_ V V).hom =
      z (a * b) c • (g ⊗ₘ (D.projection c).app V) := by
    have split : g ⊗ₘ (D.projection c).app V =
        (g ⊗ₘ (D.projection c).app V) ≫ ((D.projection (a * b)).app V ⊗ₘ (D.projection c).app V) := by
      rw [tensorHom_comp_tensorHom, lands, D.idempotent]
    rw [split, Category.assoc, blocks (a * b) c, Linear.comp_smul]
  have second : (g ⊗ₘ (D.projection c).app V) ≫ (β_ V V).hom ≫ (β_ V V).hom =
      (z a c * z b c) • (g ⊗ₘ (D.projection c).app V) := by
    have split : g ⊗ₘ (D.projection c).app V =
        (((D.projection a).app V ⊗ₘ (D.projection b).app V) ⊗ₘ (D.projection c).app V) ≫
          (μ ⊗ₘ (D.projection c).app V) := by
      rw [tensorHom_comp_tensorHom, D.idempotent]
    have n1 : (μ ⊗ₘ (D.projection c).app V) ≫ (β_ V V).hom =
        (β_ (V ⊗ V) V).hom ≫ ((D.projection c).app V ⊗ₘ μ) :=
      BraidedCategory.braiding_naturality μ ((D.projection c).app V)
    have n2 : ((D.projection c).app V ⊗ₘ μ) ≫ (β_ V V).hom =
        (β_ V (V ⊗ V)).hom ≫ (μ ⊗ₘ (D.projection c).app V) :=
      BraidedCategory.braiding_naturality ((D.projection c).app V) μ
    rw [split, Category.assoc, reassoc_of% n1, n2]
    slice_lhs 1 3 => rw [outer']
    simp only [Linear.smul_comp]
  have eq := first.symm.trans second
  have nonzero : g ⊗ₘ (D.projection c).app V ≠ 0 := by
    intro zero
    apply live
    rw [← inverse, ← D.idempotent V c]
    change (r ≫ g) ⊗ₘ ((D.projection c).app V ≫ (D.projection c).app V) = 0
    rw [← tensorHom_comp_tensorHom, zero, Limits.comp_zero]
  exact smul_left_injective ℂ nonzero eq

end Karoubi

section Null

open SymPlGH.ComplexDagger SymPlGH.Tensor.Opening

omit [Linear ℂ C] [MonoidalPreadditive C] in
/-- The identity of the unit is not null at a unit character. -/
theorem id_unit_not_null [Linear ℂ C] (D : MonoidalDagger C) (χ : UnitCharacter D) :
    ¬ IsNull ({χ} : Set (UnitCharacter D)) (𝟙 (𝟙_ C)) := by
  intro null
  let g : 𝟙_ C ⟶ 𝟙_ C ⊗ (𝟙_ C ⊗ 𝟙_ C) := (λ_ _).inv ≫ (𝟙_ C) ◁ (λ_ _).inv
  have hl : D.adjoint (λ_ (𝟙_ C)).inv = (λ_ _).hom := by
    rw [← D.adjoint_leftUnitor, D.adjoint_adjoint]
  have read : sand D (𝟙_ C) (𝟙_ C) g (𝟙 (𝟙_ C) ≫ D.adjoint (𝟙 _)) = 𝟙 _ := by
    simp only [sand, g, D.adjoint_id, Category.comp_id, ctx_id, Category.id_comp, D.adjoint_comp,
      D.adjoint_whiskerLeft, hl, Category.assoc, ← whiskerLeft_comp_assoc,
      whiskerLeft_id, Iso.inv_hom_id]
  have value := null (𝟙_ C) (𝟙_ C) g χ rfl
  rw [read] at value
  exact one_ne_zero ((χ.map_id).symm.trans value)

end Null

end SymPlGH.Evaluation.Symmetric
