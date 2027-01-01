module

public import SymPlGH.Evaluation.Odd.Structure.WholeLiftVacua
public import SymPlGH.Evaluation.Odd.Fine.CutCornerRange

/-!
# Vacuum blocks of a corner read on the base, cut by a smaller projection, and passages through projections

Lemma 15.16 (the vacua on a simple component of the endomorphisms of the unit), Lemma 15.16 (the passages of the
lifted vacua: unitary, natural, involutive), Lemma 15.17 (the vacuum cut
by a central support), Lemma 15.17 (the vacuum written on the host).

* `RangeBlock.ofCorner`: a vacuum block of the corner of a projection `o` of the unit, written on the base, is a
  vacuum block supported on `o` (`RangeBlockAt _ _ o`); `RangeBlockAt.ofCorner`: a vacuum block of the corner
  supported on an endomorphism `s` of its unit is, on the base, supported on the underlying endomorphism of `s`.
* `RangeBlockAt.cutAtComp`: the cut of a vacuum block supported on `o` by a central projection `z` is supported on
  `o z`; `RangeBlockAt.cutAt`: for `z ≤ o` it is supported on `z` (`RangeBlockAt.congrSupp`).
* `whiskerLeft_comp_eq_of_unitary`: in a positive dagger category, a passage `P` unitary on the range of `e`
  commutes with a projection `q` of the passed object as soon as its compression by `q` is unitary between the two
  ranges.
* `whiskerLeft_mul_of_reverse`, `whiskerLeft_unit_of_reverse`: a crossing `X` with inverse `Y` on the ranges passes
  the product and the unit of the passed object when `Y` is natural for them as the moving object.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory Idempotents SymPlGH.ComplexDagger SymPlGH.CompactOpening
  SymPlGH.Decision.Spaces.Pair
open SymPlGH.Evaluation.Symmetric (sepMorW)
open Chains

attribute [local instance] karoubiLinear SymPlGH.IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear Corner.monoidal

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-! ### Vacuum blocks of a corner, written on the base -/

namespace RangeBlock

variable {d : MonoidalDagger C} {o : 𝟙_ C ⟶ 𝟙_ C} [Fact (UnitProj d o)] {Y : Corner d o}

/-- **A vacuum block of the corner, written on the base** (Lemma 15.17): the underlying maps form a vacuum block
supported on the projection of the corner. -/
def ofCorner (B : RangeBlock (Corner.dagger (d := d) (o := o)) Y) : RangeBlockAt d Y.obj.obj.X o where
  toRangePassage := B.toRangePassage.ofCorner
  dB := B.dB
  dB_pos := B.dB_pos
  unit_norm := congrArg Corner.und B.unit_norm
  neutral := B.toRangePassage.ofCorner_sepMorW.symm.trans (congrArg Corner.und B.neutral)

variable (B : RangeBlock (Corner.dagger (d := d) (o := o)) Y)

end RangeBlock

namespace RangeBlockAt

variable {d : MonoidalDagger C} {o : 𝟙_ C ⟶ 𝟙_ C} [Fact (UnitProj d o)] {Y : Corner d o}
  {s : 𝟙_ (Corner d o) ⟶ 𝟙_ (Corner d o)}

/-- **A supported vacuum block of the corner, written on the base** (Section 15): the underlying maps form a
vacuum block supported on the underlying endomorphism of its support. -/
def ofCorner (B : RangeBlockAt (Corner.dagger (d := d) (o := o)) Y s) :
    RangeBlockAt d Y.obj.obj.X (Corner.und s) where
  toRangePassage := B.toRangePassage.ofCorner
  dB := B.dB
  dB_pos := B.dB_pos
  unit_norm := congrArg Corner.und B.unit_norm
  neutral := B.toRangePassage.ofCorner_sepMorW.symm.trans (congrArg Corner.und B.neutral)

variable (B : RangeBlockAt (Corner.dagger (d := d) (o := o)) Y s)

end RangeBlockAt

/-! ### The cut of a vacuum block supported on a projection by a smaller one -/

namespace RangeBlockAt

variable {D : MonoidalDagger C} {H : C} {o z : 𝟙_ C ⟶ 𝟙_ C}

/-- **A vacuum block supported on `z` is supported on every endomorphism equal to `z`.** -/
def congrSupp (B : RangeBlockAt D H z) {z' : 𝟙_ C ⟶ 𝟙_ C} (h : z = z') : RangeBlockAt D H z' where
  toRangePassage := B.toRangePassage
  dB := B.dB
  dB_pos := B.dB_pos
  unit_norm := h ▸ B.unit_norm
  neutral := B.neutral

/-- **The cut of a vacuum block supported on `o` by a central projection `z`** (Section 15): the projection, product,
unit and self-passage followed by the action of `z`; a vacuum block supported on `o z`. -/
def cutAtComp (B : RangeBlockAt D H o) (hzz : z ≫ z = z) (hzs : D.adjoint z = z) (hz : UnitCommutes z H) :
    RangeBlockAt D H (o ≫ z) where
  e := cutBy z B.e
  e_idem := by rw [cutBy_comp hzz, B.e_idem]
  e_adj := by rw [adjoint_cutBy hzs, B.e_adj]
  mul := cutBy z B.mul
  mul_supp := by
    have h := congrArg (cutBy z) B.mul_supp
    simp only [cutBy_comp_left, comp_cutBy, cutBy_cutBy hzz, cutBy_tensorHom hzz hz] at h ⊢
    exact h
  unit := cutBy z B.unit
  unit_supp := by rw [cutBy_comp hzz, B.unit_supp]
  self := cutBy z B.self
  self_supp := by
    have h := congrArg (cutBy z) B.self_supp
    simp only [cutBy_comp_left, comp_cutBy, cutBy_cutBy hzz, cutBy_tensorHom hzz hz] at h ⊢
    exact h
  mul_assoc := by
    have h := congrArg (cutBy z) B.mul_assoc
    simp only [cutBy_comp_left, comp_cutBy, cutBy_cutBy hzz, cutBy_whiskerRight, whiskerLeft_cutBy hz] at h ⊢
    exact h
  unit_mul := by
    have h := congrArg (cutBy z) B.unit_mul
    simp only [cutBy_comp_left, comp_cutBy, cutBy_cutBy hzz, cutBy_whiskerRight] at h ⊢
    exact h
  mul_unit := by
    have h := congrArg (cutBy z) B.mul_unit
    simp only [cutBy_comp_left, comp_cutBy, cutBy_cutBy hzz, whiskerLeft_cutBy hz] at h ⊢
    exact h
  special := by rw [adjoint_cutBy hzs, cutBy_comp hzz, B.special]
  frobenius := by
    have h := congrArg (cutBy z) B.frobenius
    simp only [cutBy_comp_left, comp_cutBy, cutBy_cutBy hzz, cutBy_whiskerRight, whiskerLeft_cutBy hz,
      adjoint_cutBy hzs] at h ⊢
    exact h
  self_unitary := by
    have h := congrArg (cutBy z) B.self_unitary
    simp only [cutBy_comp_left, comp_cutBy, cutBy_cutBy hzz, cutBy_tensorHom hzz hz, adjoint_cutBy hzs] at h ⊢
    exact h
  self_adjoint := by rw [adjoint_cutBy hzs, B.self_adjoint]
  self_mul := by
    have h := congrArg (cutBy z) B.self_mul
    simp only [cutBy_comp_left, comp_cutBy, cutBy_cutBy hzz, cutBy_whiskerRight, whiskerLeft_cutBy hz] at h ⊢
    exact h
  self_unit := by
    have h := congrArg (cutBy z) B.self_unit
    simp only [cutBy_comp_left, comp_cutBy, cutBy_cutBy hzz, cutBy_whiskerRight, whiskerLeft_cutBy hz] at h ⊢
    exact h
  self_braid := by
    have h := congrArg (cutBy z) B.self_braid
    simp only [cutBy_comp_left, comp_cutBy, cutBy_cutBy hzz, cutBy_whiskerRight, whiskerLeft_cutBy hz] at h ⊢
    exact h
  dB := B.dB
  dB_pos := B.dB_pos
  unit_norm := by
    rw [adjoint_cutBy hzs, cutBy_comp hzz, B.unit_norm, cutBy_smul, cutBy, cutL_unit]
  neutral := by
    have h := congrArg (cutBy z) B.neutral
    unfold sepMorW at h ⊢
    simp only [cutBy_comp_left, comp_cutBy, cutBy_cutBy hzz, cutBy_whiskerRight, whiskerLeft_cutBy hz,
      adjoint_cutBy hzs, cutBy_smul] at h ⊢
    exact h

/-- **The cut of a vacuum block supported on `o` by a central projection `z ≤ o`** (Section 15): the projection,
product, unit and self-passage followed by the action of `z`; a vacuum block supported on `z`. -/
def cutAt (B : RangeBlockAt D H o) (hzz : z ≫ z = z) (hzs : D.adjoint z = z) (hz : UnitCommutes z H)
    (hoz : o ≫ z = z) : RangeBlockAt D H z :=
  (B.cutAtComp hzz hzs hz).congrSupp hoz

variable (B : RangeBlockAt D H o) (hzz : z ≫ z = z) (hzs : D.adjoint z = z) (hz : UnitCommutes z H)
  (hoz : o ≫ z = z)

/-- The unit of the cut block is the cut unit. -/
theorem cutAt_unit : (B.cutAt hzz hzs hz hoz).unit = cutBy z B.unit := rfl

end RangeBlockAt

/-! ### Passages through projections, by positivity -/

section Positive

variable {D : MonoidalDagger C}

/-- **A passage commutes with a projection of the passed object when its compression is unitary** (positivity):
for `P` with `P P^* = e ▷ W` and `P^* P = W ◁ e`, a self-adjoint idempotent `q` of `W` whose compression
`K = (A ◁ q) P (q ▷ A)` has `K K^* = e ⊗ q` and `K^* K = q ⊗ e` passes `P`: the two off-diagonal parts of `P`
have vanishing squares. -/
theorem whiskerLeft_comp_eq_of_unitary (hpos : ∀ {X Y : C} (f : X ⟶ Y), f ≫ D.adjoint f = 0 → f = 0)
    {A W : C} {e : A ⟶ A} {q : W ⟶ W} {P : A ⊗ W ⟶ W ⊗ A} (hq : q ≫ q = q) (hqs : D.adjoint q = q)
    (hP : P ≫ D.adjoint P = e ▷ W) (hP' : D.adjoint P ≫ P = W ◁ e)
    (hK : ((A ◁ q) ≫ P ≫ (q ▷ A)) ≫ D.adjoint ((A ◁ q) ≫ P ≫ (q ▷ A)) = e ⊗ₘ q)
    (hK' : D.adjoint ((A ◁ q) ≫ P ≫ (q ▷ A)) ≫ ((A ◁ q) ≫ P ≫ (q ▷ A)) = q ⊗ₘ e) :
    (A ◁ q) ≫ P = P ≫ (q ▷ A) := by
  set K := (A ◁ q) ≫ P ≫ (q ▷ A) with hKdef
  have hl : D.adjoint (A ◁ q) = A ◁ q := by rw [D.adjoint_whiskerLeft, hqs]
  have hr : D.adjoint (q ▷ A) = q ▷ A := by rw [D.adjoint_whiskerRight, hqs]
  have hKa : D.adjoint K = (q ▷ A) ≫ D.adjoint P ≫ (A ◁ q) := by
    rw [hKdef, D.adjoint_comp, D.adjoint_comp, hl, hr, Category.assoc]
  have hll : (A ◁ q) ≫ (A ◁ q) = A ◁ q := by rw [← MonoidalCategory.whiskerLeft_comp, hq]
  have hrr : (q ▷ A) ≫ (q ▷ A) = q ▷ A := by rw [← MonoidalCategory.comp_whiskerRight, hq]
  -- the compression and the two one-sided compressions
  have e1 : (A ◁ q) ≫ P ≫ D.adjoint P ≫ (A ◁ q) = e ⊗ₘ q := by
    rw [reassoc_of% hP, whisker_exchange_assoc]
    rw [hll, ← MonoidalCategory.tensorHom_def]
  have e2 : K ≫ D.adjoint P ≫ (A ◁ q) = e ⊗ₘ q := by
    rw [← hK, hKa, hKdef]
    simp only [Category.assoc]
    rw [reassoc_of% hrr]
  have e3 : (A ◁ q) ≫ P ≫ D.adjoint K = e ⊗ₘ q := by
    rw [hKa, ← e2, hKdef]
    simp only [Category.assoc]
  have e4 : (q ▷ A) ≫ D.adjoint P ≫ P ≫ (q ▷ A) = q ⊗ₘ e := by
    rw [reassoc_of% hP', ← whisker_exchange_assoc]
    rw [hrr, ← MonoidalCategory.tensorHom_def']
  have e5 : D.adjoint K ≫ P ≫ (q ▷ A) = q ⊗ₘ e := by
    rw [← hK', hKa, hKdef]
    simp only [Category.assoc]
    rw [reassoc_of% hll]
  have e6 : (q ▷ A) ≫ D.adjoint P ≫ K = q ⊗ₘ e := by
    rw [← e5, hKa, hKdef]
    simp only [Category.assoc]
  have hF : (A ◁ q) ≫ P - K = 0 := by
    apply hpos
    rw [map_sub, D.adjoint_comp, hl, Preadditive.sub_comp, Preadditive.comp_sub, Preadditive.comp_sub]
    simp only [Category.assoc]
    rw [e1, e3, e2, hK, sub_self]
  have hG : P ≫ (q ▷ A) - K = 0 := by
    have h0 : D.adjoint (P ≫ (q ▷ A) - K) = 0 := by
      apply hpos
      rw [D.adjoint_adjoint, map_sub, D.adjoint_comp, hr, Preadditive.sub_comp, Preadditive.comp_sub,
        Preadditive.comp_sub]
      simp only [Category.assoc]
      rw [e4, e6, e5, hK', sub_self]
    rw [← D.adjoint_adjoint (P ≫ (q ▷ A) - K), h0, map_zero]
  rw [sub_eq_zero.1 hF, sub_eq_zero.1 hG]

end Positive

/-! ### Passing the product and the unit of the passed object -/

section Reverse

variable {A B : C} {eA : A ⟶ A} {eB : B ⟶ B}

/-- **A crossing passes the product of the passed object** when its inverse on the ranges is natural for that
product as the moving object. -/
theorem whiskerLeft_mul_of_reverse (X : A ⊗ B ⟶ B ⊗ A) (Y : B ⊗ A ⟶ A ⊗ B) (M : B ⊗ B ⟶ B)
    (heA : eA ≫ eA = eA) (heB : eB ≫ eB = eB) (hXY : X ≫ Y = eA ⊗ₘ eB) (hYX : Y ≫ X = eB ⊗ₘ eA)
    (hX : X ≫ (eB ⊗ₘ eA) = X) (hM : (eB ⊗ₘ eB) ≫ M = M) (hM' : M ≫ eB = M)
    (hY : (M ▷ A) ≫ Y = (α_ B B A).hom ≫ (B ◁ Y) ≫ (α_ B A B).inv ≫ (Y ▷ B) ≫ (α_ A B B).hom ≫ (A ◁ M)) :
    (A ◁ M) ≫ X = (α_ A B B).inv ≫ (X ▷ B) ≫ (α_ B A B).hom ≫ (B ◁ X) ≫ (α_ B B A).inv ≫ (M ▷ A) := by
  have hXe : X ≫ (B ◁ eA) = X := by
    conv_lhs => rw [← hX]
    rw [Category.assoc, ← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom, heA,
      Category.comp_id, hX]
  have hMe : (B ◁ eB) ≫ M = M := by
    conv_lhs => rw [← hM]
    rw [← Category.assoc, ← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom, heB,
      Category.id_comp, hM]
  have hMe' : (eB ▷ B) ≫ M = M := by
    conv_lhs => rw [← hM]
    rw [← Category.assoc, ← MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom, heB,
      Category.id_comp, hM]
  set Z := (α_ A B B).inv ≫ (X ▷ B) ≫ (α_ B A B).hom ≫ (B ◁ X) ≫ (α_ B B A).inv ≫ (M ▷ A) with hZdef
  have hL : ((A ◁ M) ≫ X) ≫ Y = eA ⊗ₘ M := by
    rw [Category.assoc, hXY, ← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
      Category.id_comp, hM']
  have hmid : (α_ B A B).hom ≫ (B ◁ (eA ⊗ₘ eB)) ≫ (α_ B A B).inv = ((B ◁ eA) ▷ B) ≫ ((B ⊗ A) ◁ eB) := by
    rw [MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_comp]
    monoidal
  have h3 : (α_ A B B).inv ≫ ((eA ⊗ₘ eB) ▷ B) ≫ (α_ A B B).hom = eA ⊗ₘ (eB ▷ B) := by
    rw [MonoidalCategory.tensorHom_def, MonoidalCategory.comp_whiskerRight, MonoidalCategory.tensorHom_def]
    monoidal
  have hZ : Z ≫ Y = eA ⊗ₘ M := by
    rw [hZdef]
    simp only [Category.assoc]
    rw [hY, Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hXY, reassoc_of% hmid,
      ← MonoidalCategory.comp_whiskerRight_assoc, hXe, whisker_exchange_assoc,
      MonoidalCategory.associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp, hMe,
      ← MonoidalCategory.comp_whiskerRight_assoc, hXY, reassoc_of% h3, ← MonoidalCategory.id_tensorHom,
      MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id, hMe']
  have hZe : Z ≫ (eB ⊗ₘ eA) = Z := by
    rw [hZdef]
    simp only [Category.assoc]
    rw [← MonoidalCategory.tensorHom_id M A, MonoidalCategory.tensorHom_comp_tensorHom, hM', Category.id_comp,
      MonoidalCategory.tensorHom_def', ← MonoidalCategory.associator_inv_naturality_right_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, hXe, MonoidalCategory.tensorHom_id]
  calc (A ◁ M) ≫ X = ((A ◁ M) ≫ X) ≫ (eB ⊗ₘ eA) := by rw [Category.assoc, hX]
    _ = ((A ◁ M) ≫ X) ≫ Y ≫ X := by rw [hYX]
    _ = (eA ⊗ₘ M) ≫ X := by rw [← Category.assoc, hL]
    _ = (Z ≫ Y) ≫ X := by rw [hZ]
    _ = Z := by rw [Category.assoc, hYX, hZe]

/-- **A crossing passes the unit of the passed object** when its inverse on the ranges flips that unit as the
moving object. -/
theorem whiskerLeft_unit_of_reverse (X : A ⊗ B ⟶ B ⊗ A) (Y : B ⊗ A ⟶ A ⊗ B) (U : 𝟙_ C ⟶ B)
    (hYX : Y ≫ X = eB ⊗ₘ eA) (hX : (eA ⊗ₘ eB) ≫ X = X) (hU : U ≫ eB = U)
    (hY : (U ▷ A) ≫ Y = (λ_ A).hom ≫ eA ≫ (ρ_ A).inv ≫ (A ◁ U)) :
    (A ◁ U) ≫ X = (ρ_ A).hom ≫ (λ_ A).inv ≫ (U ▷ A) ≫ (B ◁ eA) := by
  have h0 : (A ◁ U) ≫ (eA ⊗ₘ eB) = (eA ▷ 𝟙_ C) ≫ (A ◁ U) := by
    rw [MonoidalCategory.tensorHom_def', ← MonoidalCategory.whiskerLeft_comp_assoc, hU, whisker_exchange]
  have h1 : (A ◁ U) ≫ X = (eA ▷ 𝟙_ C) ≫ (A ◁ U) ≫ X := by
    conv_lhs => rw [← hX]
    rw [← Category.assoc, h0, Category.assoc]
  have h2 : (U ▷ A) ≫ (eB ⊗ₘ eA) = (U ▷ A) ≫ (B ◁ eA) := by
    rw [MonoidalCategory.tensorHom_def, ← MonoidalCategory.comp_whiskerRight_assoc, hU]
  have hρ : eA ▷ 𝟙_ C = (ρ_ A).hom ≫ eA ≫ (ρ_ A).inv := by
    rw [MonoidalCategory.rightUnitor_inv_naturality, Iso.hom_inv_id_assoc]
  rw [h1, hρ]
  calc ((ρ_ A).hom ≫ eA ≫ (ρ_ A).inv) ≫ (A ◁ U) ≫ X =
        (ρ_ A).hom ≫ (λ_ A).inv ≫ ((λ_ A).hom ≫ eA ≫ (ρ_ A).inv ≫ (A ◁ U)) ≫ X := by
          simp only [Category.assoc, Iso.inv_hom_id_assoc]
    _ = (ρ_ A).hom ≫ (λ_ A).inv ≫ ((U ▷ A) ≫ Y) ≫ X := by rw [hY]
    _ = (ρ_ A).hom ≫ (λ_ A).inv ≫ (U ▷ A) ≫ (B ◁ eA) := by rw [Category.assoc, hYX, h2]

end Reverse

end SymPlGH.Evaluation.Odd.Structure
