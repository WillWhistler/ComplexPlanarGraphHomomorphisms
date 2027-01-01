module

public import SymPlGH.Evaluation.Odd.Fine.HostFrobenius
public import SymPlGH.Evaluation.Odd.Chains.CentralCorner
public import SymPlGH.Evaluation.Odd.Chains.PositionCorner
public import SymPlGH.Evaluation.Odd.Detectors.DensityCarriers
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The twist of two strands: the reversed twist, the nested cups and the cut by central splits (Lemma 15.16)

Lemma 15.16, Section 15 (the crossing of the two probes at the matching cut).

For special dagger Frobenius algebras `A_R`, `A_L` and a twist `τ : L ⊗ R → R ⊗ L` with the passage laws
(`TwistPassage`):

* `TwistPassage.symm`: `τ^*` is a twist of `A_L` through `A_R` with the same laws;
* `TwistPassage.cupR_pass`, `TwistPassage.cupL_pass`: the cup `η μ^*` of `A_R` passes `A_L` through two crossings `τ`,
  and the cup of `A_L` passes `A_R` through two crossings `τ^*`;
* `TwistPassage.nestedCups` (Lemma 15.16): `τ ⊗ τ^*` carries the cup of `A_R` inside the cup of `A_L` to the cup of
  `A_L` inside the cup of `A_R`, the nested cups being those of `Detectors.nestCup`: the cup of `A_R` crosses the first
  leg of the cup of `A_L` by `τ` and the second by `τ^*`, which is the passage of the cup of `A_L` through `A_R`;
* `TwistPassage.cut`: for central splits `j_L`, `j_R` of `A_L`, `A_R` whose range projections pass `τ` slot by slot, the
  cut `(j_L ⊗ j_R) τ (j_R^* ⊗ j_L^*)` is a twist of the cut algebras with the same laws. The adjoints `j^*` carry the
  products, units and `τ` of the algebras to those of the cuts, and they are split by `j`, so each law of the cut
  is the law of `τ` read through them;
* `cutTwist_passR`, `cutTwist_passL`: a map of one algebra that passes `τ` in its slot and commutes with the range
  projection of its split passes the cut in its slot, cut by the split;
* `TwistPassage.cut_positions`, `cutTwist_passR_positions`, `cutTwist_passL_positions`: for splits onto the actions of
  positions `z_R`, `z_L` (endomorphisms of the unit), with `z_R` commuting with `A_L` and `z_L` with `A_R`, the range
  projections pass every map in their slots (`position_commD`, `position_commZ`), and every map commutes with them
  (`unitLeft_natural`), so the cut and the transfer need no further input.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C}

/-- Two points of the unit placed side by side in either order: `g ≫ λ⁻¹ ≫ (f ▷ Y) = f ≫ ρ⁻¹ ≫ (X ◁ g)`. -/
theorem unitPoints_exchange {X Y : C} (f : 𝟙_ C ⟶ X) (g : 𝟙_ C ⟶ Y) :
    g ≫ (λ_ Y).inv ≫ (f ▷ Y) = f ≫ (ρ_ X).inv ≫ (X ◁ g) := by
  rw [← Category.assoc, MonoidalCategory.leftUnitor_inv_naturality, Category.assoc,
    MonoidalCategory.whisker_exchange, unitors_inv_equal, ← Category.assoc,
    ← MonoidalCategory.rightUnitor_inv_naturality, Category.assoc]

namespace TwistPassage

variable {AR AL : FrobeniusAlgebra D} {τ : AL.obj ⊗ AR.obj ⟶ AR.obj ⊗ AL.obj} (h : TwistPassage AR AL τ)
include h

/-- **The reversed twist**: `τ^*` is a twist of `A_L` through `A_R` with the same laws. -/
theorem symm : TwistPassage AL AR (D.adjoint τ) where
  unitary := by rw [D.adjoint_adjoint]; exact h.unitary'
  unitary' := by rw [D.adjoint_adjoint]; exact h.unitary
  natR := h.natL'
  natL' := by rw [D.adjoint_adjoint]; exact h.natR
  unitR := h.unitL'
  unitL' := by rw [D.adjoint_adjoint]; exact h.unitR

/-- **The cup of `A_R` passes `A_L` through two crossings `τ`** (the unit flip and the passage of the coproduct). -/
theorem cupR_pass : (AL.obj ◁ (AR.unit ≫ D.adjoint AR.mul)) ≫ (α_ AL.obj AR.obj AR.obj).inv ≫ (τ ▷ AR.obj) ≫
    (α_ AR.obj AL.obj AR.obj).hom ≫ (AR.obj ◁ τ) ≫ (α_ AR.obj AR.obj AL.obj).inv =
      ((ρ_ AL.obj).hom ≫ (λ_ AL.obj).inv) ≫ ((AR.unit ≫ D.adjoint AR.mul) ▷ AL.obj) := by
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, ← h.natR_adjoint, ← Category.assoc, h.unitR,
    MonoidalCategory.comp_whiskerRight]
  simp only [Category.assoc]

/-- **The cup of `A_L` passes `A_R` through two crossings `τ^*`.** -/
theorem cupL_pass : (AR.obj ◁ (AL.unit ≫ D.adjoint AL.mul)) ≫ (α_ AR.obj AL.obj AL.obj).inv ≫
    (D.adjoint τ ▷ AL.obj) ≫ (α_ AL.obj AR.obj AL.obj).hom ≫ (AL.obj ◁ D.adjoint τ) ≫
      (α_ AL.obj AL.obj AR.obj).inv =
      ((ρ_ AR.obj).hom ≫ (λ_ AR.obj).inv) ≫ ((AL.unit ≫ D.adjoint AL.mul) ▷ AR.obj) :=
  h.symm.cupR_pass

/-- The cup of `A_R` next to `A_L`, crossed by `τ` on its first leg, is the cup crossed by `τ^*` on its second leg. -/
theorem cupR_cross : (AL.obj ◁ (AR.unit ≫ D.adjoint AR.mul)) ≫ (α_ AL.obj AR.obj AR.obj).inv ≫ (τ ▷ AR.obj) =
    ((ρ_ AL.obj).hom ≫ (λ_ AL.obj).inv) ≫ ((AR.unit ≫ D.adjoint AR.mul) ▷ AL.obj) ≫
      (α_ AR.obj AR.obj AL.obj).hom ≫ (AR.obj ◁ D.adjoint τ) ≫ (α_ AR.obj AL.obj AR.obj).inv := by
  have hinv : ((α_ AR.obj AL.obj AR.obj).hom ≫ (AR.obj ◁ τ) ≫ (α_ AR.obj AR.obj AL.obj).inv) ≫
      ((α_ AR.obj AR.obj AL.obj).hom ≫ (AR.obj ◁ D.adjoint τ) ≫ (α_ AR.obj AL.obj AR.obj).inv) = 𝟙 _ := by
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, h.unitary', MonoidalCategory.whiskerLeft_id,
      Category.id_comp, Iso.hom_inv_id]
  calc (AL.obj ◁ (AR.unit ≫ D.adjoint AR.mul)) ≫ (α_ AL.obj AR.obj AR.obj).inv ≫ (τ ▷ AR.obj)
      = ((AL.obj ◁ (AR.unit ≫ D.adjoint AR.mul)) ≫ (α_ AL.obj AR.obj AR.obj).inv ≫ (τ ▷ AR.obj)) ≫
          (((α_ AR.obj AL.obj AR.obj).hom ≫ (AR.obj ◁ τ) ≫ (α_ AR.obj AR.obj AL.obj).inv) ≫
            ((α_ AR.obj AR.obj AL.obj).hom ≫ (AR.obj ◁ D.adjoint τ) ≫ (α_ AR.obj AL.obj AR.obj).inv)) := by
        rw [hinv, Category.comp_id]
    _ = ((AL.obj ◁ (AR.unit ≫ D.adjoint AR.mul)) ≫ (α_ AL.obj AR.obj AR.obj).inv ≫ (τ ▷ AR.obj) ≫
          (α_ AR.obj AL.obj AR.obj).hom ≫ (AR.obj ◁ τ) ≫ (α_ AR.obj AR.obj AL.obj).inv) ≫
          ((α_ AR.obj AR.obj AL.obj).hom ≫ (AR.obj ◁ D.adjoint τ) ≫ (α_ AR.obj AL.obj AR.obj).inv) := by
        simp only [Category.assoc]
    _ = _ := by rw [h.cupR_pass]; simp only [Category.assoc]

/-- **The nested cups** (Lemma 15.16): `τ ⊗ τ^*` carries the cup of `A_R` inside the cup of `A_L` to the cup of
`A_L` inside the cup of `A_R` (the nested cups of `Detectors.nestCup`). -/
theorem nestedCups :
    Detectors.nestCup (AL.unit ≫ D.adjoint AL.mul) (AR.unit ≫ D.adjoint AR.mul) ≫ (τ ⊗ₘ D.adjoint τ) =
      Detectors.nestCup (AR.unit ≫ D.adjoint AR.mul) (AL.unit ≫ D.adjoint AL.mul) := by
  have h1 := h.cupR_cross
  have h2 := h.cupL_pass
  have hx := unitPoints_exchange (AR.unit ≫ D.adjoint AR.mul) (AL.unit ≫ D.adjoint AL.mul)
  unfold Detectors.nestCup
  calc ((AL.unit ≫ D.adjoint AL.mul) ≫ (AL.obj ◁ ((λ_ AL.obj).inv ≫ ((AR.unit ≫ D.adjoint AR.mul) ▷ AL.obj))) ≫
        (AL.obj ◁ (α_ AR.obj AR.obj AL.obj).hom) ≫ (α_ AL.obj AR.obj (AR.obj ⊗ AL.obj)).inv) ≫
        (τ ⊗ₘ D.adjoint τ)
      = (AL.unit ≫ D.adjoint AL.mul) ⊗≫ (((AL.obj ◁ (AR.unit ≫ D.adjoint AR.mul)) ≫
          (α_ AL.obj AR.obj AR.obj).inv ≫ (τ ▷ AR.obj)) ▷ AL.obj) ⊗≫ ((AR.obj ⊗ AL.obj) ◁ D.adjoint τ) := by
        rw [MonoidalCategory.tensorHom_def]
        monoidal
    _ = (AL.unit ≫ D.adjoint AL.mul) ⊗≫ ((((ρ_ AL.obj).hom ≫ (λ_ AL.obj).inv) ≫
          ((AR.unit ≫ D.adjoint AR.mul) ▷ AL.obj) ≫ (α_ AR.obj AR.obj AL.obj).hom ≫ (AR.obj ◁ D.adjoint τ) ≫
            (α_ AR.obj AL.obj AR.obj).inv) ▷ AL.obj) ⊗≫ ((AR.obj ⊗ AL.obj) ◁ D.adjoint τ) := by
        rw [h1]
    _ = ((AL.unit ≫ D.adjoint AL.mul) ≫ (λ_ (AL.obj ⊗ AL.obj)).inv ≫
          ((AR.unit ≫ D.adjoint AR.mul) ▷ (AL.obj ⊗ AL.obj))) ⊗≫
          (AR.obj ◁ ((D.adjoint τ ▷ AL.obj) ⊗≫ (AL.obj ◁ D.adjoint τ))) ⊗≫ 𝟙 _ := by
        monoidal
    _ = ((AR.unit ≫ D.adjoint AR.mul) ≫ (ρ_ (AR.obj ⊗ AR.obj)).inv ≫
          ((AR.obj ⊗ AR.obj) ◁ (AL.unit ≫ D.adjoint AL.mul))) ⊗≫
          (AR.obj ◁ ((D.adjoint τ ▷ AL.obj) ⊗≫ (AL.obj ◁ D.adjoint τ))) ⊗≫ 𝟙 _ := by
        rw [hx]
    _ = (AR.unit ≫ D.adjoint AR.mul) ⊗≫ (AR.obj ◁ ((AR.obj ◁ (AL.unit ≫ D.adjoint AL.mul)) ≫
          (α_ AR.obj AL.obj AL.obj).inv ≫ (D.adjoint τ ▷ AL.obj) ≫ (α_ AL.obj AR.obj AL.obj).hom ≫
            (AL.obj ◁ D.adjoint τ) ≫ (α_ AL.obj AL.obj AR.obj).inv)) ⊗≫ 𝟙 _ := by
        monoidal
    _ = (AR.unit ≫ D.adjoint AR.mul) ⊗≫ (AR.obj ◁ (((ρ_ AR.obj).hom ≫ (λ_ AR.obj).inv) ≫
          ((AL.unit ≫ D.adjoint AL.mul) ▷ AR.obj))) ⊗≫ 𝟙 _ := by
        rw [h2]
    _ = _ := by monoidal

end TwistPassage

/-! ### The cut of a twist by central splits -/

section Cut

variable {AR AL : FrobeniusAlgebra D} (SR : CentralSplit AR) (SL : CentralSplit AL)

/-- **The cut of a twist** through central splits `j_R`, `j_L`: `(j_L ⊗ j_R) τ (j_R^* ⊗ j_L^*)`. -/
def cutTwist (τ : AL.obj ⊗ AR.obj ⟶ AR.obj ⊗ AL.obj) : SL.E ⊗ SR.E ⟶ SR.E ⊗ SL.E :=
  (SL.j ⊗ₘ SR.j) ≫ τ ≫ (D.adjoint SR.j ⊗ₘ D.adjoint SL.j)

variable {SR SL} {τ : AL.obj ⊗ AR.obj ⟶ AR.obj ⊗ AL.obj}

/-- A map with a section cancels on the left. -/
private theorem cancel_split {X Y Z : C} {r : X ⟶ Y} {s : Y ⟶ X} (hs : s ≫ r = 𝟙 Y) {f g : Y ⟶ Z}
    (h : r ≫ f = r ≫ g) : f = g := by
  rw [← Category.id_comp f, ← hs, Category.assoc, h, ← Category.assoc, hs, Category.id_comp]

private theorem split_j_π {Z : FrobeniusAlgebra D} (S : CentralSplit Z) : S.j ≫ (D.adjoint S.j ≫ S.j) = S.j := by
  rw [← Category.assoc, S.iso, Category.id_comp]

/-- The adjoint of the cut is the cut of the adjoint. -/
theorem adjoint_cutTwist : D.adjoint (cutTwist SR SL τ) = cutTwist SL SR (D.adjoint τ) := by
  unfold cutTwist
  rw [D.adjoint_comp, D.adjoint_comp, adjoint_tensorHom', adjoint_tensorHom', D.adjoint_adjoint,
    D.adjoint_adjoint, Category.assoc]

/-- The range projections of the splits pass `τ` together when they pass it slot by slot. -/
theorem splitProj_tensor_comm (hL : ((D.adjoint SL.j ≫ SL.j) ▷ AR.obj) ≫ τ = τ ≫ (AR.obj ◁ (D.adjoint SL.j ≫ SL.j)))
    (hR : (AL.obj ◁ (D.adjoint SR.j ≫ SR.j)) ≫ τ = τ ≫ ((D.adjoint SR.j ≫ SR.j) ▷ AL.obj)) :
    ((D.adjoint SL.j ≫ SL.j) ⊗ₘ (D.adjoint SR.j ≫ SR.j)) ≫ τ =
      τ ≫ ((D.adjoint SR.j ≫ SR.j) ⊗ₘ (D.adjoint SL.j ≫ SL.j)) := by
  rw [MonoidalCategory.tensorHom_def, Category.assoc, hR, ← Category.assoc, hL, Category.assoc,
    ← MonoidalCategory.tensorHom_def']

variable (hcov : ((D.adjoint SL.j ≫ SL.j) ⊗ₘ (D.adjoint SR.j ≫ SR.j)) ≫ τ =
  τ ≫ ((D.adjoint SR.j ≫ SR.j) ⊗ₘ (D.adjoint SL.j ≫ SL.j)))
include hcov

/-- **The adjoints of the splits carry the twist to its cut.** -/
theorem cutTwist_intertwine :
    (D.adjoint SL.j ⊗ₘ D.adjoint SR.j) ≫ cutTwist SR SL τ = τ ≫ (D.adjoint SR.j ⊗ₘ D.adjoint SL.j) := by
  unfold cutTwist
  rw [← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom, ← Category.assoc, hcov, Category.assoc,
    MonoidalCategory.tensorHom_comp_tensorHom, SR.π_adj, SL.π_adj]

/-- **The splits carry the cut to the twist.** -/
theorem cutTwist_j : cutTwist SR SL τ ≫ (SR.j ⊗ₘ SL.j) = (SL.j ⊗ₘ SR.j) ≫ τ := by
  unfold cutTwist
  rw [Category.assoc, Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom, ← hcov, ← Category.assoc,
    MonoidalCategory.tensorHom_comp_tensorHom, split_j_π, split_j_π]

/-- The covariance of the projections for the adjoint of the twist. -/
theorem splitProj_tensor_comm_adjoint :
    ((D.adjoint SR.j ≫ SR.j) ⊗ₘ (D.adjoint SL.j ≫ SL.j)) ≫ D.adjoint τ =
      D.adjoint τ ≫ ((D.adjoint SL.j ≫ SL.j) ⊗ₘ (D.adjoint SR.j ≫ SR.j)) := by
  have hs : ∀ {Z : FrobeniusAlgebra D} (S : CentralSplit Z), D.adjoint (D.adjoint S.j ≫ S.j) = D.adjoint S.j ≫ S.j :=
    fun S => by rw [D.adjoint_comp, D.adjoint_adjoint]
  have h := congrArg D.adjoint hcov
  rw [D.adjoint_comp, D.adjoint_comp, adjoint_tensorHom', adjoint_tensorHom', hs, hs] at h
  exact h.symm

omit hcov in
/-- The cut of the product, read through the adjoint of the split: `(j^* ⊗ j^*) m_E = m j^*`. -/
private theorem split_mul {Z : FrobeniusAlgebra D} (S : CentralSplit Z) :
    (D.adjoint S.j ⊗ₘ D.adjoint S.j) ≫ S.mul = Z.mul ≫ D.adjoint S.j := by
  rw [MonoidalCategory.tensorHom_def, Category.assoc]
  exact S.retract.hmul

/-- The passage of the product of `A_R` through the cut (the first passage law of the cut). -/
private theorem cut_natR (h : TwistPassage AR AL τ) :
    (SL.E ◁ SR.mul) ≫ cutTwist SR SL τ = ((α_ SL.E SR.E SR.E).inv ≫ (cutTwist SR SL τ ▷ SR.E) ≫
      (α_ SR.E SL.E SR.E).hom ≫ (SR.E ◁ cutTwist SR SL τ) ≫ (α_ SR.E SR.E SL.E).inv) ≫ (SR.mul ▷ SL.E) := by
  have hint := cutTwist_intertwine hcov
  have hmul := split_mul SR
  have hs : (SL.j ⊗ₘ (SR.j ⊗ₘ SR.j)) ≫ (D.adjoint SL.j ⊗ₘ (D.adjoint SR.j ⊗ₘ D.adjoint SR.j)) = 𝟙 _ := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom, SL.iso, SR.iso,
      MonoidalCategory.id_tensorHom_id, MonoidalCategory.id_tensorHom_id]
  have hP : (α_ AL.obj AR.obj AR.obj).inv ≫ (τ ▷ AR.obj) ≫ (α_ AR.obj AL.obj AR.obj).hom ≫ (AR.obj ◁ τ) ≫
      (α_ AR.obj AR.obj AL.obj).inv ≫ ((D.adjoint SR.j ⊗ₘ D.adjoint SR.j) ⊗ₘ D.adjoint SL.j) =
      (D.adjoint SL.j ⊗ₘ (D.adjoint SR.j ⊗ₘ D.adjoint SR.j)) ≫ (α_ SL.E SR.E SR.E).inv ≫
        (cutTwist SR SL τ ▷ SR.E) ≫ (α_ SR.E SL.E SR.E).hom ≫ (SR.E ◁ cutTwist SR SL τ) ≫
          (α_ SR.E SR.E SL.E).inv := by
    rw [MonoidalCategory.associator_inv_naturality_assoc, MonoidalCategory.tensorHom_comp_whiskerRight_assoc,
      hint, ← MonoidalCategory.whiskerRight_comp_tensorHom_assoc, MonoidalCategory.associator_naturality_assoc,
      MonoidalCategory.tensorHom_comp_whiskerLeft_assoc, hint, ← MonoidalCategory.whiskerLeft_comp_tensorHom_assoc,
      MonoidalCategory.associator_inv_naturality]
  refine cancel_split hs ?_
  calc (D.adjoint SL.j ⊗ₘ (D.adjoint SR.j ⊗ₘ D.adjoint SR.j)) ≫ (SL.E ◁ SR.mul) ≫ cutTwist SR SL τ
      = (AL.obj ◁ AR.mul) ≫ (D.adjoint SL.j ⊗ₘ D.adjoint SR.j) ≫ cutTwist SR SL τ := by
        rw [← Category.assoc, MonoidalCategory.tensorHom_comp_whiskerLeft, hmul,
          ← MonoidalCategory.whiskerLeft_comp_tensorHom, Category.assoc]
    _ = ((α_ AL.obj AR.obj AR.obj).inv ≫ (τ ▷ AR.obj) ≫ (α_ AR.obj AL.obj AR.obj).hom ≫ (AR.obj ◁ τ) ≫
          (α_ AR.obj AR.obj AL.obj).inv) ≫ (AR.mul ▷ AL.obj) ≫ (D.adjoint SR.j ⊗ₘ D.adjoint SL.j) := by
        rw [hint, ← Category.assoc, h.natR, Category.assoc]
    _ = ((α_ AL.obj AR.obj AR.obj).inv ≫ (τ ▷ AR.obj) ≫ (α_ AR.obj AL.obj AR.obj).hom ≫ (AR.obj ◁ τ) ≫
          (α_ AR.obj AR.obj AL.obj).inv) ≫ ((D.adjoint SR.j ⊗ₘ D.adjoint SR.j) ⊗ₘ D.adjoint SL.j) ≫
            (SR.mul ▷ SL.E) := by
        rw [MonoidalCategory.whiskerRight_comp_tensorHom, ← hmul, ← MonoidalCategory.tensorHom_comp_whiskerRight]
    _ = (D.adjoint SL.j ⊗ₘ (D.adjoint SR.j ⊗ₘ D.adjoint SR.j)) ≫ ((α_ SL.E SR.E SR.E).inv ≫
          (cutTwist SR SL τ ▷ SR.E) ≫ (α_ SR.E SL.E SR.E).hom ≫ (SR.E ◁ cutTwist SR SL τ) ≫
            (α_ SR.E SR.E SL.E).inv) ≫ (SR.mul ▷ SL.E) := by
        simp only [Category.assoc]
        rw [reassoc_of% hP]

/-- The flip of the unit of `A_R` through the cut. -/
private theorem cut_unitR (h : TwistPassage AR AL τ) :
    (SL.E ◁ SR.unit) ≫ cutTwist SR SL τ = ((ρ_ SL.E).hom ≫ (λ_ SL.E).inv) ≫ (SR.unit ▷ SL.E) := by
  have hint := cutTwist_intertwine hcov
  have hs : (SL.j ▷ 𝟙_ C) ≫ (D.adjoint SL.j ▷ 𝟙_ C) = 𝟙 _ := by
    rw [← MonoidalCategory.comp_whiskerRight, SL.iso, MonoidalCategory.id_whiskerRight]
  have hu : SR.unit = AR.unit ≫ D.adjoint SR.j := rfl
  refine cancel_split hs ?_
  calc (D.adjoint SL.j ▷ 𝟙_ C) ≫ (SL.E ◁ SR.unit) ≫ cutTwist SR SL τ
      = (AL.obj ◁ AR.unit) ≫ (D.adjoint SL.j ⊗ₘ D.adjoint SR.j) ≫ cutTwist SR SL τ := by
        rw [← Category.assoc, ← MonoidalCategory.tensorHom_def, hu, ← MonoidalCategory.whiskerLeft_comp_tensorHom,
          Category.assoc]
    _ = ((ρ_ AL.obj).hom ≫ (λ_ AL.obj).inv) ≫ ((AR.unit ≫ D.adjoint SR.j) ⊗ₘ D.adjoint SL.j) := by
        rw [hint, ← Category.assoc, h.unitR, Category.assoc, MonoidalCategory.whiskerRight_comp_tensorHom]
    _ = (D.adjoint SL.j ▷ 𝟙_ C) ≫ ((ρ_ SL.E).hom ≫ (λ_ SL.E).inv) ≫ (SR.unit ▷ SL.E) := by
        rw [hu]
        simp only [Category.assoc]
        rw [← Category.assoc (D.adjoint SL.j ▷ 𝟙_ C), MonoidalCategory.rightUnitor_naturality, Category.assoc,
          ← Category.assoc (D.adjoint SL.j), MonoidalCategory.leftUnitor_inv_naturality, Category.assoc,
          ← MonoidalCategory.tensorHom_def']

omit hcov in
/-- **The cut of a twist** (Lemma 15.16 at a corner): for central splits whose range projections pass `τ` slot by
slot, the cut of `τ` is a twist of the cut algebras with the passage laws. -/
theorem TwistPassage.cut (h : TwistPassage AR AL τ)
    (hL : ((D.adjoint SL.j ≫ SL.j) ▷ AR.obj) ≫ τ = τ ≫ (AR.obj ◁ (D.adjoint SL.j ≫ SL.j)))
    (hR : (AL.obj ◁ (D.adjoint SR.j ≫ SR.j)) ≫ τ = τ ≫ ((D.adjoint SR.j ≫ SR.j) ▷ AL.obj)) :
    TwistPassage SR.retract.alg SL.retract.alg (cutTwist SR SL τ) := by
  have hcov := splitProj_tensor_comm hL hR
  have hcov' := splitProj_tensor_comm_adjoint hcov
  have hint := cutTwist_intertwine hcov
  have hj := cutTwist_j hcov
  have hadj : D.adjoint (cutTwist SR SL τ) = (SR.j ⊗ₘ SL.j) ≫ D.adjoint τ ≫ (D.adjoint SL.j ⊗ₘ D.adjoint SR.j) :=
    adjoint_cutTwist
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change D.adjoint (cutTwist SR SL τ) ≫ cutTwist SR SL τ = 𝟙 (SR.E ⊗ SL.E)
    rw [hadj, Category.assoc, Category.assoc, hint, ← Category.assoc (D.adjoint τ), h.unitary, Category.id_comp,
      MonoidalCategory.tensorHom_comp_tensorHom, SR.iso, SL.iso, MonoidalCategory.id_tensorHom_id]
  · change cutTwist SR SL τ ≫ D.adjoint (cutTwist SR SL τ) = 𝟙 (SL.E ⊗ SR.E)
    rw [hadj, ← Category.assoc, hj, Category.assoc, ← Category.assoc τ, h.unitary', Category.id_comp,
      MonoidalCategory.tensorHom_comp_tensorHom, SL.iso, SR.iso, MonoidalCategory.id_tensorHom_id]
  · exact cut_natR hcov h
  · change (SR.E ◁ SL.mul) ≫ D.adjoint (cutTwist SR SL τ) = ((α_ SR.E SL.E SL.E).inv ≫
      (D.adjoint (cutTwist SR SL τ) ▷ SL.E) ≫ (α_ SL.E SR.E SL.E).hom ≫ (SL.E ◁ D.adjoint (cutTwist SR SL τ)) ≫
        (α_ SL.E SL.E SR.E).inv) ≫ (SL.mul ▷ SR.E)
    rw [adjoint_cutTwist]
    exact cut_natR hcov' h.symm
  · exact cut_unitR hcov h
  · change (SR.E ◁ SL.unit) ≫ D.adjoint (cutTwist SR SL τ) = ((ρ_ SR.E).hom ≫ (λ_ SR.E).inv) ≫ (SL.unit ▷ SR.E)
    rw [adjoint_cutTwist]
    exact cut_unitR hcov' h.symm

/-- **A map of `A_R` passing `τ` in its slot passes the cut in its slot**, cut by the split it keeps. -/
theorem cutTwist_passR {f : AR.obj ⟶ AR.obj} (hf : f ≫ (D.adjoint SR.j ≫ SR.j) = (D.adjoint SR.j ≫ SR.j) ≫ f)
    (hτf : (AL.obj ◁ f) ≫ τ = τ ≫ (f ▷ AL.obj)) :
    (SL.E ◁ (SR.j ≫ f ≫ D.adjoint SR.j)) ≫ cutTwist SR SL τ =
      cutTwist SR SL τ ≫ ((SR.j ≫ f ≫ D.adjoint SR.j) ▷ SL.E) := by
  have hint := cutTwist_intertwine hcov
  have hrf : D.adjoint SR.j ≫ SR.j ≫ f ≫ D.adjoint SR.j = f ≫ D.adjoint SR.j := by
    rw [← Category.assoc, ← Category.assoc, ← hf, Category.assoc, SR.π_adj]
  have hs : (SL.j ⊗ₘ SR.j) ≫ (D.adjoint SL.j ⊗ₘ D.adjoint SR.j) = 𝟙 _ := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom, SL.iso, SR.iso, MonoidalCategory.id_tensorHom_id]
  refine cancel_split hs ?_
  calc (D.adjoint SL.j ⊗ₘ D.adjoint SR.j) ≫ (SL.E ◁ (SR.j ≫ f ≫ D.adjoint SR.j)) ≫ cutTwist SR SL τ
      = (AL.obj ◁ f) ≫ (D.adjoint SL.j ⊗ₘ D.adjoint SR.j) ≫ cutTwist SR SL τ := by
        rw [← Category.assoc, MonoidalCategory.tensorHom_comp_whiskerLeft, hrf,
          ← MonoidalCategory.whiskerLeft_comp_tensorHom, Category.assoc]
    _ = τ ≫ ((f ≫ D.adjoint SR.j) ⊗ₘ D.adjoint SL.j) := by
        rw [hint, ← Category.assoc, hτf, Category.assoc, MonoidalCategory.whiskerRight_comp_tensorHom]
    _ = (D.adjoint SL.j ⊗ₘ D.adjoint SR.j) ≫ cutTwist SR SL τ ≫ ((SR.j ≫ f ≫ D.adjoint SR.j) ▷ SL.E) := by
        rw [← Category.assoc, hint, Category.assoc, MonoidalCategory.tensorHom_comp_whiskerRight, hrf]

/-- **A map of `A_L` passing `τ` in its slot passes the cut in its slot**, cut by the split it keeps. -/
theorem cutTwist_passL {f : AL.obj ⟶ AL.obj} (hf : f ≫ (D.adjoint SL.j ≫ SL.j) = (D.adjoint SL.j ≫ SL.j) ≫ f)
    (hτf : (f ▷ AR.obj) ≫ τ = τ ≫ (AR.obj ◁ f)) :
    ((SL.j ≫ f ≫ D.adjoint SL.j) ▷ SR.E) ≫ cutTwist SR SL τ =
      cutTwist SR SL τ ≫ (SR.E ◁ (SL.j ≫ f ≫ D.adjoint SL.j)) := by
  have hint := cutTwist_intertwine hcov
  have hrf : D.adjoint SL.j ≫ SL.j ≫ f ≫ D.adjoint SL.j = f ≫ D.adjoint SL.j := by
    rw [← Category.assoc, ← Category.assoc, ← hf, Category.assoc, SL.π_adj]
  have hs : (SL.j ⊗ₘ SR.j) ≫ (D.adjoint SL.j ⊗ₘ D.adjoint SR.j) = 𝟙 _ := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom, SL.iso, SR.iso, MonoidalCategory.id_tensorHom_id]
  refine cancel_split hs ?_
  calc (D.adjoint SL.j ⊗ₘ D.adjoint SR.j) ≫ ((SL.j ≫ f ≫ D.adjoint SL.j) ▷ SR.E) ≫ cutTwist SR SL τ
      = (f ▷ AR.obj) ≫ (D.adjoint SL.j ⊗ₘ D.adjoint SR.j) ≫ cutTwist SR SL τ := by
        rw [← Category.assoc, MonoidalCategory.tensorHom_comp_whiskerRight, hrf,
          ← MonoidalCategory.whiskerRight_comp_tensorHom, Category.assoc]
    _ = τ ≫ (D.adjoint SR.j ⊗ₘ (f ≫ D.adjoint SL.j)) := by
        rw [hint, ← Category.assoc, hτf, Category.assoc, MonoidalCategory.whiskerLeft_comp_tensorHom]
    _ = (D.adjoint SL.j ⊗ₘ D.adjoint SR.j) ≫ cutTwist SR SL τ ≫ (SR.E ◁ (SL.j ≫ f ≫ D.adjoint SL.j)) := by
        rw [← Category.assoc, hint, Category.assoc, MonoidalCategory.tensorHom_comp_whiskerLeft, hrf]

omit hcov in
/-- **The cut of a twist at positions**: for central splits onto the actions of positions `z_R` on `A_R` and `z_L` on
`A_L`, with `z_R` commuting with `A_L` and `z_L` with `A_R`, the cut of `τ` is a twist of the cut algebras. -/
theorem TwistPassage.cut_positions (h : TwistPassage AR AL τ) {zR zL : 𝟙_ C ⟶ 𝟙_ C}
    (hzR : UnitCommutes zR AL.obj) (hzL : UnitCommutes zL AR.obj)
    (hR : D.adjoint SR.j ≫ SR.j = unitLeft zR AR.obj) (hL : D.adjoint SL.j ≫ SL.j = unitLeft zL AL.obj) :
    TwistPassage SR.retract.alg SL.retract.alg (cutTwist SR SL τ) :=
  h.cut (position_commZ τ zL hzL hL) (position_commD τ zR hzR hR)

omit hcov in
/-- **A map of `A_R` passing `τ` in its slot passes the cut at positions in its slot.** -/
theorem cutTwist_passR_positions {zR zL : 𝟙_ C ⟶ 𝟙_ C} (hzR : UnitCommutes zR AL.obj) (hzL : UnitCommutes zL AR.obj)
    (hR : D.adjoint SR.j ≫ SR.j = unitLeft zR AR.obj) (hL : D.adjoint SL.j ≫ SL.j = unitLeft zL AL.obj)
    {f : AR.obj ⟶ AR.obj} (hτf : (AL.obj ◁ f) ≫ τ = τ ≫ (f ▷ AL.obj)) :
    (SL.E ◁ (SR.j ≫ f ≫ D.adjoint SR.j)) ≫ cutTwist SR SL τ =
      cutTwist SR SL τ ≫ ((SR.j ≫ f ≫ D.adjoint SR.j) ▷ SL.E) :=
  cutTwist_passR (splitProj_tensor_comm (position_commZ τ zL hzL hL) (position_commD τ zR hzR hR))
    (by rw [hR]; exact (unitLeft_natural zR f).symm) hτf

omit hcov in
/-- **A map of `A_L` passing `τ` in its slot passes the cut at positions in its slot.** -/
theorem cutTwist_passL_positions {zR zL : 𝟙_ C ⟶ 𝟙_ C} (hzR : UnitCommutes zR AL.obj) (hzL : UnitCommutes zL AR.obj)
    (hR : D.adjoint SR.j ≫ SR.j = unitLeft zR AR.obj) (hL : D.adjoint SL.j ≫ SL.j = unitLeft zL AL.obj)
    {f : AL.obj ⟶ AL.obj} (hτf : (f ▷ AR.obj) ≫ τ = τ ≫ (AR.obj ◁ f)) :
    ((SL.j ≫ f ≫ D.adjoint SL.j) ▷ SR.E) ≫ cutTwist SR SL τ =
      cutTwist SR SL τ ≫ (SR.E ◁ (SL.j ≫ f ≫ D.adjoint SL.j)) :=
  cutTwist_passL (splitProj_tensor_comm (position_commZ τ zL hzL hL) (position_commD τ zR hzR hR))
    (by rw [hL]; exact (unitLeft_natural zL f).symm) hτf

end Cut

end SymPlGH.Evaluation.Odd.Fine
