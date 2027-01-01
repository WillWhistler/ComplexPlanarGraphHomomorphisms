module

public import SymPlGH.Tensor.Category.TensorPow
public import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# Nonzero arrows carried along the factors of a tensor power

See Theorem 13.32. A nonzero arrow into a tensor power of `V` is read factor by factor, from left to
right. Each factor of `V` is resolved into pieces (`∑ i, proj i ≫ incl i = 𝟙 V`), so some piece
keeps the arrow nonzero. A carried object absorbs the piece and emits one factor of the output
object `O` by an arrow with a left inverse. At the end the arrow is still nonzero, into a power of
`O` tensored with the last carry (`PowerTransducer.exists_ne_zero`).

Only left inverses are used, so no dagger and no positivity enter.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Tensor.Symmetry

open CategoryTheory MonoidalCategory Limits

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [MonoidalPreadditive C]

/-- An arrow with a left inverse. -/
def SplitArrow {X Y : C} (u : X ⟶ Y) : Prop := ∃ r : Y ⟶ X, u ≫ r = 𝟙 X

namespace SplitArrow

/-- Identity morphisms are split arrows. -/
theorem id (X : C) : SplitArrow (𝟙 X) := ⟨𝟙 X, Category.comp_id _⟩

/-- The forward morphism of an isomorphism is a split arrow. -/
theorem ofIso {X Y : C} (e : X ≅ Y) : SplitArrow e.hom := ⟨e.inv, e.hom_inv_id⟩

/-- The inverse morphism of an isomorphism is a split arrow. -/
theorem ofIsoInv {X Y : C} (e : X ≅ Y) : SplitArrow e.inv := ⟨e.hom, e.inv_hom_id⟩

/-- Composites of split arrows are split arrows. -/
theorem comp {X Y Z : C} {u : X ⟶ Y} {w : Y ⟶ Z} (hu : SplitArrow u) (hw : SplitArrow w) :
    SplitArrow (u ≫ w) := by
  obtain ⟨r, hr⟩ := hu
  obtain ⟨s, hs⟩ := hw
  exact ⟨s ≫ r, by rw [Category.assoc, ← Category.assoc w, hs, Category.id_comp, hr]⟩

/-- Whiskering a split arrow on the right gives a split arrow. -/
theorem whiskerRight {X Y : C} {u : X ⟶ Y} (hu : SplitArrow u) (Z : C) :
    SplitArrow (u ▷ Z) := by
  obtain ⟨r, hr⟩ := hu
  exact ⟨r ▷ Z, by rw [← comp_whiskerRight, hr, id_whiskerRight]⟩

/-- Whiskering a split arrow on the left gives a split arrow. -/
theorem whiskerLeft (Z : C) {X Y : C} {u : X ⟶ Y} (hu : SplitArrow u) :
    SplitArrow (Z ◁ u) := by
  obtain ⟨r, hr⟩ := hu
  exact ⟨Z ◁ r, by rw [← MonoidalCategory.whiskerLeft_comp, hr, MonoidalCategory.whiskerLeft_id]⟩

/-- Tensor products of split arrows are split arrows. -/
theorem tensorHom {X Y X' Y' : C} {u : X ⟶ Y} {w : X' ⟶ Y'} (hu : SplitArrow u)
    (hw : SplitArrow w) : SplitArrow (u ⊗ₘ w) := by
  rw [tensorHom_def]
  exact (hu.whiskerRight _).comp (hw.whiskerLeft _)

/-- A nonzero arrow stays nonzero after an arrow with a left inverse. -/
theorem comp_ne_zero {X Y Z : C} {f : Z ⟶ X} {u : X ⟶ Y} (hf : f ≠ 0) (hu : SplitArrow u) :
    f ≫ u ≠ 0 := by
  obtain ⟨r, hr⟩ := hu
  intro z
  apply hf
  rw [← Category.comp_id f, ← hr, ← Category.assoc, z, zero_comp]

end SplitArrow

/-- A nonzero arrow followed by the terms of a resolution of the identity is nonzero after one of
them. -/
theorem exists_comp_ne_zero_of_sum {ι : Type*} [Fintype ι] {Y X : C} {P : ι → C}
    (a : ∀ i, X ⟶ P i) (b : ∀ i, P i ⟶ X) (total : ∑ i, a i ≫ b i = 𝟙 X) {f : Y ⟶ X}
    (hf : f ≠ 0) : ∃ i, f ≫ a i ≠ 0 := by
  by_contra h
  push Not at h
  apply hf
  rw [← Category.comp_id f, ← total, Preadditive.comp_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [← Category.assoc, h i, zero_comp]

/-- **A transducer of tensor powers**: the factor `V` is resolved into pieces; a carried object
absorbs a piece and emits one factor of `O` by an arrow with a left inverse. -/
structure PowerTransducer (V O : C) where
  /-- The labels of the pieces of `V`. -/
  ι : Type
  [fintype : Fintype ι]
  /-- The pieces of `V`. -/
  piece : ι → C
  /-- The projections onto the pieces. -/
  proj : ∀ i, V ⟶ piece i
  /-- The inclusions of the pieces. -/
  incl : ∀ i, piece i ⟶ V
  total : ∑ i, proj i ≫ incl i = 𝟙 V
  /-- The states. -/
  σ : Type
  /-- The carried object of a state. -/
  carry : σ → C
  start : σ
  init : 𝟙_ C ⟶ carry start
  init_split : SplitArrow init
  next : σ → ι → σ
  step : ∀ s i, carry s ⊗ piece i ⟶ O ⊗ carry (next s i)
  step_split : ∀ s i, SplitArrow (step s i)

attribute [instance] PowerTransducer.fintype

namespace PowerTransducer

variable {V O : C} (A : PowerTransducer V O)

/-- The transducer read with a tail: a nonzero arrow into `V ^ n ⊗ T` gives a nonzero arrow into
`(O ^ m ⊗ carry) ⊗ T`. -/
theorem exists_ne_zero_tail : ∀ (n : ℕ) {Y T : C} (f : Y ⟶ SymPlGH.tensorPow C V n ⊗ T), f ≠ 0 →
    ∃ (m : ℕ) (s : A.σ) (g : Y ⟶ (SymPlGH.tensorPow C O m ⊗ A.carry s) ⊗ T), g ≠ 0
  | 0, _, T, f, hf =>
    ⟨0, A.start, f ≫ ((A.init ≫ (λ_ (A.carry A.start)).inv) ▷ T),
      SplitArrow.comp_ne_zero hf ((A.init_split.comp (SplitArrow.ofIsoInv (λ_ _))).whiskerRight T)⟩
  | n + 1, _, T, f, hf => by
    have hf' : f ≫ (α_ (SymPlGH.tensorPow C V n) V T).hom ≠ 0 :=
      SplitArrow.comp_ne_zero hf (SplitArrow.ofIso (α_ _ _ _))
    obtain ⟨m, s, g, hg⟩ := exists_ne_zero_tail n _ hf'
    have total : ∑ i, ((SymPlGH.tensorPow C O m ⊗ A.carry s) ◁ (A.proj i ▷ T)) ≫
        ((SymPlGH.tensorPow C O m ⊗ A.carry s) ◁ (A.incl i ▷ T)) = 𝟙 _ := by
      simp only [← MonoidalCategory.whiskerLeft_comp, ← comp_whiskerRight]
      rw [← whiskerLeft_sum, ← sum_whiskerRight, A.total,
        id_whiskerRight, MonoidalCategory.whiskerLeft_id]
    obtain ⟨i, hi⟩ := exists_comp_ne_zero_of_sum _ _ total hg
    let u : (SymPlGH.tensorPow C O m ⊗ A.carry s) ⊗ (A.piece i ⊗ T) ⟶
        (SymPlGH.tensorPow C O (m + 1) ⊗ A.carry (A.next s i)) ⊗ T :=
      (α_ (SymPlGH.tensorPow C O m ⊗ A.carry s) (A.piece i) T).inv ≫
        ((α_ (SymPlGH.tensorPow C O m) (A.carry s) (A.piece i)).hom ▷ T) ≫
        ((SymPlGH.tensorPow C O m ◁ A.step s i) ▷ T) ≫
        ((α_ (SymPlGH.tensorPow C O m) O (A.carry (A.next s i))).inv ▷ T)
    have hu : SplitArrow u :=
      (SplitArrow.ofIsoInv (α_ _ _ _)).comp (((SplitArrow.ofIso (α_ _ _ _)).whiskerRight T).comp
        ((((A.step_split s i).whiskerLeft _).whiskerRight T).comp
          ((SplitArrow.ofIsoInv (α_ _ _ _)).whiskerRight T)))
    exact ⟨m + 1, A.next s i, _, SplitArrow.comp_ne_zero hi hu⟩

/-- **The transducer keeps a nonzero arrow nonzero**: a nonzero arrow into `V ^ n` gives a
nonzero arrow into `O ^ m ⊗ carry s` for some `m` and some state `s`. -/
theorem exists_ne_zero (n : ℕ) {Y : C} (f : Y ⟶ SymPlGH.tensorPow C V n) (hf : f ≠ 0) :
    ∃ (m : ℕ) (s : A.σ) (g : Y ⟶ SymPlGH.tensorPow C O m ⊗ A.carry s), g ≠ 0 := by
  obtain ⟨m, s, g, hg⟩ := A.exists_ne_zero_tail n (f ≫ (ρ_ _).inv)
    (SplitArrow.comp_ne_zero hf (SplitArrow.ofIsoInv (ρ_ _)))
  exact ⟨m, s, g ≫ (ρ_ _).hom, SplitArrow.comp_ne_zero hg (SplitArrow.ofIso (ρ_ _))⟩

end PowerTransducer

end SymPlGH.Tensor.Symmetry
