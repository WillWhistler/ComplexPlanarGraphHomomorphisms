module

public import SymPlGH.Decision.Loops.Cut.Rows
public import SymPlGH.Decision.Spaces.Pair.Compress

/-!
# Ranges of commuting unit actions

Section 44: the objects of the natural category include the orthogonal ranges of
projections, and the endomorphisms of the unit `K` act on every object from the left and from the right. For an
object `X` and a self-adjoint idempotent `p` of `X`, `rng X p` is its range among the self-adjoint ranges. A
map `g` with `p g = g q` restricts to the ranges (`ofUnder`), isometrically when `g` is an isometry
(`ofUnder_iso`); the range of `p` includes isometrically in the range of `q ≥ p` (`inclLe`). The actions of a
self-adjoint idempotent `o` of the unit on a range are the identity when the projection of the range absorbs
`o` (`lact_unitK_eq_id`, `ract_unitK_eq_id`), and a product of a range absorbing `o` on the right with a range
absorbing `o'` on the left is a zero object when `o o' = 0` (`tensor_id_zero`); a zero object embeds
isometrically everywhere (`isIso_of_id_zero`). Inserting the range of `o` at a join absorbing `o` is an
isometry (`joinIso`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Loops.Cut

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.IdempotentCompletion
open SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words SymPlGH.Tensor.Symmetry

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-! ### Unit actions in the base -/

/-- The zero unit endomorphism acts as zero. -/
theorem lact_zero' (X : C) : lact (0 : 𝟙_ C ⟶ 𝟙_ C) X = 0 := by simp [lact]

/-- The zero unit endomorphism acts as zero on the right. -/
theorem ract_zero' (X : C) : ract (0 : 𝟙_ C ⟶ 𝟙_ C) X = 0 := by simp [ract]

/-- The identity of the unit acts as the identity. -/
theorem lact_id' (X : C) : lact (𝟙 (𝟙_ C)) X = 𝟙 X := by simp [lact]

/-- The identity of the unit acts as the identity on the right. -/
theorem ract_id' (X : C) : ract (𝟙 (𝟙_ C)) X = 𝟙 X := by simp [ract]

/-- The left action of a finite sum is the sum of the left actions. -/
theorem lact_finsum {n : ℕ} (a : Fin n → (𝟙_ C ⟶ 𝟙_ C)) (X : C) :
    lact (∑ i, a i) X = ∑ i, lact (a i) X := by
  simp only [lact, CategoryTheory.sum_whiskerRight, Preadditive.sum_comp, Preadditive.comp_sum]

/-- The right action of a finite sum is the sum of the right actions. -/
theorem ract_finsum {n : ℕ} (a : Fin n → (𝟙_ C ⟶ 𝟙_ C)) (X : C) :
    ract (∑ i, a i) X = ∑ i, ract (a i) X := by
  simp only [ract, CategoryTheory.whiskerLeft_sum, Preadditive.sum_comp, Preadditive.comp_sum]

/-- The adjoint of a left action is the left action of the adjoint. -/
theorem adjoint_lact (a : 𝟙_ C ⟶ 𝟙_ C) (X : C) : d.adjoint (lact a X) = lact (d.adjoint a) X := by
  simp only [lact, d.adjoint_comp, d.adjoint_whiskerRight, d.adjoint_leftUnitor,
    MonoidalDagger.adjoint_leftUnitor_inv, Category.assoc]

/-- The adjoint of a right action is the right action of the adjoint. -/
theorem adjoint_ract (a : 𝟙_ C ⟶ 𝟙_ C) (X : C) : d.adjoint (ract a X) = ract (d.adjoint a) X := by
  simp only [ract, d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_rightUnitor,
    MonoidalDagger.adjoint_rightUnitor_inv, Category.assoc]

/-- The cut `a X b` of an object by two self-adjoint idempotents of the unit. -/
def cutP (a b : 𝟙_ C ⟶ 𝟙_ C) (X : C) : X ⟶ X := lact a X ≫ ract b X

/-- The cut projection `cutP a b X` of two unit projections is idempotent. -/
theorem cutP_idem {a b : 𝟙_ C ⟶ 𝟙_ C} (ha : UnitProj d a) (hb : UnitProj d b) (X : C) :
    cutP a b X ≫ cutP a b X = cutP a b X := by
  unfold cutP
  rw [Category.assoc, ← Category.assoc (ract b X), ← lact_natural, Category.assoc, ← Category.assoc,
    lact_comp, ract_comp, ha.idem, hb.idem]

/-- The cut projection of two unit projections is self-adjoint. -/
theorem cutP_sa {a b : 𝟙_ C ⟶ 𝟙_ C} (ha : UnitProj d a) (hb : UnitProj d b) (X : C) :
    d.adjoint (cutP a b X) = cutP a b X := by
  unfold cutP
  rw [d.adjoint_comp, adjoint_lact, adjoint_ract, ha.sa, hb.sa, lact_natural]

/-- The cut projection is fixed by the left action of `a`. -/
theorem lact_cutP {a b : 𝟙_ C ⟶ 𝟙_ C} (ha : UnitProj d a) (X : C) :
    cutP a b X ≫ lact a X = cutP a b X := by
  unfold cutP
  rw [Category.assoc, ← lact_natural, ← Category.assoc, lact_comp, ha.idem]

/-- The cut projection is fixed by the right action of `b`. -/
theorem ract_cutP {a b : 𝟙_ C ⟶ 𝟙_ C} (hb : UnitProj d b) (X : C) :
    cutP a b X ≫ ract b X = cutP a b X := by
  unfold cutP
  rw [Category.assoc, ract_comp, hb.idem]

/-- The left action of a unit projection is idempotent. -/
theorem lact_idem {a : 𝟙_ C ⟶ 𝟙_ C} (ha : UnitProj d a) (X : C) : lact a X ≫ lact a X = lact a X := by
  rw [lact_comp, ha.idem]

/-- The right action of a unit projection is idempotent. -/
theorem ract_idem {a : 𝟙_ C ⟶ 𝟙_ C} (ha : UnitProj d a) (X : C) : ract a X ≫ ract a X = ract a X := by
  rw [ract_comp, ha.idem]

/-- The left action of a unit projection is self-adjoint. -/
theorem lact_sa {a : 𝟙_ C ⟶ 𝟙_ C} (ha : UnitProj d a) (X : C) : d.adjoint (lact a X) = lact a X := by
  rw [adjoint_lact, ha.sa]

/-- The right action of a unit projection is self-adjoint. -/
theorem ract_sa {a : 𝟙_ C ⟶ 𝟙_ C} (ha : UnitProj d a) (X : C) : d.adjoint (ract a X) = ract a X := by
  rw [adjoint_ract, ha.sa]

/-! ### Ranges -/

variable (d) in
/-- The range of a self-adjoint idempotent `p` of `X`. -/
abbrev rng (X : C) (p : X ⟶ X) (hi : p ≫ p = p) (hs : d.adjoint p = p) : TargetRanges d :=
  ⟨⟨X, p, hi⟩, hs⟩

/-- The underlying map of a map of ranges. -/
abbrev und {A B : TargetRanges d} (f : A ⟶ B) : A.obj.X ⟶ B.obj.X := f.hom.f

/-- Taking the underlying map of maps between target ranges is injective. -/
theorem und_injective {A B : TargetRanges d} : Function.Injective (und (A := A) (B := B)) :=
  DaggerKaroubi.underlying_injective d.toComplexDagger

/-- The underlying map of a composite is the composite of the underlying maps. -/
theorem und_comp {A B E : TargetRanges d} (f : A ⟶ B) (g : B ⟶ E) : und (f ≫ g) = und f ≫ und g := rfl

/-- The underlying map of an identity is the projection of the range. -/
theorem und_id (A : TargetRanges d) : und (𝟙 A) = A.obj.p := rfl

/-- The underlying map of an adjoint is the adjoint of the underlying map. -/
theorem und_adjoint {A B : TargetRanges d} (f : A ⟶ B) :
    und ((DaggerKaroubi.monoidalDagger d).adjoint f) = d.adjoint (und f) := rfl

/-- The underlying map of a sum is the sum of the underlying maps. -/
theorem und_add {A B : TargetRanges d} (f g : A ⟶ B) : und (f + g) = und f + und g := rfl

/-- The underlying map of zero is zero. -/
theorem und_zero {A B : TargetRanges d} : und (0 : A ⟶ B) = 0 := rfl

/-- The underlying map of a list sum of maps of ranges is the sum of the underlying maps. -/
theorem und_listSum {A B : TargetRanges d} (l : List (A ⟶ B)) : und l.sum = (l.map und).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.sum_cons, List.map_cons, und_add, ih]

/-- The underlying map of a list sum is the list sum of the underlying maps. -/
theorem und_listSum_map {α : Type*} {A B : TargetRanges d} (l : List α) (F : α → (A ⟶ B)) :
    und (l.map F).sum = (l.map fun a => und (F a)).sum := by
  rw [und_listSum, List.map_map]; rfl

/-- A map intertwining the projections, restricted to the ranges. -/
def ofUnder (A B : TargetRanges d) (f : A.obj.X ⟶ B.obj.X) (h : A.obj.p ≫ f = f ≫ B.obj.p) : A ⟶ B :=
  ObjectProperty.homMk (cornerHom f h)

/-- The underlying map of the range map built from `f` is `p ≫ f`. -/
theorem und_ofUnder (A B : TargetRanges d) (f : A.obj.X ⟶ B.obj.X) (h : A.obj.p ≫ f = f ≫ B.obj.p) :
    und (ofUnder A B f h) = A.obj.p ≫ f := rfl

/-- **An isometry intertwining the projections restricts to an isometry of the ranges.** -/
theorem ofUnder_iso (A B : TargetRanges d) (f : A.obj.X ⟶ B.obj.X) (h : A.obj.p ≫ f = f ≫ B.obj.p)
    (hf : IsIsometry d f) : IsIsometry (DaggerKaroubi.monoidalDagger d) (ofUnder A B f h) := by
  unfold IsIsometry at hf
  apply und_injective
  rw [und_comp, und_adjoint, und_ofUnder, und_id, d.adjoint_comp, Category.assoc,
    ← Category.assoc f, hf, Category.id_comp]
  have hp : d.adjoint A.obj.p = A.obj.p := A.property
  rw [hp, A.obj.idem]

/-- The inclusion of the range of `p` into the range of `q` when `p q = p`. -/
def inclLe {X : C} {p q : X ⟶ X} (hpi : p ≫ p = p) (hps : d.adjoint p = p) (hqi : q ≫ q = q)
    (hqs : d.adjoint q = q) (hpq : p ≫ q = p) : rng d X p hpi hps ⟶ rng d X q hqi hqs :=
  ObjectProperty.homMk (⟨p, by
    change p ≫ p ≫ q = p
    rw [hpq, hpi]⟩ : (rng d X p hpi hps).obj ⟶ (rng d X q hqi hqs).obj)

/-- The inclusion of the range of `p` into the range of `q`, for projections with `p q = p`, is an
    isometry. -/
theorem inclLe_iso {X : C} {p q : X ⟶ X} (hpi : p ≫ p = p) (hps : d.adjoint p = p) (hqi : q ≫ q = q)
    (hqs : d.adjoint q = q) (hpq : p ≫ q = p) :
    IsIsometry (DaggerKaroubi.monoidalDagger d) (inclLe hpi hps hqi hqs hpq) := by
  apply und_injective
  change p ≫ d.adjoint p = p
  rw [hps, hpi]

/-- A range with zero projection is a zero object. -/
theorem rng_id_zero {X : C} {p : X ⟶ X} (hpi : p ≫ p = p) (hps : d.adjoint p = p) (h0 : p = 0) :
    𝟙 (rng d X p hpi hps) = 0 :=
  und_injective h0

/-- **A zero object embeds isometrically in every object.** -/
theorem isIso_of_id_zero {A B : TargetRanges d} (h : 𝟙 A = 0) (f : A ⟶ B) :
    IsIsometry (DaggerKaroubi.monoidalDagger d) f := by
  have hf : f = 0 := by rw [← Category.id_comp f, h, Limits.zero_comp]
  unfold IsIsometry; rw [hf, Limits.zero_comp, h]

/-! ### Unit actions on ranges -/

/-- The underlying map of the left action of `unitK d o` on a range. -/
theorem und_lact_unitK (o : 𝟙_ C ⟶ 𝟙_ C) (Y : TargetRanges d) :
    und (lact (unitK d o) Y) = Y.obj.p ≫ lact o Y.obj.X ≫ Y.obj.p := by
  change (Y.obj.p ≫ (λ_ Y.obj.X).inv) ≫ (o ⊗ₘ Y.obj.p) ≫ ((𝟙 _ ⊗ₘ Y.obj.p) ≫ (λ_ _).hom) = _
  rw [← Category.assoc (o ⊗ₘ Y.obj.p), tensorHom_comp_tensorHom, Category.comp_id, Y.obj.idem,
    tensorHom_def, Category.assoc, Category.assoc, leftUnitor_naturality]
  simp only [lact, Category.assoc]

/-- The underlying map of the right action of `unitK d o` on a range. -/
theorem und_ract_unitK (o : 𝟙_ C ⟶ 𝟙_ C) (Y : TargetRanges d) :
    und (ract (unitK d o) Y) = Y.obj.p ≫ ract o Y.obj.X ≫ Y.obj.p := by
  change (Y.obj.p ≫ (ρ_ Y.obj.X).inv) ≫ (Y.obj.p ⊗ₘ o) ≫ ((Y.obj.p ⊗ₘ 𝟙 _) ≫ (ρ_ _).hom) = _
  rw [← Category.assoc (Y.obj.p ⊗ₘ o), tensorHom_comp_tensorHom, Category.comp_id, Y.obj.idem,
    tensorHom_def', Category.assoc, Category.assoc, rightUnitor_naturality]
  simp only [ract, Category.assoc]

/-- **A range whose projection absorbs `o` on the left is fixed by the left action of `o`.** -/
theorem lact_unitK_eq_id {o : 𝟙_ C ⟶ 𝟙_ C} {Y : TargetRanges d} (h : Y.obj.p ≫ lact o Y.obj.X = Y.obj.p) :
    lact (unitK d o) Y = 𝟙 Y := by
  apply und_injective
  rw [und_lact_unitK, ← Category.assoc, h, Y.obj.idem]; rfl

/-- **A range whose projection absorbs `o` on the right is fixed by the right action of `o`.** -/
theorem ract_unitK_eq_id {o : 𝟙_ C ⟶ 𝟙_ C} {Y : TargetRanges d} (h : Y.obj.p ≫ ract o Y.obj.X = Y.obj.p) :
    ract (unitK d o) Y = 𝟙 Y := by
  apply und_injective
  rw [und_ract_unitK, ← Category.assoc, h, Y.obj.idem]; rfl

/-- The unit projection map preserves composition. -/
theorem unitK_comp (a b : 𝟙_ C ⟶ 𝟙_ C) : unitK d a ≫ unitK d b = unitK d (a ≫ b) :=
  und_injective rfl

/-- The unit projection map sends zero to zero. -/
theorem unitK_zero : unitK d (0 : 𝟙_ C ⟶ 𝟙_ C) = 0 := und_injective rfl

/-- **A range absorbing `a` on the right times a range absorbing `b` on the left is a zero object when
`a b = 0`.** -/
theorem tensor_id_zero {a b : 𝟙_ C ⟶ 𝟙_ C} {A B : TargetRanges d} (hA : ract (unitK d a) A = 𝟙 A)
    (hB : lact (unitK d b) B = 𝟙 B) (hab : a ≫ b = 0) : 𝟙 (A ⊗ B) = 0 := by
  rw [← id_tensorHom_id, ← hA, ← hB, tensorHom_def, ← whiskerLeft_lact, ← whiskerLeft_comp, lact_comp,
    unitK_comp, hab, unitK_zero]
  simp [lact]

/-- A product with a zero object is a zero object. -/
theorem tensor_id_zero_left {A B : TargetRanges d} (h : 𝟙 A = 0) : 𝟙 (A ⊗ B) = 0 := by
  rw [← id_tensorHom_id, h, MonoidalPreadditive.zero_tensor]

/-- If a range has zero identity, so does its tensor with any range. -/
theorem tensor_id_zero_right {A B : TargetRanges d} (h : 𝟙 B = 0) : 𝟙 (A ⊗ B) = 0 := by
  rw [← id_tensorHom_id, h, MonoidalPreadditive.tensor_zero]

/-! ### Inserting a unit range at a join -/

/-- The inclusion of the unit into the range of `o`. -/
def unitIn {o : 𝟙_ C ⟶ 𝟙_ C} (ho : UnitProj d o) : 𝟙_ (TargetRanges d) ⟶ unitObj ho :=
  ObjectProperty.homMk (⟨o, by
    change 𝟙 _ ≫ o ≫ o = o
    rw [Category.id_comp, ho.idem]⟩ : (𝟙_ (TargetRanges d)).obj ⟶ (unitObj ho).obj)

/-- The inclusion of a unit projection followed by its adjoint is the unit range of the projection. -/
theorem unitIn_adj {o : 𝟙_ C ⟶ 𝟙_ C} (ho : UnitProj d o) :
    unitIn ho ≫ (DaggerKaroubi.monoidalDagger d).adjoint (unitIn ho) = unitK d o := by
  apply und_injective
  change o ≫ d.adjoint o = o
  rw [ho.sa, ho.idem]

/-- **Inserting the range of `o` at a join**: `A Q → A (o Q)`, followed by an isometry `o → M`, is an isometry
when `o` acts as the identity at the join. -/
theorem joinIso {o : 𝟙_ C ⟶ 𝟙_ C} (ho : UnitProj d o) {A Q M : TargetRanges d}
    (hj : ract (unitK d o) A = 𝟙 A ∨ lact (unitK d o) Q = 𝟙 Q) {j : unitObj ho ⟶ M}
    (hjm : IsIsometry (DaggerKaroubi.monoidalDagger d) j) :
    IsIsometry (DaggerKaroubi.monoidalDagger d) (A ◁ ((λ_ Q).inv ≫ (unitIn ho ≫ j) ▷ Q)) := by
  let D := DaggerKaroubi.monoidalDagger d
  have key : (unitIn ho ≫ j) ≫ D.adjoint (unitIn ho ≫ j) = unitK d o := by
    rw [D.adjoint_comp, Category.assoc, ← Category.assoc j, hjm, Category.id_comp, unitIn_adj]
  have e : (A ◁ ((λ_ Q).inv ≫ (unitIn ho ≫ j) ▷ Q)) ≫ D.adjoint (A ◁ ((λ_ Q).inv ≫ (unitIn ho ≫ j) ▷ Q)) =
      A ◁ lact (unitK d o) Q := by
    rw [D.adjoint_whiskerLeft, ← MonoidalCategory.whiskerLeft_comp, D.adjoint_comp, D.adjoint_whiskerRight,
      MonoidalDagger.adjoint_leftUnitor_inv, ← key]
    congr 1
    simp only [lact, Category.assoc, ← comp_whiskerRight_assoc]
  unfold IsIsometry
  rw [e]
  rcases hj with h | h
  · rw [whiskerLeft_lact, h, id_whiskerRight]
  · rw [h, MonoidalCategory.whiskerLeft_id]

end SymPlGH.Decision.Loops.Cut
