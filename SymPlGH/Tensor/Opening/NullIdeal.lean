module

public import SymPlGH.Tensor.Opening.UnitCharacters
public import SymPlGH.Literature.CompactOpeningOrbitIdeal
public import SymPlGH.Literature.CompactOpeningInvertibleUnitAction

/-!
# The null tensor ideal of a set of unit characters

Section 13, the null test, stated for an arbitrary monoidal
dagger category with square bounds and an arbitrary set `Ω` of characters of
the unit algebra that are real on the dagger and nonnegative on adjoint
squares.

An arrow `u : X ⟶ Y` is *null* if for every two-sided context `g : 𝟙 ⟶ Z₁ ⊗ (X ⊗ Z₂)` every `χ ∈ Ω`
vanishes on `g ≫ (Z₁ ◁ ((u ≫ u†) ▷ Z₂)) ≫ g†`. This is the context ideal of Section 13: `u` is killed
exactly if `χ(g^* U^* U g) = 0` for `U = 1_A ⊗ u ⊗ 1_C`, `g : 1 → A X C`, `χ ∈ Ω`, in every such
context; no generating family is needed for the ideal laws.

* `nullSubmodule`: null arrows form a linear subspace (`null_add`, `null_smul`);
* `null_precomp`, `null_postcomp` (with square bounds), `null_adjoint`
  (Cauchy–Schwarz), `null_whiskerLeft`, `null_whiskerRight`: a dagger tensor
  ideal;
* `null_of_null_square`: `u ≫ u†` null forces `u` null (the quotient dagger is
  nondegenerate);
* `null_unit_iff`: at the unit, null scalars are exactly the scalars on which
  `Ω` vanishes, provided scalars in that ideal pass every context
  (`ScalarsPass`); `scalarsPass_of_resolutions` derives that from finite
  resolutions through labels that move the ideal from right to left, as the
  invertible labels of Section 13 do when `Ω` is an orbit.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Tensor.Opening

open CategoryTheory MonoidalCategory SymPlGH.ComplexDagger SymPlGH.CompactOpening
open scoped ComplexOrder

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

local notation "U" => 𝟙_ C

variable (D : MonoidalDagger C)

/-- A character of the scalar algebra, real on the dagger and nonnegative on
adjoint squares (the characters of Lemma 13.33). -/
structure UnitCharacter where
  /-- The value at a scalar. -/
  toFun : ((U) ⟶ (U)) → ℂ
  map_add : ∀ a b, toFun (a + b) = toFun a + toFun b
  map_smul : ∀ (c : ℂ) a, toFun (c • a) = c * toFun a
  map_comp : ∀ a b, toFun (a ≫ b) = toFun a * toFun b
  map_id : toFun (𝟙 (U)) = 1
  map_adjoint : ∀ a, toFun (D.adjoint a) = star (toFun a)
  nonneg : ∀ a ∈ D.toComplexDagger.squares (U), 0 ≤ toFun a

namespace UnitCharacter

variable {D}

instance : CoeFun (UnitCharacter D) (fun _ => ((U) ⟶ (U)) → ℂ) := ⟨UnitCharacter.toFun⟩

variable (χ : UnitCharacter D)

/-- A unit character sends the zero scalar to zero. -/
theorem map_zero : χ 0 = 0 := by
  simpa using χ.map_smul 0 0

/-- A unit character commutes with negation of scalars. -/
theorem map_neg (a : (U) ⟶ (U)) : χ (-a) = -χ a := by
  simpa using χ.map_smul (-1) a

/-- A unit character commutes with subtraction of scalars. -/
theorem map_sub (a b : (U) ⟶ (U)) : χ (a - b) = χ a - χ b := by
  rw [sub_eq_add_neg, χ.map_add, χ.map_neg, sub_eq_add_neg]

/-- A unit character commutes with finite sums of scalars. -/
theorem map_sum {ι : Type*} (s : Finset ι) (f : ι → ((U) ⟶ (U))) :
    χ (∑ i ∈ s, f i) = ∑ i ∈ s, χ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using χ.map_zero
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, χ.map_add, ih]

/-- Cauchy–Schwarz in the degenerate case: if `χ (b ≫ b†) = 0` then
`χ (a ≫ b†) = 0` for every state `a` of the same object. -/
theorem cross_eq_zero {V : C} (a b : (U) ⟶ V) (hb : χ (b ≫ D.adjoint b) = 0) :
    χ (a ≫ D.adjoint b) = 0 := by
  set w := χ (a ≫ D.adjoint b)
  have hba : χ (b ≫ D.adjoint a) = star w := by
    rw [← χ.map_adjoint, D.adjoint_comp, D.adjoint_adjoint]
  by_contra hw
  have hpos : 0 < Complex.normSq w := Complex.normSq_pos.2 hw
  set A := (χ (a ≫ D.adjoint a)).re
  have hA : 0 ≤ A := (Complex.nonneg_iff.1 (χ.nonneg _ (D.toComplexDagger.square_mem a))).1
  set r : ℝ := (A + 1) / Complex.normSq w
  set t : ℂ := -(r : ℂ) * w
  have key := χ.nonneg _ (D.toComplexDagger.square_mem (a + t • b))
  have e1 : (a + t • b) ≫ D.adjoint (a + t • b) = a ≫ D.adjoint a + star t • (a ≫ D.adjoint b) +
      t • (b ≫ D.adjoint a) + (star t * t) • (b ≫ D.adjoint b) := by
    rw [_root_.map_add, map_smulₛₗ, starRingEnd_apply]
    simp only [Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp, Linear.comp_smul,
      smul_add, smul_smul]
    abel
  rw [e1, χ.map_add, χ.map_add, χ.map_add, χ.map_smul, χ.map_smul, χ.map_smul, hb, hba] at key
  have hre := (Complex.nonneg_iff.1 key).1
  have hn : Complex.normSq w = w.re * w.re + w.im * w.im := Complex.normSq_apply w
  simp only [t, Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.mul_im,
    mul_zero, zero_mul, sub_zero, add_zero, neg_zero, star_mul', star_neg,
    Complex.conj_ofReal] at hre
  have : r * Complex.normSq w = A + 1 := by
    simp only [r]; field_simp
  rw [hn] at this hpos
  nlinarith

end UnitCharacter

/-- The two-sided context of an arrow. -/
def ctx (Z₁ Z₂ : C) {X Y : C} (f : X ⟶ Y) : Z₁ ⊗ (X ⊗ Z₂) ⟶ Z₁ ⊗ (Y ⊗ Z₂) :=
  Z₁ ◁ (f ▷ Z₂)

omit [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- The context functor preserves composition. -/
theorem ctx_comp (Z₁ Z₂ : C) {X Y W : C} (f : X ⟶ Y) (g : Y ⟶ W) :
    ctx Z₁ Z₂ (f ≫ g) = ctx Z₁ Z₂ f ≫ ctx Z₁ Z₂ g := by
  simp [ctx]

omit [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- The context functor preserves identities. -/
theorem ctx_id (Z₁ Z₂ X : C) : ctx Z₁ Z₂ (𝟙 X) = 𝟙 _ := by
  simp [ctx]

/-- Contexts are additive. -/
theorem ctx_add (Z₁ Z₂ : C) {X Y : C} (f g : X ⟶ Y) :
    ctx Z₁ Z₂ (f + g) = ctx Z₁ Z₂ f + ctx Z₁ Z₂ g := by
  simp [ctx, MonoidalPreadditive.add_whiskerRight, MonoidalPreadditive.whiskerLeft_add]

/-- Contexts are linear in scalars. -/
theorem ctx_smul (Z₁ Z₂ : C) {X Y : C} (c : ℂ) (f : X ⟶ Y) :
    ctx Z₁ Z₂ (c • f) = c • ctx Z₁ Z₂ f := by
  simp [ctx, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul]

/-- Contexts preserve differences. -/
theorem ctx_sub (Z₁ Z₂ : C) {X Y : C} (f g : X ⟶ Y) :
    ctx Z₁ Z₂ (f - g) = ctx Z₁ Z₂ f - ctx Z₁ Z₂ g := by
  rw [sub_eq_add_neg, ctx_add, ← neg_one_smul ℂ g, ctx_smul, neg_one_smul, ← sub_eq_add_neg]

/-- The context functor commutes with the adjoint. -/
theorem ctx_adjoint (Z₁ Z₂ : C) {X Y : C} (f : X ⟶ Y) :
    D.adjoint (ctx Z₁ Z₂ f) = ctx Z₁ Z₂ (D.adjoint f) := by
  simp [ctx, D.adjoint_whiskerLeft, D.adjoint_whiskerRight]

/-- The scalar read of an endomorphism in a context. -/
def sand {X : C} (Z₁ Z₂ : C) (g : (U) ⟶ Z₁ ⊗ (X ⊗ Z₂)) (a : X ⟶ X) : (U) ⟶ (U) :=
  g ≫ ctx Z₁ Z₂ a ≫ D.adjoint g

/-- Sandwiching is additive in the middle morphism. -/
theorem sand_add {X : C} (Z₁ Z₂ : C) (g : (U) ⟶ Z₁ ⊗ (X ⊗ Z₂)) (a b : X ⟶ X) :
    sand D Z₁ Z₂ g (a + b) = sand D Z₁ Z₂ g a + sand D Z₁ Z₂ g b := by
  simp [sand, ctx_add]

/-- Sandwiching is linear in scalars. -/
theorem sand_smul {X : C} (Z₁ Z₂ : C) (g : (U) ⟶ Z₁ ⊗ (X ⊗ Z₂)) (c : ℂ) (a : X ⟶ X) :
    sand D Z₁ Z₂ g (c • a) = c • sand D Z₁ Z₂ g a := by
  simp [sand, ctx_smul]

/-- Sandwiches preserve differences. -/
theorem sand_sub {X : C} (Z₁ Z₂ : C) (g : (U) ⟶ Z₁ ⊗ (X ⊗ Z₂)) (a b : X ⟶ X) :
    sand D Z₁ Z₂ g (a - b) = sand D Z₁ Z₂ g a - sand D Z₁ Z₂ g b := by
  simp [sand, ctx_sub]

/-- Moving an arrow from the read into the context. -/
theorem sand_conj {V X : C} (Z₁ Z₂ : C) (g : (U) ⟶ Z₁ ⊗ (V ⊗ Z₂)) (t : V ⟶ X) (a : X ⟶ X) :
    sand D Z₁ Z₂ g (t ≫ a ≫ D.adjoint t) = sand D Z₁ Z₂ (g ≫ ctx Z₁ Z₂ t) a := by
  simp only [sand, ctx_comp, D.adjoint_comp, ctx_adjoint, Category.assoc]

/-- Sandwiches send squares to squares. -/
theorem sand_mem_squares {X : C} (Z₁ Z₂ : C) (g : (U) ⟶ Z₁ ⊗ (X ⊗ Z₂)) {a : X ⟶ X}
    (ha : a ∈ D.toComplexDagger.squares X) :
    sand D Z₁ Z₂ g a ∈ D.toComplexDagger.squares (U) := by
  induction ha using AddSubmonoid.closure_induction with
  | mem a ha =>
    obtain ⟨⟨Y, w⟩, rfl⟩ := ha
    have h := D.toComplexDagger.square_mem (g ≫ ctx Z₁ Z₂ w)
    simpa only [sand, ctx_comp, D.adjoint_comp, ctx_adjoint, Category.assoc] using h
  | zero => simp [sand, ctx]
  | add a b _ _ ha hb =>
    rw [sand_add]
    exact (D.toComplexDagger.squares (U)).add_mem ha hb

variable {D}

/-- Null arrows for a set of unit characters (Section 13). -/
def IsNull (Ω : Set (UnitCharacter D)) {X Y : C} (u : X ⟶ Y) : Prop :=
  ∀ (Z₁ Z₂ : C) (g : (U) ⟶ Z₁ ⊗ (X ⊗ Z₂)), ∀ χ ∈ Ω,
    χ (sand D Z₁ Z₂ g (u ≫ D.adjoint u)) = 0

variable (Ω : Set (UnitCharacter D))

/-- A unit character is nonnegative on the sandwich of a square. -/
theorem UnitCharacter.sand_nonneg (χ : UnitCharacter D) {X : C} (Z₁ Z₂ : C)
    (g : (U) ⟶ Z₁ ⊗ (X ⊗ Z₂)) {a : X ⟶ X} (ha : a ∈ D.toComplexDagger.squares X) :
    0 ≤ χ (sand D Z₁ Z₂ g a) :=
  χ.nonneg _ (sand_mem_squares D Z₁ Z₂ g ha)

/-- Domination: if `a - b` and `b` are adjoint-square sums and `a` reads zero,
so does `b`. -/
theorem UnitCharacter.sand_eq_zero_of_le (χ : UnitCharacter D) {X : C} (Z₁ Z₂ : C)
    (g : (U) ⟶ Z₁ ⊗ (X ⊗ Z₂)) {a b : X ⟶ X}
    (hab : a - b ∈ D.toComplexDagger.squares X) (hb : b ∈ D.toComplexDagger.squares X)
    (ha : χ (sand D Z₁ Z₂ g a) = 0) : χ (sand D Z₁ Z₂ g b) = 0 := by
  have h1 := χ.sand_nonneg Z₁ Z₂ g hab
  have h2 := χ.sand_nonneg Z₁ Z₂ g hb
  rw [sand_sub, χ.map_sub, ha, zero_sub] at h1
  exact le_antisymm (neg_nonneg.1 h1) h2

/-- The zero morphism is null. -/
theorem null_zero {X Y : C} : IsNull Ω (0 : X ⟶ Y) := by
  intro Z₁ Z₂ g χ _
  simp [sand, ctx, UnitCharacter.map_zero]

/-- Scalar multiples of null morphisms are null. -/
theorem null_smul {X Y : C} (c : ℂ) {u : X ⟶ Y} (hu : IsNull Ω u) : IsNull Ω (c • u) := by
  intro Z₁ Z₂ g χ hχ
  have : (c • u) ≫ D.adjoint (c • u) = (c * star c) • (u ≫ D.adjoint u) := by
    rw [map_smulₛₗ, starRingEnd_apply, Linear.smul_comp, Linear.comp_smul, smul_smul]
  rw [this, sand_smul, χ.map_smul, hu Z₁ Z₂ g χ hχ, mul_zero]

/-- Sums of null morphisms are null. -/
theorem null_add {X Y : C} {u v : X ⟶ Y} (hu : IsNull Ω u) (hv : IsNull Ω v) :
    IsNull Ω (u + v) := by
  intro Z₁ Z₂ g χ hχ
  have hsum : χ (sand D Z₁ Z₂ g ((2 : ℂ) • (u ≫ D.adjoint u + v ≫ D.adjoint v))) = 0 := by
    rw [sand_smul, χ.map_smul, sand_add, χ.map_add, hu Z₁ Z₂ g χ hχ, hv Z₁ Z₂ g χ hχ]
    simp
  refine χ.sand_eq_zero_of_le Z₁ Z₂ g ?_ (D.toComplexDagger.square_mem _) hsum
  have : (2 : ℂ) • (u ≫ D.adjoint u + v ≫ D.adjoint v) - (u + v) ≫ D.adjoint (u + v) =
      (u - v) ≫ D.adjoint (u - v) := by
    simp only [map_add, map_sub, Preadditive.add_comp, Preadditive.comp_add,
      Preadditive.sub_comp, Preadditive.comp_sub, two_smul]
    abel
  rw [this]
  exact D.toComplexDagger.square_mem _

/-- The null arrows as a subspace. -/
def nullSubmodule (X Y : C) : Submodule ℂ (X ⟶ Y) where
  carrier := {u | IsNull Ω u}
  zero_mem' := null_zero Ω
  add_mem' hu hv := null_add Ω hu hv
  smul_mem' c _ hu := null_smul Ω c hu

/-- Precomposing a null morphism gives a null morphism. -/
theorem null_precomp {V X Y : C} (t : V ⟶ X) {u : X ⟶ Y} (hu : IsNull Ω u) :
    IsNull Ω (t ≫ u) := by
  intro Z₁ Z₂ g χ hχ
  have : (t ≫ u) ≫ D.adjoint (t ≫ u) = t ≫ (u ≫ D.adjoint u) ≫ D.adjoint t := by
    simp [D.adjoint_comp]
  rw [this, sand_conj]
  exact hu Z₁ Z₂ _ χ hχ

/-- Left composition preserves null arrows, by the square bound of the
composed arrow. -/
theorem null_postcomp (bounds : ∀ {X Y : C} (f : X ⟶ Y), ∃ r : ℝ, D.toComplexDagger.SquareBound f r)
    {X Y W : C} {u : X ⟶ Y} (hu : IsNull Ω u) (v : Y ⟶ W) : IsNull Ω (u ≫ v) := by
  intro Z₁ Z₂ g χ hχ
  obtain ⟨r, -, hr⟩ := bounds v
  have hle := D.toComplexDagger.comp_adjoint_mem_squares u hr
  have e : u ≫ ((r : ℂ) • 𝟙 Y - v ≫ D.adjoint v) ≫ D.adjoint u =
      (r : ℂ) • (u ≫ D.adjoint u) - (u ≫ v) ≫ D.adjoint (u ≫ v) := by
    rw [Preadditive.sub_comp, Preadditive.comp_sub, Linear.smul_comp, Category.id_comp,
      Linear.comp_smul, D.adjoint_comp, Category.assoc]
    simp only [Category.assoc]
  rw [e] at hle
  refine χ.sand_eq_zero_of_le Z₁ Z₂ g hle (D.toComplexDagger.square_mem _) ?_
  rw [sand_smul, χ.map_smul, hu Z₁ Z₂ g χ hχ, mul_zero]

/-- If `u ≫ u†` is null then `u` is null. -/
theorem null_of_null_square {X Y : C} {u : X ⟶ Y} (hu : IsNull Ω (u ≫ D.adjoint u)) :
    IsNull Ω u := by
  intro Z₁ Z₂ g χ hχ
  set k := ctx Z₁ Z₂ (u ≫ D.adjoint u)
  have hk : D.adjoint k = k := by
    simp only [k, ctx_adjoint, D.adjoint_comp, D.adjoint_adjoint]
  have hb : χ ((g ≫ k) ≫ D.adjoint (g ≫ k)) = 0 := by
    have := hu Z₁ Z₂ g χ hχ
    simpa only [sand, k, D.adjoint_comp, D.adjoint_adjoint, ctx_comp, ctx_adjoint,
      Category.assoc] using this
  have := χ.cross_eq_zero g (g ≫ k) hb
  simpa only [sand, D.adjoint_comp, hk] using this

/-- Null arrows are stable under the adjoint (Cauchy–Schwarz). -/
theorem null_adjoint {X Y : C} {u : X ⟶ Y} (hu : IsNull Ω u) : IsNull Ω (D.adjoint u) := by
  intro Z₁ Z₂ g χ hχ
  set k := ctx Z₁ Z₂ (D.adjoint u ≫ u)
  have hk : D.adjoint k = k := by
    simp only [k, ctx_adjoint, D.adjoint_comp, D.adjoint_adjoint]
  have hb : χ ((g ≫ k) ≫ D.adjoint (g ≫ k)) = 0 := by
    have := hu Z₁ Z₂ (g ≫ ctx Z₁ Z₂ (D.adjoint u)) χ hχ
    simpa only [sand, k, D.adjoint_comp, D.adjoint_adjoint, ctx_comp, ctx_adjoint,
      Category.assoc] using this
  have := χ.cross_eq_zero g (g ≫ k) hb
  simpa only [sand, D.adjoint_comp, hk, D.adjoint_adjoint] using this

/-- Whiskering a null morphism on the right gives a null morphism. -/
theorem null_whiskerRight {X Y : C} {u : X ⟶ Y} (hu : IsNull Ω u) (W : C) :
    IsNull Ω (u ▷ W) := by
  intro Z₁ Z₂ g χ hχ
  have := hu Z₁ (W ⊗ Z₂) (g ≫ Z₁ ◁ (α_ X W Z₂).hom) χ hχ
  convert this using 2
  simp only [sand, ctx, D.adjoint_comp, D.adjoint_whiskerLeft, D.adjoint_associator,
    D.adjoint_whiskerRight, Category.assoc, ← comp_whiskerRight, ← whiskerLeft_comp_assoc]
  congr 1
  simp only [Category.assoc, comp_whiskerRight]
  simp

/-- Whiskering a null morphism on the left gives a null morphism. -/
theorem null_whiskerLeft (W : C) {X Y : C} {u : X ⟶ Y} (hu : IsNull Ω u) :
    IsNull Ω (W ◁ u) := by
  intro Z₁ Z₂ g χ hχ
  have hai : ∀ P Q R : C, D.adjoint (α_ P Q R).inv = (α_ P Q R).hom := fun P Q R => by
    rw [← D.adjoint_associator, D.adjoint_adjoint]
  have := hu (Z₁ ⊗ W) Z₂ (g ≫ Z₁ ◁ (α_ W X Z₂).hom ≫ (α_ Z₁ W (X ⊗ Z₂)).inv) χ hχ
  convert this using 2
  simp only [sand, ctx, D.adjoint_comp, D.adjoint_whiskerLeft, D.adjoint_associator,
    Category.assoc]
  congr 1
  simp [hai]

/-- Scalars on which `Ω` vanishes read zero in every context. In Section 13 this holds because `Ω`
is an orbit (`scalarsPass_of_resolutions`). -/
def ScalarsPass : Prop :=
  ∀ a : (U) ⟶ (U), (∀ χ ∈ Ω, χ a = 0) →
    ∀ (Z₁ Z₂ : C) (g : (U) ⟶ Z₁ ⊗ ((U) ⊗ Z₂)), ∀ χ ∈ Ω, χ (sand D Z₁ Z₂ g a) = 0

private theorem unit_sand_read (a : (U) ⟶ (U)) :
    ((λ_ (U)).inv ≫ (U) ◁ (λ_ (U)).inv) ≫ ctx (U) (U) a ≫
      D.adjoint ((λ_ (U)).inv ≫ (U) ◁ (λ_ (U)).inv) = a := by
  have hl : ∀ X : C, D.adjoint (λ_ X).inv = (λ_ X).hom := fun X => by
    rw [← D.adjoint_leftUnitor, D.adjoint_adjoint]
  have h1 : (λ_ (U)).inv ≫ a ▷ (U) ≫ (λ_ (U)).hom = a := by
    rw [unitors_inv_equal, unitors_equal, rightUnitor_naturality, Iso.inv_hom_id_assoc]
  have h2 : (λ_ (U)).inv ≫ (U) ◁ a ≫ (λ_ (U)).hom = a := by
    rw [leftUnitor_naturality, Iso.inv_hom_id_assoc]
  have h3 : (U) ◁ (λ_ (U)).inv ≫ (U) ◁ (a ▷ (U)) ≫ (U) ◁ (λ_ (U)).hom = (U) ◁ a := by
    rw [← whiskerLeft_comp, ← whiskerLeft_comp, h1]
  simp only [ctx, D.adjoint_comp, D.adjoint_whiskerLeft, hl, Category.assoc]
  rw [reassoc_of% h3, h2]

/-- At the unit, null scalars are those on which `Ω` vanishes. -/
theorem null_unit_iff (pass : ScalarsPass Ω) (u : (U) ⟶ (U)) :
    IsNull Ω u ↔ ∀ χ ∈ Ω, χ u = 0 := by
  constructor
  · intro hu χ hχ
    have := hu (U) (U) ((λ_ (U)).inv ≫ (U) ◁ (λ_ (U)).inv) χ hχ
    rw [sand, unit_sand_read, χ.map_comp, χ.map_adjoint] at this
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · exact star_eq_zero.1 h
  · intro hu Z₁ Z₂ g χ hχ
    refine pass _ (fun ψ hψ => ?_) Z₁ Z₂ g χ hχ
    rw [ψ.map_comp, hu ψ hψ, zero_mul]

/-- For an endomorphism `b` of the unit and a morphism `g` out of the unit, `g ≫ leftUnitEnd V b =
    b ≫ g`. -/
theorem scalar_sand_slide (b : (U) ⟶ (U)) {V : C} (g : (U) ⟶ V) :
    g ≫ leftUnitEnd V b = b ≫ g := by
  rw [scalar_comp_slide b g, leftUnitEnd]

end SymPlGH.Tensor.Opening
