module

public import SymPlGH.Decision.Loops.Cut.SymMove
public import SymPlGH.Decision.Spaces.Pair.SymRetagAt

/-!
# The parts of the symmetric ranges of a sum of corners (Section 44)

Theorem 44.4 (bounded objects for the string calculation; in the actual corner at `o` the full
target `T = o T_c o` is used) with Section 44 (the graded test over the resulting sum of corners, with one chosen
unit in each component of the target).

For a unit endomorphism `e` of a monoidal dagger category and a family `o` of unit projections whose absorbed ranges
are symmetric ranges of `e`:

* `flatAtM`: the flattening of the arrows of the corner of `o_κ` into the symmetric ranges of `e`, keeping
  compositions, adjoints, sums and tensor products;
* `flatAtUnitι`: the inclusion of the flattened unit of the corner into the unit, an isometry;
* `flatAtPair`: a conjugate pair of the corner of `o_κ`, flattened into the symmetric ranges of `e` through the
  retagged ranges, whose objects are symmetric ranges of `o_κ`, with the Gram of its second cup
  (`flatAtPair_r_gram`);
* `uact`: the action of a unit endomorphism on the symmetric ranges of `e`, natural, additive, multiplicative, the
  identity at the identity (`uact_one`), on a product the product of the actions for an idempotent acting equally
  from both sides on the left factor (`uact_tensor_of_ract`, `uact_tensor`), the identity or zero on a flattened range
  from both sides (`uact_flatAt_eq`, `uact_flatAt_zero`, `uract_flatAt_eq`, `uract_flatAt_zero`);
* `SumParts`: the parts of a symmetric range of the sum of an orthogonal family of corners, on which each unit of the
  family acts equally from both sides (`SumParts.uact_eq_ract`), with the parts of products (`SumParts.tensor`);
* `Pres.pad`, `RowIso.exists_pres_words_pad`: a presentation with at least one summand, a presentation without
  summands presenting a zero object.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Loops.Cut

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.IdempotentCompletion
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Graded SymPlGH.Tensor.Symmetry

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} (e : 𝟙_ C ⟶ 𝟙_ C)

/-! ### The flattening of arrows and of the unit -/

section Flat

variable {ι : Type} {o : ι → (𝟙_ C ⟶ 𝟙_ C)} [∀ κ, Fact (UnitProj d (o κ))]
  (h : ∀ κ (X : TargetRanges d), Absorbs d (o κ) X → SymRange d e X) (κ : ι)

/-- **The flattening of an arrow of ranges of the corner of `o_κ`** into the symmetric ranges of `e`. -/
def flatAtM {Y Y' : TargetRanges (Corner.dagger (d := d) (o := o κ))} (f : Y ⟶ Y') :
    flatSAt e h κ Y ⟶ flatSAt e h κ Y' :=
  ObjectProperty.homMk ⟨ObjectProperty.homMk f.hom.f.hom,
    ObjectProperty.hom_ext _ (congrArg (fun g => g.hom) f.hom.comm)⟩

/-- Flattening at a corner is additive. -/
theorem flatAtM_add {Y Y' : TargetRanges (Corner.dagger (d := d) (o := o κ))} (f g : Y ⟶ Y') :
    flatAtM e h κ (f + g) = flatAtM e h κ f + flatAtM e h κ g := rfl

/-- Flattening at a corner commutes with list sums. -/
theorem flatAtM_listSum {Y Y' : TargetRanges (Corner.dagger (d := d) (o := o κ))} :
    ∀ l : List (Y ⟶ Y'), flatAtM e h κ l.sum = (l.map (flatAtM e h κ)).sum
  | [] => rfl
  | f :: l => by rw [List.sum_cons, flatAtM_add, flatAtM_listSum l, List.map_cons, List.sum_cons]

/-- **The inclusion of the flattened unit of the corner of `o_κ` into the unit.** -/
def flatAtUnitι :
    flatSAt e h κ (𝟙_ (TargetRanges (Corner.dagger (d := d) (o := o κ)))) ⟶ 𝟙_ (TargetRanges (symDagger d e)) :=
  ObjectProperty.homMk ⟨ObjectProperty.homMk (unitι (d := d) (o κ)), ObjectProperty.hom_ext _ (by
    change 𝟙 _ ≫ unitι (d := d) (o κ) ≫ 𝟙 _ = unitι (o κ)
    rw [Category.id_comp, Category.comp_id])⟩

/-- The inclusion `flatAtUnitι` followed by its adjoint is the identity. -/
theorem flatAtUnitι_iso :
    flatAtUnitι e h κ ≫ (DaggerKaroubi.monoidalDagger (symDagger d e)).adjoint (flatAtUnitι e h κ) = 𝟙 _ :=
  symRange_hom_ext (unitι_iso (d := d) (o := o κ))

/-- The projection of the unit onto the flattened unit followed by the inclusion is `o_κ` on the unit. -/
theorem flatAtUnitι_proj :
    ((DaggerKaroubi.monoidalDagger (symDagger d e)).adjoint (flatAtUnitι e h κ) ≫ flatAtUnitι e h κ).hom.f.hom =
      unitK d (o κ) :=
  unitι_proj (d := d) (o := o κ)

end Flat

/-! ### Flattened conjugate pairs -/

section Pairs

variable {ι : Type} {o : ι → (𝟙_ C ⟶ 𝟙_ C)} [∀ κ, Fact (UnitProj d (o κ))]
  (h : ∀ κ (X : TargetRanges d), Absorbs d (o κ) X → SymRange d e X) (κ : ι)

/-- **A conjugate pair of the corner of `o_κ`, flattened into the symmetric ranges of `e`**: the flattened pair
(`flatPair`) through the retagged ranges, whose objects are symmetric ranges of `o_κ`. -/
def flatAtPair {X : TargetRanges (Corner.dagger (d := d) (o := o κ))}
    (P : ConjugatePair (DaggerKaroubi.monoidalDagger (Corner.dagger (d := d) (o := o κ))) X) :
    ConjugatePair (DaggerKaroubi.monoidalDagger (symDagger d e)) (flatSAt e h κ X) where
  dual := flatSAt e h κ P.dual
  s := symUnretagAtM (Y := 𝟙_ _) (Y' := flatSAt e h κ X ⊗ flatSAt e h κ P.dual)
    (hY := (𝟙_ (TargetRanges (symDagger d (o κ)))).obj.X.property)
    (hY' := (flatR (o κ) X ⊗ flatR (o κ) P.dual).obj.X.property) (flatPair (o κ) P).s
  r := symUnretagAtM (Y := 𝟙_ _) (Y' := flatSAt e h κ P.dual ⊗ flatSAt e h κ X)
    (hY := (𝟙_ (TargetRanges (symDagger d (o κ)))).obj.X.property)
    (hY' := (flatR (o κ) P.dual ⊗ flatR (o κ) X).obj.X.property) (flatPair (o κ) P).r
  zig := symRange_hom_ext (congrArg (fun k => k.hom.f.hom) (flatPair (o κ) P).zig)
  zag := symRange_hom_ext (congrArg (fun k => k.hom.f.hom) (flatPair (o κ) P).zag)

/-- **The Gram of the second cup of a flattened pair**: the Gram of the cup of the corner times the projection of
the unit onto the flattened unit. -/
theorem flatAtPair_r_gram {X : TargetRanges (Corner.dagger (d := d) (o := o κ))}
    (P : ConjugatePair (DaggerKaroubi.monoidalDagger (Corner.dagger (d := d) (o := o κ))) X) (c : ℂ)
    (hP : P.r ≫ (DaggerKaroubi.monoidalDagger (Corner.dagger (d := d) (o := o κ))).adjoint P.r = c • 𝟙 _) :
    (flatAtPair e h κ P).r ≫ (DaggerKaroubi.monoidalDagger (symDagger d e)).adjoint (flatAtPair e h κ P).r =
      c • ((DaggerKaroubi.monoidalDagger (symDagger d e)).adjoint (flatAtUnitι e h κ) ≫ flatAtUnitι e h κ) := by
  have key : (flatUnitπ (o κ) ≫ flatM (o κ) P.r) ≫
      (DaggerKaroubi.monoidalDagger (symDagger d (o κ))).adjoint (flatUnitπ (o κ) ≫ flatM (o κ) P.r) =
      c • (flatUnitπ (o κ) ≫ flatUnitι (o κ)) := by
    have e1 : (DaggerKaroubi.monoidalDagger (symDagger d (o κ))).adjoint (flatM (o κ) P.r) =
        flatM (o κ) ((DaggerKaroubi.monoidalDagger (Corner.dagger (d := d) (o := o κ))).adjoint P.r) := rfl
    rw [(DaggerKaroubi.monoidalDagger (symDagger d (o κ))).adjoint_comp, flatUnitπ_adjoint, e1]
    simp only [Category.assoc]
    rw [← Category.assoc (flatM (o κ) P.r), ← flatM_comp, hP, flatM_smul, flatM_id, Linear.smul_comp,
      Category.id_comp, Linear.comp_smul]
  exact symRange_hom_ext (congrArg (fun k => k.hom.f.hom) key)

end Pairs

/-! ### The actions of the unit endomorphisms -/

section Actions

/-- **A unit endomorphism as an endomorphism of the unit of the symmetric ranges.** -/
abbrev symUnit (q : 𝟙_ C ⟶ 𝟙_ C) : 𝟙_ (SymRanges d e) ⟶ 𝟙_ (SymRanges d e) := ObjectProperty.homMk (unitK d q)

/-- **The action of a unit endomorphism** on a range of the symmetric ranges of `e`. -/
abbrev uact (q : 𝟙_ C ⟶ 𝟙_ C) (X : TargetRanges (symDagger d e)) : X ⟶ X :=
  lact (unitK (symDagger d e) (symUnit e q)) X

/-- The symmetric unit of a sum is the sum of the symmetric units. -/
theorem symUnit_add (q q' : 𝟙_ C ⟶ 𝟙_ C) : symUnit (d := d) e (q + q') = symUnit e q + symUnit e q' :=
  ObjectProperty.hom_ext _ rfl

/-- The symmetric unit of zero is zero. -/
theorem symUnit_zero : symUnit (d := d) e (0 : 𝟙_ C ⟶ 𝟙_ C) = 0 :=
  ObjectProperty.hom_ext _ rfl

/-- Symmetric units compose by composing the unit endomorphisms. -/
theorem symUnit_comp (q q' : 𝟙_ C ⟶ 𝟙_ C) : symUnit (d := d) e q ≫ symUnit e q' = symUnit e (q ≫ q') :=
  ObjectProperty.hom_ext _ rfl

/-- The symmetric unit of the identity is the identity. -/
theorem symUnit_one : symUnit (d := d) e (𝟙 (𝟙_ C)) = 𝟙 _ :=
  ObjectProperty.hom_ext _ rfl

/-- The unit action is additive in the unit endomorphism. -/
theorem uact_add (q q' : 𝟙_ C ⟶ 𝟙_ C) (X : TargetRanges (symDagger d e)) :
    uact e (q + q') X = uact e q X + uact e q' X := by
  rw [uact, symUnit_add, unitK_add, lact_add]

/-- The unit action of zero is zero. -/
theorem uact_zero (X : TargetRanges (symDagger d e)) : uact e (0 : 𝟙_ C ⟶ 𝟙_ C) X = 0 := by
  rw [uact, symUnit_zero, unitK_zero, lact_zero]

/-- The unit action of a finite sum is the sum of the actions. -/
theorem uact_sum {ι : Type*} (s : Finset ι) (q : ι → (𝟙_ C ⟶ 𝟙_ C)) (X : TargetRanges (symDagger d e)) :
    uact e (∑ i ∈ s, q i) X = ∑ i ∈ s, uact e (q i) X := by
  classical
  induction s using Finset.induction_on with
  | empty => exact uact_zero e X
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, uact_add, ih]

/-- The unit action of the identity is the identity. -/
theorem uact_one (X : TargetRanges (symDagger d e)) : uact e (𝟙 (𝟙_ C)) X = 𝟙 X := by
  rw [uact, symUnit_one]
  exact lact_id' X

/-- Unit actions compose by composing the unit endomorphisms. -/
theorem uact_comp (q q' : 𝟙_ C ⟶ 𝟙_ C) (X : TargetRanges (symDagger d e)) :
    uact e q X ≫ uact e q' X = uact e (q ≫ q') X := by
  rw [uact, uact, uact, lact_comp, unitK_comp, symUnit_comp]

/-- The unit action is natural. -/
theorem uact_natural (q : 𝟙_ C ⟶ 𝟙_ C) {X Y : TargetRanges (symDagger d e)} (f : X ⟶ Y) :
    uact e q X ≫ f = f ≫ uact e q Y :=
  lact_natural _ f

/-- The unit action on the tensor unit is the unit of the symmetric unit. -/
theorem uact_unit (q : 𝟙_ C ⟶ 𝟙_ C) :
    uact e q (𝟙_ (TargetRanges (symDagger d e))) = unitK (symDagger d e) (symUnit e q) :=
  lact_unit _

/-- The underlying arrow of the action. -/
theorem uact_f (q : 𝟙_ C ⟶ 𝟙_ C) (X : TargetRanges (symDagger d e)) :
    (uact e q X).hom.f = ObjectProperty.homMk (lact (unitK d q) X.obj.X.obj) ≫ X.obj.p :=
  lact_unitK_f (symUnit e q) X

/-- **The action is symmetric on a range whose object is a symmetric range of `q`.** -/
theorem uact_eq_ract {q : 𝟙_ C ⟶ 𝟙_ C} (X : TargetRanges (symDagger d e)) (hX : SymRange d q X.obj.X.obj) :
    uact e q X = ract (unitK (symDagger d e) (symUnit e q)) X := by
  apply DaggerKaroubi.underlying_injective
  change (uact e q X).hom.f = (ract (unitK (symDagger d e) (symUnit e q)) X).hom.f
  rw [uact_f, ract_unitK_f]
  congr 1
  exact ObjectProperty.hom_ext _ hX

/-- **The action of an idempotent on a product** whose left factor it acts on equally from both sides is the product
of the actions. -/
theorem uact_tensor_of_ract {q : 𝟙_ C ⟶ 𝟙_ C} (hq : q ≫ q = q) (X Y : TargetRanges (symDagger d e))
    (hX : uact e q X = ract (unitK (symDagger d e) (symUnit e q)) X) :
    uact e q (X ⊗ Y) = uact e q X ⊗ₘ uact e q Y := by
  rw [MonoidalCategory.tensorHom_def, whiskerLeft_lact, ← hX, ← comp_whiskerRight, uact_comp, hq]
  exact lact_tensor _ X Y

/-- **The action of an idempotent on a product** under which the left factor is symmetric is the product of the
actions. -/
theorem uact_tensor {q : 𝟙_ C ⟶ 𝟙_ C} (hq : q ≫ q = q) (X Y : TargetRanges (symDagger d e))
    (hX : SymRange d q X.obj.X.obj) : uact e q (X ⊗ Y) = uact e q X ⊗ₘ uact e q Y :=
  uact_tensor_of_ract e hq X Y (uact_eq_ract e X hX)

/-- The unit action of a self-adjoint unit endomorphism is self-adjoint. -/
theorem uact_adjoint {q : 𝟙_ C ⟶ 𝟙_ C} (hq : d.adjoint q = q) (X : TargetRanges (symDagger d e)) :
    (DaggerKaroubi.monoidalDagger (symDagger d e)).adjoint (uact e q X) = uact e q X := by
  have hu : (DaggerKaroubi.monoidalDagger (symDagger d e)).adjoint (unitK (symDagger d e) (symUnit e q)) =
      unitK (symDagger d e) (symUnit e q) :=
    symRange_hom_ext (DaggerKaroubi.underlying_injective _ hq)
  simp only [uact, lact, (DaggerKaroubi.monoidalDagger (symDagger d e)).adjoint_comp,
    (DaggerKaroubi.monoidalDagger (symDagger d e)).adjoint_whiskerRight, hu,
    (DaggerKaroubi.monoidalDagger (symDagger d e)).adjoint_leftUnitor, MonoidalDagger.adjoint_leftUnitor_inv,
    Category.assoc]

/-- **The projection of the unit onto a flattened unit** is the action of `o_κ` on the unit. -/
theorem flatAtUnit_proj {ι : Type} {o : ι → (𝟙_ C ⟶ 𝟙_ C)} [∀ κ, Fact (UnitProj d (o κ))]
    (h : ∀ κ (X : TargetRanges d), Absorbs d (o κ) X → SymRange d e X) (κ : ι) :
    (DaggerKaroubi.monoidalDagger (symDagger d e)).adjoint (flatAtUnitι e h κ) ≫ flatAtUnitι e h κ =
      uact e (o κ) (𝟙_ _) := by
  rw [uact_unit]
  exact symRange_hom_ext (flatAtUnitι_proj e h κ)

/-- **A unit endomorphism acts as the identity on a flattened range** of the corner of `o_κ` when it fixes `o_κ`. -/
theorem uact_flatAt_eq {ι : Type} {o : ι → (𝟙_ C ⟶ 𝟙_ C)} [∀ κ, Fact (UnitProj d (o κ))]
    (h : ∀ κ (X : TargetRanges d), Absorbs d (o κ) X → SymRange d e X) {κ : ι} {q : 𝟙_ C ⟶ 𝟙_ C}
    (hq : q ≫ o κ = o κ) (Y : TargetRanges (Corner.dagger (d := d) (o := o κ))) :
    uact e q (flatSAt e h κ Y) = 𝟙 _ := by
  apply DaggerKaroubi.underlying_injective
  change (uact e q (flatSAt e h κ Y)).hom.f = (flatSAt e h κ Y).obj.p
  rw [uact_f]
  have h1 : lact (unitK d q) Y.obj.X.obj = 𝟙 _ := by
    rw [← Category.comp_id (lact (unitK d q) Y.obj.X.obj), ← lact_absorbs Y.obj.X.property, lact_comp,
      unitK_comp, hq, lact_absorbs Y.obj.X.property]
  rw [h1]
  exact Category.id_comp _

/-- **A unit endomorphism acts as zero on a flattened range** of the corner of `o_κ` when it kills `o_κ`. -/
theorem uact_flatAt_zero {ι : Type} {o : ι → (𝟙_ C ⟶ 𝟙_ C)} [∀ κ, Fact (UnitProj d (o κ))]
    (h : ∀ κ (X : TargetRanges d), Absorbs d (o κ) X → SymRange d e X) {κ : ι} {q : 𝟙_ C ⟶ 𝟙_ C}
    (hq : q ≫ o κ = 0) (Y : TargetRanges (Corner.dagger (d := d) (o := o κ))) :
    uact e q (flatSAt e h κ Y) = 0 := by
  apply DaggerKaroubi.underlying_injective
  change (uact e q (flatSAt e h κ Y)).hom.f = 0
  rw [uact_f]
  have h1 : lact (unitK d q) Y.obj.X.obj = 0 := by
    rw [← Category.comp_id (lact (unitK d q) Y.obj.X.obj), ← lact_absorbs Y.obj.X.property, lact_comp,
      unitK_comp, hq, unitK_zero, lact_zero]
  rw [h1]
  exact Limits.zero_comp

/-- **A unit endomorphism acts as the identity from the right on a flattened range** of the corner of `o_κ` when it
fixes `o_κ`. -/
theorem uract_flatAt_eq {ι : Type} {o : ι → (𝟙_ C ⟶ 𝟙_ C)} [∀ κ, Fact (UnitProj d (o κ))]
    (h : ∀ κ (X : TargetRanges d), Absorbs d (o κ) X → SymRange d e X) {κ : ι} {q : 𝟙_ C ⟶ 𝟙_ C}
    (hq : q ≫ o κ = o κ) (Y : TargetRanges (Corner.dagger (d := d) (o := o κ))) :
    ract (unitK (symDagger d e) (symUnit e q)) (flatSAt e h κ Y) = 𝟙 _ := by
  apply DaggerKaroubi.underlying_injective
  change (ract (unitK (symDagger d e) (symUnit e q)) (flatSAt e h κ Y)).hom.f = (flatSAt e h κ Y).obj.p
  rw [ract_unitK_f]
  have h1 : ract (unitK d q) Y.obj.X.obj = 𝟙 _ := by
    rw [← Category.comp_id (ract (unitK d q) Y.obj.X.obj), ← ract_absorbs Y.obj.X.property, ract_comp,
      unitK_comp, hq, ract_absorbs Y.obj.X.property]
  have h2 : ract (symUnit e q) (flatSAt e h κ Y).obj.X = 𝟙 _ := ObjectProperty.hom_ext _ h1
  rw [h2, Category.id_comp]

/-- **A unit endomorphism acts as zero from the right on a flattened range** of the corner of `o_κ` when it kills
`o_κ`. -/
theorem uract_flatAt_zero {ι : Type} {o : ι → (𝟙_ C ⟶ 𝟙_ C)} [∀ κ, Fact (UnitProj d (o κ))]
    (h : ∀ κ (X : TargetRanges d), Absorbs d (o κ) X → SymRange d e X) {κ : ι} {q : 𝟙_ C ⟶ 𝟙_ C}
    (hq : q ≫ o κ = 0) (Y : TargetRanges (Corner.dagger (d := d) (o := o κ))) :
    ract (unitK (symDagger d e) (symUnit e q)) (flatSAt e h κ Y) = 0 := by
  apply DaggerKaroubi.underlying_injective
  change (ract (unitK (symDagger d e) (symUnit e q)) (flatSAt e h κ Y)).hom.f = 0
  rw [ract_unitK_f]
  have h1 : ract (unitK d q) Y.obj.X.obj = 0 := by
    rw [← Category.comp_id (ract (unitK d q) Y.obj.X.obj), ← ract_absorbs Y.obj.X.property, ract_comp,
      unitK_comp, hq, unitK_zero, ract_zero]
  have h2 : ract (symUnit e q) (flatSAt e h κ Y).obj.X = 0 := ObjectProperty.hom_ext _ h1
  rw [h2, Limits.zero_comp]

/-- **The action through an orthogonal decomposition**: the sum of the actions on the summands. -/
theorem uact_orthDecomp (q : 𝟙_ C ⟶ 𝟙_ C) {X : TargetRanges (symDagger d e)} {n : ℕ}
    {A : Fin n → TargetRanges (symDagger d e)} (O : OrthDecomp (DaggerKaroubi.monoidalDagger (symDagger d e)) X n A) :
    uact e q X = ∑ j, (DaggerKaroubi.monoidalDagger (symDagger d e)).adjoint (O.ι j) ≫ uact e q (A j) ≫ O.ι j := by
  conv_lhs => rw [← Category.id_comp (uact e q X), ← O.total]
  rw [Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Category.assoc, uact_natural]

end Actions

/-! ### Direct sums of conjugate pairs -/

/-- **The Gram of the second cup of a direct sum of pairs** is the sum of the Grams of the summands. -/
theorem sumR_gram {K : Type*} [Category K] [MonoidalCategory K] [Preadditive K] [Linear ℂ K]
    [MonoidalPreadditive K] [MonoidalLinear ℂ K] {dK : MonoidalDagger K} {X Xb : K} {n : ℕ} {A : Fin n → K}
    (P : ∀ j, ConjugatePair dK (A j)) (D : OrthDecomp dK X n A) (D' : OrthDecomp dK Xb n (fun j => (P j).dual)) :
    ConjugatePair.sumR P D D' ≫ dK.adjoint (ConjugatePair.sumR P D D') = ∑ j, (P j).r ≫ dK.adjoint (P j).r := by
  rw [ConjugatePair.adjoint_sumR, ConjugatePair.sumR, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Category.assoc, Preadditive.comp_sum, Preadditive.comp_sum, Finset.sum_eq_single j]
  · rw [← Category.assoc (D'.ι j ⊗ₘ D.ι j), tensorHom_comp_tensorHom, D'.iso, D.iso,
      MonoidalCategory.id_tensorHom_id, Category.id_comp]
  · intro k _ hk
    rw [← Category.assoc (D'.ι j ⊗ₘ D.ι j), tensorHom_comp_tensorHom, D'.orth j k (Ne.symm hk),
      MonoidalPreadditive.zero_tensor, Limits.zero_comp, Limits.comp_zero]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- The first snake of a conjugate pair in the form of the graded letters. -/
theorem pair_snake_s {K : Type*} [Category K] [MonoidalCategory K] [Preadditive K] [Linear ℂ K]
    {dK : MonoidalDagger K} {X : K} (P : ConjugatePair dK X) :
    (λ_ X).inv ≫ P.s ▷ X ≫ (α_ _ _ _).hom ≫ X ◁ dK.adjoint P.r ≫ (ρ_ X).hom = 𝟙 X := by
  rw [reassoc_of% P.zag]
  simp

/-- The second snake of a conjugate pair in the form of the graded letters. -/
theorem pair_snake_r {K : Type*} [Category K] [MonoidalCategory K] [Preadditive K] [Linear ℂ K]
    {dK : MonoidalDagger K} {X : K} (P : ConjugatePair dK X) :
    (ρ_ P.dual).inv ≫ P.dual ◁ P.s ≫ (α_ _ _ _).inv ≫ dK.adjoint P.r ▷ P.dual ≫ (λ_ P.dual).hom = 𝟙 P.dual := by
  rw [reassoc_of% P.zig]
  simp

/-! ### The complement of a unit projection -/

section Compl

/-- The left action of a difference is the difference of the actions. -/
theorem lact_sub' {K : Type*} [Category K] [MonoidalCategory K] [Preadditive K] [MonoidalPreadditive K]
    (f g : 𝟙_ K ⟶ 𝟙_ K) (X : K) : lact (f - g) X = lact f X - lact g X := by
  rw [eq_sub_iff_add_eq, ← lact_add, sub_add_cancel]

/-- The right action of a difference is the difference of the actions. -/
theorem ract_sub' {K : Type*} [Category K] [MonoidalCategory K] [Preadditive K] [MonoidalPreadditive K]
    (f g : 𝟙_ K ⟶ 𝟙_ K) (X : K) : ract (f - g) X = ract f X - ract g X := by
  rw [eq_sub_iff_add_eq, ← ract_add, sub_add_cancel]

/-- The unit of a difference in the target ranges is the difference of the units. -/
theorem unitK_sub (f g : 𝟙_ C ⟶ 𝟙_ C) : unitK d (f - g) = unitK d f - unitK d g := by
  rw [eq_sub_iff_add_eq, ← unitK_add, sub_add_cancel]

variable {e}

/-- **The complement of a unit projection is a unit projection.** -/
theorem unitProj_compl (he : UnitProj d e) : UnitProj d (𝟙 _ - e) where
  idem := by
    simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.comp_id, he.idem, sub_self,
      sub_zero]
  sa := by rw [map_sub, d.adjoint_id, he.sa]

/-- **A symmetric range of `e` is a symmetric range of its complement.** -/
theorem symRange_compl {X : TargetRanges d} (hX : SymRange d e X) : SymRange d (𝟙 _ - e) X := by
  change lact (unitK d (𝟙 _ - e)) X = ract (unitK d (𝟙 _ - e)) X
  rw [unitK_sub, unitK_one, lact_sub', ract_sub', lact_id', ract_id']
  exact congrArg (𝟙 X - ·) hX

/-- **A range absorbed by the complement of a unit projection is a symmetric range of it**: both actions vanish. -/
theorem symRange_of_absorbs_compl (he : UnitProj d e) {X : TargetRanges d} (hX : Absorbs d (𝟙 _ - e) X) :
    SymRange d e X := by
  have : Fact (UnitProj d (𝟙 _ - e)) := ⟨unitProj_compl he⟩
  have h0 : e ≫ (𝟙 _ - e) = 0 := by rw [Preadditive.comp_sub, Category.comp_id, he.idem, sub_self]
  change lact (unitK d e) X = ract (unitK d e) X
  rw [← Category.comp_id (lact (unitK d e) X), ← lact_absorbs hX, lact_comp, unitK_comp, h0, unitK_zero,
    lact_zero, ← Category.comp_id (ract (unitK d e) X), ← ract_absorbs hX, ract_comp, unitK_comp, h0, unitK_zero,
    ract_zero]

end Compl

/-! ### A complete orthogonal family of unit projections -/

section Family

variable {M : ℕ} {w : Fin M → (𝟙_ C ⟶ 𝟙_ C)} [∀ m, Fact (UnitProj d (w m))]
  (h : ∀ m (X : TargetRanges d), Absorbs d (w m) X → SymRange d e X)

/-- **The action of a member on an orthogonal sum of flattened ranges of the members** is the projection onto its
summand. -/
theorem uact_famDecomp (horth : ∀ m m', m ≠ m' → w m ≫ w m' = 0) {X : TargetRanges (symDagger d e)}
    {Y : ∀ m, TargetRanges (Corner.dagger (d := d) (o := w m))}
    (O : OrthDecomp (DaggerKaroubi.monoidalDagger (symDagger d e)) X M (fun j => flatSAt e h j (Y j))) (m : Fin M) :
    uact e (w m) X = (DaggerKaroubi.monoidalDagger (symDagger d e)).adjoint (O.ι m) ≫ O.ι m := by
  rw [uact_orthDecomp e (w m) O, Finset.sum_eq_single m]
  · rw [uact_flatAt_eq e h (Fact.out : UnitProj d (w m)).idem, Category.id_comp]
  · intro j _ hj
    rw [uact_flatAt_zero e h (horth m j (Ne.symm hj)), Limits.zero_comp, Limits.comp_zero]
  · intro hm; exact absurd (Finset.mem_univ m) hm

/-- **The unit is the orthogonal sum of the flattened units of a complete orthogonal family.** -/
def unitFamDecomp (horth : ∀ m m', m ≠ m' → w m ≫ w m' = 0) (hsum : ∑ m, w m = 𝟙 _) :
    OrthDecomp (DaggerKaroubi.monoidalDagger (symDagger d e)) (𝟙_ (TargetRanges (symDagger d e))) M
      (fun m => flatSAt e h m (𝟙_ (TargetRanges (Corner.dagger (d := d) (o := w m))))) where
  ι m := flatAtUnitι e h m
  iso m := flatAtUnitι_iso e h m
  orth m m' hmm' := symRange_hom_ext (DaggerKaroubi.underlying_injective _ (by
    change w m ≫ d.adjoint (w m') = 0
    rw [(Fact.out : UnitProj d (w m')).sa, horth m m' hmm']))
  total := by
    rw [Finset.sum_congr rfl fun m _ => flatAtUnit_proj e h m, ← uact_sum, hsum, uact_one]

variable (d w) in
/-- **A family of conjugate pairs of the corners of the members**, with a common Gram `λ` of their second cups. -/
structure FamPairs (lam : ℝ) where
  X : ∀ m, TargetRanges (Corner.dagger (d := d) (o := w m))
  P : ∀ m, ConjugatePair (DaggerKaroubi.monoidalDagger (Corner.dagger (d := d) (o := w m))) (X m)
  gram : ∀ m, (P m).r ≫ (DaggerKaroubi.monoidalDagger (Corner.dagger (d := d) (o := w m))).adjoint (P m).r =
    (lam : ℂ) • 𝟙 _

variable (sums : HasOrthSums d) {lam : ℝ} (Q : FamPairs d w lam)

/-- **The orthogonal sum of the flattened objects of a family of pairs.** -/
def extObj : TargetRanges (symDagger d e) :=
  (range_has_orth_sums (sym_has_orth_sums sums e) M (fun m => flatSAt e h m (Q.X m))).choose

/-- Its decomposition into the flattened objects. -/
def extDecomp :
    OrthDecomp (DaggerKaroubi.monoidalDagger (symDagger d e)) (extObj e h sums Q) M (fun m => flatSAt e h m (Q.X m)) :=
  (range_has_orth_sums (sym_has_orth_sums sums e) M (fun m => flatSAt e h m (Q.X m))).choose_spec.some

/-- **The orthogonal sum of the flattened conjugate objects.** -/
def extDual : TargetRanges (symDagger d e) :=
  (range_has_orth_sums (sym_has_orth_sums sums e) M (fun m => flatSAt e h m (Q.P m).dual)).choose

/-- Its decomposition into the flattened conjugate objects. -/
def extDualDecomp :
    OrthDecomp (DaggerKaroubi.monoidalDagger (symDagger d e)) (extDual e h sums Q) M
      (fun m => flatSAt e h m (Q.P m).dual) :=
  (range_has_orth_sums (sym_has_orth_sums sums e) M (fun m => flatSAt e h m (Q.P m).dual)).choose_spec.some

/-- **The direct sum of the flattened pairs** (Section 44). -/
def extPair : ConjugatePair (DaggerKaroubi.monoidalDagger (symDagger d e)) (extObj e h sums Q) :=
  ConjugatePair.directSum (fun m => flatAtPair e h m (Q.P m)) (extDecomp e h sums Q) (extDualDecomp e h sums Q)

/-- **The second cup of the direct sum has Gram `λ`**: the projections onto the flattened units sum to the unit. -/
theorem extPair_r_gram (hsum : ∑ m, w m = 𝟙 _) :
    (extPair e h sums Q).r ≫ (DaggerKaroubi.monoidalDagger (symDagger d e)).adjoint (extPair e h sums Q).r =
      (lam : ℂ) • 𝟙 _ := by
  refine (sumR_gram (fun m => flatAtPair e h m (Q.P m)) (extDecomp e h sums Q) (extDualDecomp e h sums Q)).trans
    ?_
  rw [Finset.sum_congr rfl fun m _ => flatAtPair_r_gram e h m (Q.P m) (lam : ℂ) (Q.gram m),
    ← Finset.smul_sum, Finset.sum_congr rfl fun m _ => flatAtUnit_proj e h m, ← uact_sum, hsum, uact_one]

end Family

/-! ### The corners with the complement of their sum -/

section Rest

variable {N : ℕ}

variable (o : Fin N → (𝟙_ C ⟶ 𝟙_ C)) in
/-- **The family of the complement of `e` followed by the members of `o`.** -/
abbrev restFam : Fin (N + 1) → (𝟙_ C ⟶ 𝟙_ C) := Fin.cons (𝟙 _ - e) o

variable {e} {o : Fin N → (𝟙_ C ⟶ 𝟙_ C)}

/-- The fact `UnitProj d (restFam e o m)`. -/
instance restFam_fact [Fact (UnitProj d e)] [∀ c, Fact (UnitProj d (o c))] (m : Fin (N + 1)) :
    Fact (UnitProj d (restFam e o m)) :=
  Fin.cases (motive := fun m => Fact (UnitProj d (restFam e o m))) ⟨unitProj_compl Fact.out⟩
    (fun c => (inferInstance : Fact (UnitProj d (o c)))) m

/-- A member of an orthogonal family of idempotents with sum `e` is fixed by `e`. -/
theorem sum_comp_member (horth : ∀ c c', c ≠ c' → o c ≫ o c' = 0) (hidem : ∀ c, o c ≫ o c = o c)
    (he : e = ∑ c, o c) (c : Fin N) : e ≫ o c = o c := by
  rw [he, Preadditive.sum_comp, Finset.sum_eq_single c]
  · exact hidem c
  · intro c' _ hc'; exact horth c' c hc'
  · intro hc; exact absurd (Finset.mem_univ c) hc

/-- A member of an orthogonal family of idempotents is fixed by their sum. -/
theorem member_comp_sum (horth : ∀ c c', c ≠ c' → o c ≫ o c' = 0) (hidem : ∀ c, o c ≫ o c = o c)
    (he : e = ∑ c, o c) (c : Fin N) : o c ≫ e = o c := by
  rw [he, Preadditive.comp_sum, Finset.sum_eq_single c]
  · exact hidem c
  · intro c' _ hc'; exact horth c c' (Ne.symm hc')
  · intro hc; exact absurd (Finset.mem_univ c) hc

/-- The complement of `e` kills the members. -/
theorem compl_comp_member (horth : ∀ c c', c ≠ c' → o c ≫ o c' = 0) (hidem : ∀ c, o c ≫ o c = o c)
    (he : e = ∑ c, o c) (c : Fin N) : (𝟙 _ - e) ≫ o c = 0 := by
  rw [Preadditive.sub_comp, Category.id_comp, sum_comp_member horth hidem he c, sub_self]

/-- A member of an orthogonal family of idempotents is killed by the complement of their sum. -/
theorem member_comp_compl (horth : ∀ c c', c ≠ c' → o c ≫ o c' = 0) (hidem : ∀ c, o c ≫ o c = o c)
    (he : e = ∑ c, o c) (c : Fin N) : o c ≫ (𝟙 _ - e) = 0 := by
  rw [Preadditive.comp_sub, Category.comp_id, member_comp_sum horth hidem he c, sub_self]

/-- **The members of the family with the complement are orthogonal.** -/
theorem restFam_orth (horth : ∀ c c', c ≠ c' → o c ≫ o c' = 0) (hidem : ∀ c, o c ≫ o c = o c)
    (he : e = ∑ c, o c) : ∀ m m', m ≠ m' → restFam e o m ≫ restFam e o m' = 0 := by
  intro m m' hmm'
  induction m using Fin.cases with
  | zero =>
    induction m' using Fin.cases with
    | zero => exact absurd rfl hmm'
    | succ c' => exact compl_comp_member horth hidem he c'
  | succ c =>
    induction m' using Fin.cases with
    | zero => exact member_comp_compl horth hidem he c
    | succ c' => exact horth c c' fun hcc => hmm' (congrArg Fin.succ hcc)

/-- **The members of the family with the complement sum to the identity.** -/
theorem restFam_sum (he : e = ∑ c, o c) : ∑ m, restFam e o m = 𝟙 _ := by
  rw [Fin.sum_univ_succ]
  change (𝟙 _ - e) + ∑ c, o c = 𝟙 _
  rw [← he, sub_add_cancel]

/-- The ranges absorbed by a member of the family with the complement are symmetric ranges of `e`. -/
theorem restFam_absorbs (he1 : UnitProj d e) (h : ∀ c (X : TargetRanges d), Absorbs d (o c) X → SymRange d e X) :
    ∀ m (X : TargetRanges d), Absorbs d (restFam e o m) X → SymRange d e X := by
  intro m
  induction m using Fin.cases with
  | zero => exact fun X hX => symRange_of_absorbs_compl he1 hX
  | succ c => exact h c

end Rest

/-! ### The parts of a symmetric range of the sum -/

section Parts

variable {N : ℕ} {o : Fin N → (𝟙_ C ⟶ 𝟙_ C)} [∀ c, Fact (UnitProj d (o c))]
  (h : ∀ c (X : TargetRanges d), Absorbs d (o c) X → SymRange d e X)

/-- **The parts of a symmetric range of the sum of the corners** (Section 44): maps into flattened ranges
of the corners whose Grams are the actions of the units of the corners, and a map into the unit whose Gram is the
action of the complement of the sum. -/
structure SumParts (X : TargetRanges (symDagger d e)) where
  P : ∀ c, TargetRanges (Corner.dagger (d := d) (o := o c))
  π : ∀ c, X ⟶ flatSAt e h c (P c)
  hπ : ∀ c, π c ≫ (DaggerKaroubi.monoidalDagger (symDagger d e)).adjoint (π c) = uact e (o c) X
  ρ : X ⟶ 𝟙_ (TargetRanges (symDagger d e))
  hρ : ρ ≫ (DaggerKaroubi.monoidalDagger (symDagger d e)).adjoint ρ = uact e (𝟙 _ - e) X

variable {e h}

/-- **The Grams of the parts sum to the identity.** -/
theorem SumParts.gram {X : TargetRanges (symDagger d e)} (S : SumParts e h X) (he : e = ∑ c, o c) :
    ∑ c, S.π c ≫ (DaggerKaroubi.monoidalDagger (symDagger d e)).adjoint (S.π c) +
      S.ρ ≫ (DaggerKaroubi.monoidalDagger (symDagger d e)).adjoint S.ρ = 𝟙 X := by
  rw [Finset.sum_congr rfl fun c _ => S.hπ c, S.hρ, ← uact_sum, ← uact_add, ← he, add_sub_cancel, uact_one]

/-- **A unit of the corners acts equally from both sides on a range with parts**: its right action is that of its
product with `e`, through the Grams of the parts, and acts on the flattened range of a part as the identity or zero. -/
theorem SumParts.uact_eq_ract {X : TargetRanges (symDagger d e)} (S : SumParts e h X)
    (horth : ∀ c c', c ≠ c' → o c ≫ o c' = 0) (he : e = ∑ c, o c) (c : Fin N) :
    uact e (o c) X = ract (unitK (symDagger d e) (symUnit e (o c))) X := by
  have hidem : ∀ c, o c ≫ o c = o c := fun c => (Fact.out : UnitProj d (o c)).idem
  have h1 : ract (unitK (symDagger d e) (symUnit e (o c))) X =
      ract (unitK (symDagger d e) (symUnit e (o c))) X ≫ uact e e X := by
    rw [Cut.uact_eq_ract e X X.obj.X.property, ract_comp, unitK_comp, symUnit_comp,
      member_comp_sum horth hidem he c]
  have h2 : uact e e X = ∑ c', S.π c' ≫ (DaggerKaroubi.monoidalDagger (symDagger d e)).adjoint (S.π c') := by
    have he' : uact e e X = uact e (∑ c', o c') X := congrArg (fun q => uact e q X) he
    rw [he', uact_sum]
    exact Finset.sum_congr rfl fun c' _ => (S.hπ c').symm
  have h3 : ∀ c', ract (unitK (symDagger d e) (symUnit e (o c))) X ≫ S.π c' =
      S.π c' ≫ ract (unitK (symDagger d e) (symUnit e (o c))) (flatSAt e h c' (S.P c')) :=
    fun c' => ract_natural _ (S.π c')
  rw [h1, h2, Preadditive.comp_sum, Finset.sum_eq_single c]
  · rw [← Category.assoc, h3, uract_flatAt_eq e h (hidem c), Category.comp_id, S.hπ c]
  · intro c' _ hc'
    rw [← Category.assoc, h3, uract_flatAt_zero e h (horth c c' (Ne.symm hc')), Limits.comp_zero, Limits.zero_comp]
  · intro hc; exact absurd (Finset.mem_univ c) hc

/-- **The parts of a product** are the products of the parts. -/
def SumParts.tensor [Fact (UnitProj d e)] (horth : ∀ c c', c ≠ c' → o c ≫ o c' = 0) (he : e = ∑ c, o c)
    {X Y : TargetRanges (symDagger d e)} (S : SumParts e h X) (T : SumParts e h Y) : SumParts e h (X ⊗ Y) where
  P c := S.P c ⊗ T.P c
  π c := S.π c ⊗ₘ T.π c
  hπ c := by
    change (S.π c ⊗ₘ T.π c) ≫ (DaggerKaroubi.monoidalDagger (symDagger d e)).adjoint
      (S.π c ⊗ₘ T.π c : X ⊗ Y ⟶ flatSAt e h c (S.P c) ⊗ flatSAt e h c (T.P c)) = _
    rw [Graded.adjoint_tensorHom (DaggerKaroubi.monoidalDagger (symDagger d e)), tensorHom_comp_tensorHom, S.hπ c,
      T.hπ c]
    exact (uact_tensor_of_ract e (Fact.out : UnitProj d (o c)).idem X Y (S.uact_eq_ract horth he c)).symm
  ρ := (S.ρ ⊗ₘ T.ρ) ≫ (λ_ _).hom
  hρ := by
    rw [(DaggerKaroubi.monoidalDagger (symDagger d e)).adjoint_comp,
      (DaggerKaroubi.monoidalDagger (symDagger d e)).adjoint_leftUnitor,
      Graded.adjoint_tensorHom (DaggerKaroubi.monoidalDagger (symDagger d e)), Category.assoc,
      Iso.hom_inv_id_assoc, tensorHom_comp_tensorHom, S.hρ, T.hρ]
    exact (uact_tensor e (unitProj_compl (Fact.out : UnitProj d e)).idem X Y
      (symRange_compl X.obj.X.property)).symm

variable (e h) in
/-- **The parts of the unit**: the projections onto the flattened units of the corners and the complement. -/
def SumParts.unit [Fact (UnitProj d e)] : SumParts e h (𝟙_ (TargetRanges (symDagger d e))) where
  P _ := 𝟙_ _
  π c := (DaggerKaroubi.monoidalDagger (symDagger d e)).adjoint (flatAtUnitι e h c)
  hπ c := by
    rw [(DaggerKaroubi.monoidalDagger (symDagger d e)).adjoint_adjoint]
    exact flatAtUnit_proj e h c
  ρ := uact e (𝟙 _ - e) (𝟙_ _)
  hρ := by
    rw [uact_adjoint e (unitProj_compl (Fact.out : UnitProj d e)).sa, uact_comp,
      (unitProj_compl (Fact.out : UnitProj d e)).idem]

/-- **The parts of an orthogonal sum of flattened ranges of the corners** (the letters of the sum). -/
def SumParts.ofDecomp (horth : ∀ c c', c ≠ c' → o c ≫ o c' = 0) (he : e = ∑ c, o c)
    {X : TargetRanges (symDagger d e)} {Y : ∀ c, TargetRanges (Corner.dagger (d := d) (o := o c))}
    (O : OrthDecomp (DaggerKaroubi.monoidalDagger (symDagger d e)) X N (fun c => flatSAt e h c (Y c))) :
    SumParts e h X where
  P := Y
  π c := (DaggerKaroubi.monoidalDagger (symDagger d e)).adjoint (O.ι c)
  hπ c := by
    rw [(DaggerKaroubi.monoidalDagger (symDagger d e)).adjoint_adjoint]
    exact (uact_famDecomp e h horth O c).symm
  ρ := 0
  hρ := by
    rw [Limits.zero_comp, uact_orthDecomp e _ O]
    refine (Finset.sum_eq_zero fun c _ => ?_).symm
    rw [uact_flatAt_zero e h (compl_comp_member horth (fun c => (Fact.out : UnitProj d (o c)).idem) he c),
      Limits.zero_comp, Limits.comp_zero]

/-- **The parts of an orthogonal sum of flattened ranges of the corners and of the complement**, when the summand of
the complement embeds isometrically in the unit. -/
def SumParts.ofFam [Fact (UnitProj d e)]
    (h' : ∀ m (X : TargetRanges d), Absorbs d (restFam e o m) X → SymRange d e X)
    (horth' : ∀ m m', m ≠ m' → restFam e o m ≫ restFam e o m' = 0)
    {X : TargetRanges (symDagger d e)} {Y : ∀ m, TargetRanges (Corner.dagger (d := d) (o := restFam e o m))}
    (O : OrthDecomp (DaggerKaroubi.monoidalDagger (symDagger d e)) X (N + 1) (fun m => flatSAt e h' m (Y m)))
    (u0 : flatSAt e h' 0 (Y 0) ⟶ 𝟙_ (TargetRanges (symDagger d e)))
    (hu0 : u0 ≫ (DaggerKaroubi.monoidalDagger (symDagger d e)).adjoint u0 = 𝟙 _) : SumParts e h X where
  P c := Y c.succ
  π c := (DaggerKaroubi.monoidalDagger (symDagger d e)).adjoint (O.ι c.succ)
  hπ c := by
    rw [(DaggerKaroubi.monoidalDagger (symDagger d e)).adjoint_adjoint]
    exact (uact_famDecomp e h' horth' O c.succ).symm
  ρ := (DaggerKaroubi.monoidalDagger (symDagger d e)).adjoint (O.ι 0) ≫ u0
  hρ := by
    rw [(DaggerKaroubi.monoidalDagger (symDagger d e)).adjoint_comp,
      (DaggerKaroubi.monoidalDagger (symDagger d e)).adjoint_adjoint, Category.assoc, ← Category.assoc u0, hu0,
      Category.id_comp]
    exact (uact_famDecomp e h' horth' O 0).symm

end Parts

/-! ### Columns into the words of the sum -/

section Columns

variable {N : ℕ} {o : Fin N → (𝟙_ C ⟶ 𝟙_ C)} [∀ c, Fact (UnitProj d (o c))]
  (h : ∀ c (X : TargetRanges d), Absorbs d (o c) X → SymRange d e X)
  {κ Λ : Type} {Rs : κ → TargetRanges (symDagger d e)} {Ds : Λ → TargetRanges (symDagger d e)}
  {Rc : ∀ c, κ → TargetRanges (Corner.dagger (d := d) (o := o c))}
  {Dc : ∀ c, Λ → TargetRanges (Corner.dagger (d := d) (o := o c))}
  (OR : ∀ x, OrthDecomp (DaggerKaroubi.monoidalDagger (symDagger d e)) (Rs x) N (fun c => flatSAt e h c (Rc c x)))
  (OD : ∀ b, OrthDecomp (DaggerKaroubi.monoidalDagger (symDagger d e)) (Ds b) N (fun c => flatSAt e h c (Dc c b)))

/-- **The flattened reading of a word of a corner inside the reading of the word of the sum**: the inclusions of the
summands of the letters, and of the flattened unit. -/
def sumτ (c : Fin N) : ∀ P : Word (Λ ⊕ κ), flatSAt e h c (real (gl (Rc c) (Dc c)) P) ⟶ real (gl Rs Ds) P
  | .empty => flatAtUnitι e h c
  | .letter (.inl b) => (OD b).ι c
  | .letter (.inr x) => (OR x).ι c
  | .tensor P Q => sumτ c P ⊗ₘ sumτ c Q

/-- It is an isometry. -/
theorem sumτ_iso (c : Fin N) : ∀ P : Word (Λ ⊕ κ),
    sumτ e h OR OD c P ≫ (DaggerKaroubi.monoidalDagger (symDagger d e)).adjoint (sumτ e h OR OD c P) = 𝟙 _
  | .empty => flatAtUnitι_iso e h c
  | .letter (.inl b) => (OD b).iso c
  | .letter (.inr x) => (OR x).iso c
  | .tensor P Q => by
    change (sumτ e h OR OD c P ⊗ₘ sumτ e h OR OD c Q) ≫ (DaggerKaroubi.monoidalDagger (symDagger d e)).adjoint
      (sumτ e h OR OD c P ⊗ₘ sumτ e h OR OD c Q) = 𝟙 _
    rw [Graded.adjoint_tensorHom (DaggerKaroubi.monoidalDagger (symDagger d e)), tensorHom_comp_tensorHom,
      sumτ_iso c P, sumτ_iso c Q, MonoidalCategory.id_tensorHom_id]

/-- **A row of a corner flattens to a row of the symmetric ranges of `e`.** -/
theorem RowIso.flat_at {c : Fin N} {ι' : Type*} {B : TargetRanges (Corner.dagger (d := d) (o := o c))}
    {F : ι' → TargetRanges (Corner.dagger (d := d) (o := o c))} {xs : List ι'}
    (hB : RowIso (DaggerKaroubi.monoidalDagger (Corner.dagger (d := d) (o := o c))) B F xs) :
    RowIso (DaggerKaroubi.monoidalDagger (symDagger d e)) (flatSAt e h c B) (fun x => flatSAt e h c (F x)) xs := by
  obtain ⟨g, hg, hs⟩ := hB
  refine ⟨g.map fun p => ⟨p.1, flatAtM e h c p.2⟩, by rw [← hg, List.map_map]; rfl, ?_⟩
  have e1 : gram (DaggerKaroubi.monoidalDagger (symDagger d e))
      (g.map fun p => (⟨p.1, flatAtM e h c p.2⟩ : Σ x, flatSAt e h c B ⟶ flatSAt e h c (F x))) =
      flatAtM e h c (gram (DaggerKaroubi.monoidalDagger (Corner.dagger (d := d) (o := o c))) g) := by
    simp only [gram, List.map_map, Function.comp_def, flatAtM_listSum]
    rfl
  rw [e1, hs]
  rfl

include OR OD in
/-- **The columns of a part**: the columns of a row of a corner, flattened, read in the words of the sum and composed
with a map into the flattened range; their Gram is the Gram of the map. -/
theorem exists_gram_part {c : Fin N} {B : TargetRanges (Corner.dagger (d := d) (o := o c))}
    {ls : List (List (Λ ⊕ κ))}
    (hB : RowIso (DaggerKaroubi.monoidalDagger (Corner.dagger (d := d) (o := o c))) B
      (fun l => real (gl (Rc c) (Dc c)) (listW l)) ls)
    {X : TargetRanges (symDagger d e)} (π : X ⟶ flatSAt e h c B) :
    ∃ f : List (Σ l : List (Λ ⊕ κ), X ⟶ real (gl Rs Ds) (listW l)), f.map Sigma.fst = ls ∧
      gram (DaggerKaroubi.monoidalDagger (symDagger d e)) f =
        π ≫ (DaggerKaroubi.monoidalDagger (symDagger d e)).adjoint π := by
  obtain ⟨g, hg, hs⟩ := (RowIso.flat_at e h hB).map (G := fun l => real (gl Rs Ds) (listW l)) id
    (fun l => sumτ e h OR OD c (listW l)) (fun l _ => sumτ_iso e h OR OD c (listW l))
  refine ⟨g.map fun p => ⟨p.1, π ≫ p.2⟩, ?_, ?_⟩
  · rw [List.map_map]
    exact hg.trans (List.map_id ls)
  · rw [gram_comp, hs, Category.id_comp]

/-- The Gram of a concatenation of families is the sum of their Grams. -/
theorem gram_flatMap' {K : Type*} [Category K] [MonoidalCategory K] [Preadditive K] [Linear ℂ K]
    [MonoidalPreadditive K] [MonoidalLinear ℂ K] {dK : MonoidalDagger K} {α ι' : Type*} {A : K} {F : ι' → K}
    (f : α → List (Σ x : ι', A ⟶ F x)) :
    ∀ l : List α, gram dK (l.flatMap f) = (l.map fun a => gram dK (f a)).sum
  | [] => rfl
  | a :: l => by rw [List.flatMap_cons, gram_append, gram_flatMap' f l, List.map_cons, List.sum_cons]

variable {e h}

include OR OD in
/-- **The columns of a symmetric range of the sum with parts**, from rows of the parts: the columns of the parts read
in the words of the sum, and the map to the unit as a column on the empty word. -/
theorem SumParts.rowIso (he : e = ∑ c, o c) {X : TargetRanges (symDagger d e)} (S : SumParts e h X)
    {ls : Fin N → List (List (Λ ⊕ κ))}
    (hP : ∀ c, RowIso (DaggerKaroubi.monoidalDagger (Corner.dagger (d := d) (o := o c))) (S.P c)
      (fun l => real (gl (Rc c) (Dc c)) (listW l)) (ls c)) :
    RowIso (DaggerKaroubi.monoidalDagger (symDagger d e)) X (fun l => real (gl Rs Ds) (listW l))
      ((List.finRange N).flatMap ls ++ [[]]) := by
  choose f hf hg using fun c => exists_gram_part e h OR OD (hP c) (S.π c)
  refine ⟨(List.finRange N).flatMap f ++ [⟨[], S.ρ⟩], ?_, ?_⟩
  · simp only [List.map_append, List.map_flatMap, hf, List.map_cons, List.map_nil]
  · rw [gram_append, gram_flatMap', gram_cons, gram_nil, add_zero]
    simp only [hg]
    rw [← Fin.sum_univ_def]
    exact S.gram he

include OR OD in
/-- **The columns of a symmetric range with one part** whose map is an isometry. -/
theorem rowIso_of_part {c : Fin N} {B : TargetRanges (Corner.dagger (d := d) (o := o c))}
    {ls : List (List (Λ ⊕ κ))}
    (hB : RowIso (DaggerKaroubi.monoidalDagger (Corner.dagger (d := d) (o := o c))) B
      (fun l => real (gl (Rc c) (Dc c)) (listW l)) ls)
    {X : TargetRanges (symDagger d e)} (π : X ⟶ flatSAt e h c B)
    (hπ : π ≫ (DaggerKaroubi.monoidalDagger (symDagger d e)).adjoint π = 𝟙 X) :
    RowIso (DaggerKaroubi.monoidalDagger (symDagger d e)) X (fun l => real (gl Rs Ds) (listW l)) ls := by
  obtain ⟨f, hf, hg⟩ := exists_gram_part e h OR OD hB π
  exact ⟨f, hf, hg.trans hπ⟩

end Columns

/-! ### Presentations from rows of words -/

/-- **A presentation from a row of words of at most `n + 1` letters** (`exists_pres`): its summands are at most
`Σ_P dim Hom(A, P)` over these words, of at most `n + 2` leaves, when every map between two of these words lies in
`T`. -/
theorem RowIso.exists_pres_words {K : Type*} [Category K] [MonoidalCategory K] [Preadditive K] [Linear ℂ K]
    [MonoidalPreadditive K] [MonoidalLinear ℂ K] {dK : MonoidalDagger K} {τ : Type} [Fintype τ] [DecidableEq τ]
    {L : τ → K} (T : WordCat L dK) {A : K} [∀ P : Word τ, FiniteDimensional ℂ (A ⟶ real L P)] {n : ℕ}
    (hT : ∀ P ∈ listWords (τ := τ) (n + 1), ∀ Q ∈ listWords (τ := τ) (n + 1), ∀ g : real L P ⟶ real L Q,
      g ∈ T.S P Q)
    {ls : List (List τ)} (hls : ∀ l ∈ ls, l.length ≤ n + 1) (h : RowIso dK A (fun l => real L (listW l)) ls) :
    ∃ p : Pres T A, Fintype.card p.ι ≤ ∑ P ∈ listWords (τ := τ) (n + 1), Module.finrank ℂ (A ⟶ real L P) ∧
      ∀ i, wleaves (p.P i) ≤ n + 2 := by
  obtain ⟨f, hf, hs⟩ := h
  obtain ⟨p, hcard, hmem⟩ := SymPlGH.Decision.Spaces.Graded.exists_pres T (listWords (τ := τ) (n + 1))
    (f.map fun q => (⟨listW q.1, q.2⟩ : Σ P : Word τ, A ⟶ real L P))
    (fun q hq => by
      obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
      exact listW_mem (hls q'.1 (hf ▸ List.mem_map_of_mem hq')))
    (by rw [List.map_map]; exact hs) hT
  exact ⟨p, hcard, fun i => wleaves_of_mem_listWords (hmem i)⟩


/-! ### Presentations with a summand -/

section Pad

variable {K : Type*} [Category K] [MonoidalCategory K] [Preadditive K] [Linear ℂ K]
  [MonoidalPreadditive K] [MonoidalLinear ℂ K] {dK : MonoidalDagger K} {τ : Type} {L : τ → K}
  {T : WordCat L dK} {A : K}

/-- **A presentation with a summand**: a presentation without summands presents a zero object (its identity is the
empty sum), which the zero map into the empty word with weight one presents with one summand. -/
def Pres.pad (p : Pres T A) : Pres T A := by
  classical
  exact if h : IsEmpty p.ι then
    { ι := Unit
      P := fun _ => .empty
      j := fun _ => 0
      w := fun _ => 1
      w_pos := fun _ => one_pos
      iso := by
        have := h
        have h0 : 𝟙 A = 0 := p.iso.symm.trans (Fintype.sum_empty _)
        rw [h0]
        simp only [Fintype.sum_unique, Limits.zero_comp, smul_zero]
      proj := fun _ _ => by
        simp only [Limits.comp_zero]
        exact (T.S _ _).zero_mem }
  else p

/-- A padded presentation has at least one summand. -/
theorem Pres.pad_nonempty (p : Pres T A) : Nonempty (Pres.pad p).ι := by
  unfold Pres.pad
  split
  · exact ⟨()⟩
  · rename_i h
    exact not_isEmpty_iff.1 h

/-- Padding a presentation gives at most `max 1` its number of summands. -/
theorem Pres.pad_card (p : Pres T A) : Fintype.card (Pres.pad p).ι ≤ max 1 (Fintype.card p.ι) := by
  unfold Pres.pad
  split
  · exact (le_of_eq Fintype.card_unit).trans (le_max_left _ _)
  · exact le_max_right _ _

/-- Padding a presentation keeps the leaf bound of its summands. -/
theorem Pres.pad_leaves (p : Pres T A) {n : ℕ} (hn : 1 ≤ n) (h : ∀ i, wleaves (p.P i) ≤ n) :
    ∀ i, wleaves ((Pres.pad p).P i) ≤ n := by
  unfold Pres.pad
  by_cases h' : IsEmpty p.ι
  · rw [dite_eq_left_of_eq_true (eq_true h')]
    intro _
    exact hn
  · rw [dite_eq_right_of_eq_false (eq_false h')]
    exact h

end Pad

/-- **A presentation with a summand from a row of words of at most `n + 1` letters** (`RowIso.exists_pres_words`
followed by `Pres.pad`): at most `max 1 (Σ_P dim Hom(A, P))` summands over these words, of at most `n + 2` leaves. -/
theorem RowIso.exists_pres_words_pad {K : Type*} [Category K] [MonoidalCategory K] [Preadditive K] [Linear ℂ K]
    [MonoidalPreadditive K] [MonoidalLinear ℂ K] {dK : MonoidalDagger K} {τ : Type} [Fintype τ] [DecidableEq τ]
    {L : τ → K} (T : WordCat L dK) {A : K} [∀ P : Word τ, FiniteDimensional ℂ (A ⟶ real L P)] {n : ℕ}
    (hT : ∀ P ∈ listWords (τ := τ) (n + 1), ∀ Q ∈ listWords (τ := τ) (n + 1), ∀ g : real L P ⟶ real L Q,
      g ∈ T.S P Q)
    {ls : List (List τ)} (hls : ∀ l ∈ ls, l.length ≤ n + 1) (h : RowIso dK A (fun l => real L (listW l)) ls) :
    ∃ p : Pres T A, Fintype.card p.ι ≤ max 1 (∑ P ∈ listWords (τ := τ) (n + 1), Module.finrank ℂ (A ⟶ real L P)) ∧
      (∀ i, wleaves (p.P i) ≤ n + 2) ∧ Nonempty p.ι := by
  obtain ⟨p, hc, hl⟩ := RowIso.exists_pres_words T hT hls h
  exact ⟨Pres.pad p, (Pres.pad_card p).trans (max_le_max le_rfl hc), Pres.pad_leaves p (by omega) hl,
    Pres.pad_nonempty p⟩

end SymPlGH.Decision.Loops.Cut
