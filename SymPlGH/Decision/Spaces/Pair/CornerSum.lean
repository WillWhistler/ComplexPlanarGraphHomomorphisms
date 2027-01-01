module

public import SymPlGH.Decision.Spaces.Pair.SymAlphabet
public import SymPlGH.Decision.Spaces.Pair.CornerSums

/-!
# The sum of the corner units of a separated family and the flattened alphabets of the corners

Section 44 (the unit may split, with a chosen `o` in each component; the sum of the chosen corner
units is used; in the absence of letters between groups the checks separate by group; minimal unit projections are
joined when there is a nonzero object between them) and Lemma 43.6 (`T, L, D` are used in the proof of the pair
criterion, reassembled over the components).

A finite family `o` of unit projections is **separated** (`CornerSep`) when no object has a nonzero part `o_κ X o_λ`
between two distinct units of the family. Then the units are pairwise orthogonal (`CornerSep.orth`). For pairwise
orthogonal unit projections their sum `oSum o = Σ_κ o_κ` is a unit projection (`unitProj_oSum`) and a range absorbed
by one `o_κ` is a symmetric range of the sum (`symRange_oSum_of_absorbs`); for a separated family a symmetric range of
the sum is a symmetric range of every `o_κ` (`symRange_of_oSum`). A range of the corner of `o_κ` is flattened into the
symmetric ranges of the sum (`flatS`), and the symmetric ranges of any unit endomorphism have the orthogonal sums of
the category (`sym_has_orth_sums`).

Given a pair setup of the corner of every `o_κ` over the same central letters and chains, the **letters and the
restricted remainders of the sum** (`sumLetter`, `sumRem`) are the orthogonal sums over the corners (enumerated by
`cornerEnum`) of the flattened letters `D`, `D̄` and of the flattened restricted remainders `L^ε ⊗ o_κ P_S o_κ` of the
corners (`cornerSumObj`, with its decomposition `cornerSumDecomp`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Tensor.Symmetry

universe u v

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-! ### Separated families and the sum of their units -/

section Family

variable {ι : Type} (o : ι → (𝟙_ C ⟶ 𝟙_ C))

/-- **The sum of the units of a finite family**, `Σ_κ o_κ`. -/
def oSum [Fintype ι] : 𝟙_ C ⟶ 𝟙_ C := ∑ κ, o κ

/-- **A separated family of unit endomorphisms** (Section 44): for two distinct indices no object has a nonzero part
`o_κ X o_λ` between the two units. -/
def CornerSep : Prop := ∀ κ κ' : ι, κ ≠ κ' → ∀ X : C, lact (o κ) X ≫ ract (o κ') X = 0

variable {o}

/-- **The units of a separated family are pairwise orthogonal**: the part of the unit between them is
`o_κ o_λ`. -/
theorem CornerSep.orth (h : CornerSep o) {κ κ' : ι} (hne : κ ≠ κ') : o κ ≫ o κ' = 0 := by
  have e := h κ κ' hne (𝟙_ C)
  rwa [lact_unit, ract_unit] at e

/-- **The sum of pairwise orthogonal unit projections is a unit projection.** -/
theorem unitProj_oSum [Fintype ι] (ho : ∀ κ, UnitProj d (o κ)) (h : ∀ κ κ', κ ≠ κ' → o κ ≫ o κ' = 0) :
    UnitProj d (oSum o) where
  idem := by
    classical
    simp only [oSum, Preadditive.sum_comp, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [Finset.sum_eq_single κ]
    · exact (ho κ).idem
    · intro κ' _ hne; exact h _ _ hne
    · intro hκ; exact absurd (Finset.mem_univ κ) hκ
  sa := by
    simp only [oSum, map_sum]
    exact Finset.sum_congr rfl fun κ _ => (ho κ).sa

/-- The sum of the units of a separated family of unit projections, as an instance. -/
instance oSum.fact [Fintype ι] [hι : ∀ κ, Fact (UnitProj d (o κ))] [h : Fact (CornerSep o)] :
    Fact (UnitProj d (oSum o)) :=
  ⟨unitProj_oSum (fun κ => (hι κ).out) fun _ _ hne => h.out.orth hne⟩

end Family

/-! ### The actions of the units on ranges -/

section Actions

variable (d)

/-- The unit projection map is additive. -/
theorem unitK_add (f g : 𝟙_ C ⟶ 𝟙_ C) : unitK d (f + g) = unitK d f + unitK d g := rfl

/-- The unit projection map sends zero to zero. -/
theorem unitK_zero : unitK d (0 : 𝟙_ C ⟶ 𝟙_ C) = 0 := rfl

/-- The unit projection map preserves composition. -/
theorem unitK_comp (f g : 𝟙_ C ⟶ 𝟙_ C) : unitK d f ≫ unitK d g = unitK d (f ≫ g) := rfl

/-- The unit projection map commutes with finite sums. -/
theorem unitK_sum {ι : Type} (s : Finset ι) (f : ι → (𝟙_ C ⟶ 𝟙_ C)) :
    unitK d (∑ κ ∈ s, f κ) = ∑ κ ∈ s, unitK d (f κ) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, unitK_add, ih]

variable {d}

/-- The left action is additive in the unit endomorphism. -/
theorem lact_add {K : Type*} [Category K] [MonoidalCategory K] [Preadditive K] [MonoidalPreadditive K]
    (f g : 𝟙_ K ⟶ 𝟙_ K) (X : K) : lact (f + g) X = lact f X + lact g X := by
  simp only [lact, MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp, Preadditive.comp_add]

/-- The right action is additive in the unit endomorphism. -/
theorem ract_add {K : Type*} [Category K] [MonoidalCategory K] [Preadditive K] [MonoidalPreadditive K]
    (f g : 𝟙_ K ⟶ 𝟙_ K) (X : K) : ract (f + g) X = ract f X + ract g X := by
  simp only [ract, MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp, Preadditive.comp_add]

/-- The zero unit endomorphism acts as zero on the left. -/
theorem lact_zero {K : Type*} [Category K] [MonoidalCategory K] [Preadditive K] [MonoidalPreadditive K]
    (X : K) : lact (0 : 𝟙_ K ⟶ 𝟙_ K) X = 0 := by
  simp only [lact, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp, Limits.comp_zero]

/-- The zero unit endomorphism acts as zero on the right. -/
theorem ract_zero {K : Type*} [Category K] [MonoidalCategory K] [Preadditive K] [MonoidalPreadditive K]
    (X : K) : ract (0 : 𝟙_ K ⟶ 𝟙_ K) X = 0 := by
  simp only [ract, MonoidalPreadditive.whiskerLeft_zero, Limits.zero_comp, Limits.comp_zero]

/-- The left action commutes with finite sums of unit endomorphisms. -/
theorem lact_sum {K : Type*} [Category K] [MonoidalCategory K] [Preadditive K] [MonoidalPreadditive K]
    {ι : Type} (s : Finset ι) (f : ι → (𝟙_ K ⟶ 𝟙_ K)) (X : K) :
    lact (∑ κ ∈ s, f κ) X = ∑ κ ∈ s, lact (f κ) X := by
  classical
  induction s using Finset.induction_on with
  | empty => exact lact_zero X
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, lact_add, ih]

/-- The right action commutes with finite sums of unit endomorphisms. -/
theorem ract_sum {K : Type*} [Category K] [MonoidalCategory K] [Preadditive K] [MonoidalPreadditive K]
    {ι : Type} (s : Finset ι) (f : ι → (𝟙_ K ⟶ 𝟙_ K)) (X : K) :
    ract (∑ κ ∈ s, f κ) X = ∑ κ ∈ s, ract (f κ) X := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ract_zero X
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ract_add, ih]

/-- The left action of a unit endomorphism on a range is its action on the object followed by the projection. -/
theorem lact_unitK_f (o : 𝟙_ C ⟶ 𝟙_ C) (X : TargetRanges d) :
    (lact (unitK d o) X).hom.f = lact o X.obj.X ≫ X.obj.p := by
  have hp : X.obj.p ≫ X.obj.p = X.obj.p := X.obj.idem
  change (X.obj.p ≫ (λ_ X.obj.X).inv) ≫ (o ⊗ₘ X.obj.p) ≫ ((𝟙 _ ⊗ₘ X.obj.p) ≫ (λ_ X.obj.X).hom) = _
  rw [← Category.assoc (o ⊗ₘ X.obj.p), tensorHom_comp_tensorHom, Category.comp_id, hp, tensorHom_leftUnitor_eq,
    Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc, ← lact_natural, Category.assoc, hp]

/-- The right action of a unit endomorphism on a range is its action on the object followed by the projection. -/
theorem ract_unitK_f (o : 𝟙_ C ⟶ 𝟙_ C) (X : TargetRanges d) :
    (ract (unitK d o) X).hom.f = ract o X.obj.X ≫ X.obj.p := by
  have hp : X.obj.p ≫ X.obj.p = X.obj.p := X.obj.idem
  change (X.obj.p ≫ (ρ_ X.obj.X).inv) ≫ (X.obj.p ⊗ₘ o) ≫ ((X.obj.p ⊗ₘ 𝟙 _) ≫ (ρ_ X.obj.X).hom) = _
  rw [← Category.assoc (X.obj.p ⊗ₘ o), tensorHom_comp_tensorHom, Category.comp_id, hp, tensorHom_rightUnitor_eq,
    Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc, ← ract_natural, Category.assoc, hp]

end Actions

/-! ### Ranges of the corners and symmetric ranges of the sum -/

section Ranges

variable {ι : Type} {o : ι → (𝟙_ C ⟶ 𝟙_ C)} [hι : ∀ κ, Fact (UnitProj d (o κ))]

/-- A separated family is separated on every range: `o_κ X o_λ = 0` for `κ ≠ λ`. -/
theorem CornerSep.ranges (h : CornerSep o) {κ κ' : ι} (hne : κ ≠ κ') (X : TargetRanges d) :
    lact (unitK d (o κ)) X ≫ ract (unitK d (o κ')) X = 0 := by
  apply DaggerKaroubi.underlying_injective
  change (lact (unitK d (o κ)) X).hom.f ≫ (ract (unitK d (o κ')) X).hom.f = 0
  rw [lact_unitK_f, ract_unitK_f, Category.assoc, ← Category.assoc X.obj.p, ← ract_natural, Category.assoc,
    ← Category.assoc (lact _ _), h κ κ' hne X.obj.X, Limits.zero_comp]

/-- **A range absorbed by one of pairwise orthogonal unit projections is a symmetric range of their sum**: both
actions of the sum are the identity. -/
theorem symRange_oSum_of_absorbs [Fintype ι] (h : ∀ κ κ', κ ≠ κ' → o κ ≫ o κ' = 0) (κ : ι) {X : TargetRanges d}
    (hX : Absorbs d (o κ) X) : SymRange d (oSum o) X := by
  classical
  have hl : lact (unitK d (oSum o)) X = 𝟙 X := by
    rw [oSum, unitK_sum, lact_sum, Finset.sum_eq_single κ]
    · exact lact_absorbs hX
    · intro κ' _ hne
      rw [← Category.comp_id (lact (unitK d (o κ')) X), ← lact_absorbs hX, lact_comp, unitK_comp,
        h _ _ hne, unitK_zero, lact_zero]
    · intro hκ; exact absurd (Finset.mem_univ κ) hκ
  have hr : ract (unitK d (oSum o)) X = 𝟙 X := by
    rw [oSum, unitK_sum, ract_sum, Finset.sum_eq_single κ]
    · exact ract_absorbs hX
    · intro κ' _ hne
      rw [← Category.comp_id (ract (unitK d (o κ')) X), ← ract_absorbs hX, ract_comp, unitK_comp,
        h _ _ hne, unitK_zero, ract_zero]
    · intro hκ; exact absurd (Finset.mem_univ κ) hκ
  exact hl.trans hr.symm

/-- **A symmetric range of the sum is a symmetric range of every unit of a separated family**: the left and the
right action of `o_κ` both equal their product. -/
theorem symRange_of_oSum [Fintype ι] (h : CornerSep o) (κ : ι) {X : TargetRanges d}
    (hX : SymRange d (oSum o) X) : SymRange d (o κ) X := by
  classical
  have hs : ∑ κ', lact (unitK d (o κ')) X = ∑ κ', ract (unitK d (o κ')) X := by
    have e : lact (unitK d (oSum o)) X = ract (unitK d (oSum o)) X := hX
    rwa [oSum, unitK_sum, lact_sum, ract_sum] at e
  -- `o_κ` from the left against the sum of the right actions
  have hl : lact (unitK d (o κ)) X ≫ ∑ κ', ract (unitK d (o κ')) X =
      lact (unitK d (o κ)) X ≫ ract (unitK d (o κ)) X := by
    rw [Preadditive.comp_sum, Finset.sum_eq_single κ]
    · intro κ' _ hne; exact h.ranges (Ne.symm hne) X
    · intro hκ; exact absurd (Finset.mem_univ κ) hκ
  have hl' : lact (unitK d (o κ)) X ≫ ∑ κ', lact (unitK d (o κ')) X = lact (unitK d (o κ)) X := by
    rw [Preadditive.comp_sum, Finset.sum_eq_single κ]
    · exact lact_idem X
    · intro κ' _ hne
      rw [lact_comp, unitK_comp, h.orth (Ne.symm hne), unitK_zero, lact_zero]
    · intro hκ; exact absurd (Finset.mem_univ κ) hκ
  -- `o_κ` from the right against the sum of the left actions
  have hr : ract (unitK d (o κ)) X ≫ ∑ κ', lact (unitK d (o κ')) X =
      lact (unitK d (o κ)) X ≫ ract (unitK d (o κ)) X := by
    rw [Preadditive.comp_sum, Finset.sum_eq_single κ]
    · exact (lact_ract _ X).symm
    · intro κ' _ hne
      rw [← lact_natural]; exact h.ranges hne X
    · intro hκ; exact absurd (Finset.mem_univ κ) hκ
  have hr' : ract (unitK d (o κ)) X ≫ ∑ κ', ract (unitK d (o κ')) X = ract (unitK d (o κ)) X := by
    rw [Preadditive.comp_sum, Finset.sum_eq_single κ]
    · exact ract_idem X
    · intro κ' _ hne
      rw [ract_comp, unitK_comp, h.orth (Ne.symm hne), unitK_zero, ract_zero]
    · intro hκ; exact absurd (Finset.mem_univ κ) hκ
  change lact (unitK d (o κ)) X = ract (unitK d (o κ)) X
  rw [← hl', hs, hl, ← hr, hs, hr']

variable (o)

/-- **A corner object of `o_κ` as a symmetric range of the sum.** -/
abbrev cornerS [Fintype ι] (h : CornerSep o) (κ : ι) (X : Corner d (o κ)) : SymRanges d (oSum o) :=
  ⟨X.obj, symRange_oSum_of_absorbs (fun _ _ hne => h.orth hne) κ X.property⟩

/-- **The flattening of a range of the corner of `o_κ` into the symmetric ranges of the sum**: its idempotent on its
corner object. -/
abbrev flatS [Fintype ι] (h : CornerSep o) (κ : ι) (Y : TargetRanges (Corner.dagger (d := d) (o := o κ))) :
    TargetRanges (symDagger d (oSum o)) :=
  ⟨⟨cornerS o h κ Y.obj.X, ObjectProperty.homMk Y.obj.p.hom,
      ObjectProperty.hom_ext _ (congrArg (fun f => f.hom) Y.obj.idem)⟩,
    ObjectProperty.hom_ext _ (congrArg (fun f => f.hom)
      (show (Corner.dagger (d := d) (o := o κ)).adjoint Y.obj.p = Y.obj.p from Y.property))⟩

end Ranges

/-! ### Orthogonal sums of symmetric ranges -/

section Sums

/-- **The sum of symmetric ranges is symmetric**: the actions commute with the inclusions of the summands. -/
theorem symRange_sumObj (e : 𝟙_ C ⟶ 𝟙_ C) {n : ℕ} {B : Fin n → TargetRanges d} {X : C}
    (O : OrthDecomp d X n (fun j => (B j).obj.X)) (hB : ∀ j, SymRange d e (B j)) : SymRange d e (sumObj O) := by
  change lact (unitK d e) (sumObj O) = ract (unitK d e) (sumObj O)
  refine (rangeDecomp (B := B) O).ext_left fun j => ?_
  rw [← lact_natural, ← ract_natural]
  exact congrArg (· ≫ _) (hB j)

/-- The underlying map of a finite sum of maps of symmetric ranges is the sum of the underlying
    maps. -/
theorem symHom_sum {e : 𝟙_ C ⟶ 𝟙_ C} {X Y : SymRanges d e} {κ : Type*} (s : Finset κ) (f : κ → (X ⟶ Y)) :
    (∑ i ∈ s, f i).hom = ∑ i ∈ s, (f i).hom := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl

/-- **The symmetric ranges of a unit endomorphism have orthogonal sums** when the category has. -/
theorem sym_has_orth_sums (sums : HasOrthSums d) (e : 𝟙_ C ⟶ 𝟙_ C) : HasOrthSums (symDagger d e) := by
  intro n B
  obtain ⟨X, ⟨O⟩⟩ := sums n (fun j => (B j).obj.obj.X)
  let R := rangeDecomp (B := fun j => (B j).obj) O
  refine ⟨⟨sumObj O, symRange_sumObj e O fun j => (B j).property⟩,
    ⟨⟨fun j => ObjectProperty.homMk (R.ι j), fun j => ?_, fun j k hjk => ?_, ?_⟩⟩⟩
  · exact ObjectProperty.hom_ext _ (R.iso j)
  · exact ObjectProperty.hom_ext _ (R.orth j k hjk)
  · apply ObjectProperty.hom_ext
    rw [symHom_sum]
    exact R.total

end Sums

/-! ### The alphabet of the sum -/

section Alphabet

variable {ι : Type} [Fintype ι]

variable (ι) in
/-- **The enumeration of the corners** of a finite family. -/
def cornerEnum : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm

variable (o : ι → (𝟙_ C ⟶ 𝟙_ C))

/-- **An orthogonal sum over the corners** of ranges of the symmetric ranges of the sum. -/
def cornerSumObj (sums : HasOrthSums d) (A : ι → TargetRanges (symDagger d (oSum o))) :
    TargetRanges (symDagger d (oSum o)) :=
  (range_has_orth_sums (sym_has_orth_sums sums (oSum o)) _ (fun j => A (cornerEnum ι j))).choose

/-- The decomposition of an orthogonal sum over the corners into its summands. -/
def cornerSumDecomp (sums : HasOrthSums d) (A : ι → TargetRanges (symDagger d (oSum o))) :
    OrthDecomp (DaggerKaroubi.monoidalDagger (symDagger d (oSum o))) (cornerSumObj o sums A) _
      (fun j => A (cornerEnum ι j)) :=
  (range_has_orth_sums (sym_has_orth_sums sums (oSum o)) _ (fun j => A (cornerEnum ι j))).choose_spec.some

variable {o} [∀ κ, Fact (UnitProj d (o κ))]

/-- **The letters of the sum** (Lemma 43.6 and Section 44): `D` (at `true`) and `D̄` (at `false`)
are the orthogonal sums
over the corners of the flattened letters of the pair setups of the corners. -/
def sumLetter (h : CornerSep o) (sums : HasOrthSums d) {Λ : Type} {Zl : Λ → TargetRanges d}
    (U : ∀ κ, PairSetup (Corner.dagger (d := d) (o := o κ)) (fun l => cmp (o κ) (Zl l)))
    {Γ : Type} [Fintype Γ] (lt : Γ → Λ) (b : Bool) : TargetRanges (symDagger d (oSum o)) :=
  cornerSumObj o sums fun κ => flatS o h κ ((U κ).letter lt (corner_has_orth_sums sums) b)

/-- **The restricted remainders of the sum** (Lemma 43.6, Section 44 and Theorem 44.4): `R_{S,ε}` is
the orthogonal sum over
the corners of the flattened restricted remainders `L^ε ⊗ o_κ P_S o_κ` of the pair setups of the corners. -/
def sumRem (h : CornerSep o) (sums : HasOrthSums d) {Λ : Type} {Zl : Λ → TargetRanges d}
    (U : ∀ κ, PairSetup (Corner.dagger (d := d) (o := o κ)) (fun l => cmp (o κ) (Zl l)))
    {Γ : Type} [Fintype Γ] [LinearOrder Γ] (lt : Γ → Λ) (Pc : Γ → TargetRanges d) (x : Finset Γ × Bool) :
    TargetRanges (symDagger d (oSum o)) :=
  cornerSumObj o sums fun κ => flatS o h κ ((U κ).remObjO lt (corner_has_orth_sums sums) Pc x)

end Alphabet

end SymPlGH.Decision.Spaces.Pair
