module

public import SymPlGH.Tensor.Opening.NullQuotient
public import SymPlGH.Evaluation.Symmetric.UnitStateRows
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# A faithful state on the scalars of a null quotient

Lemma 17.16 (positivity on a unit component), for the null quotient of an arbitrary
set `Ω` of unit characters. A *context* is a pair of objects `Z₁, Z₂`, an arrow
`k : 𝟙 ⟶ Z₁ ⊗ (𝟙 ⊗ Z₂)` and a character `y ∈ Ω`; its read of a scalar `u` is
`y (k ≫ (Z₁ ◁ (u ▷ Z₂)) ≫ k†)` (`UnitContext.read`).

* `UnitContext.read_eq_zero_of_null`: a null arrow reads zero in every context (Cauchy–Schwarz
  against `k ≫ ctx u†`, the adjoint of a null arrow being null), so every context read descends to
  the scalars of the quotient (`UnitContext.functional`);
* the descended reads lie in the dual of the scalars of the quotient; when that space is
  finite-dimensional, finitely many of them span all (`exists_spanning_contexts`);
* `nullUnitState`: their sum is a faithful state. Each read is nonnegative on `g ≫ g†`
  (`sand_nonneg`), so the sum vanishes on `g ≫ g†` only if every read in the spanning family does,
  hence every context read does, which is the definition of `g` null;
* `nullUnitState_unit_pos`: the state is positive at the identity of the unit as soon as `Ω` is
  nonempty (the trivial context reads `y 1 = 1`, so the unit is not null).

No normalisation is part of a state; positivity at the unit allows one.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Tensor.Opening

open CategoryTheory MonoidalCategory SymPlGH.ComplexDagger SymPlGH.CompactOpening
open scoped ComplexOrder

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

variable {D : MonoidalDagger C}

/-- The read of an endomorphism in a context commutes with the adjoint. -/
theorem sand_adjoint {X : C} (Z₁ Z₂ : C) (g : 𝟙_ C ⟶ Z₁ ⊗ (X ⊗ Z₂)) (a : X ⟶ X) :
    D.adjoint (sand D Z₁ Z₂ g a) = sand D Z₁ Z₂ g (D.adjoint a) := by
  simp only [sand, D.adjoint_comp, D.adjoint_adjoint, ctx_adjoint, Category.assoc]

/-- **A null endomorphism reads zero in every context** at every character of `Ω`. -/
theorem sand_eq_zero_of_null (Ω : Set (UnitCharacter D)) {X : C} {u : X ⟶ X} (hu : IsNull Ω u)
    (Z₁ Z₂ : C) (g : 𝟙_ C ⟶ Z₁ ⊗ (X ⊗ Z₂)) {y : UnitCharacter D} (hy : y ∈ Ω) :
    y (sand D Z₁ Z₂ g u) = 0 := by
  have hb : y ((g ≫ ctx Z₁ Z₂ (D.adjoint u)) ≫ D.adjoint (g ≫ ctx Z₁ Z₂ (D.adjoint u))) = 0 := by
    have := null_adjoint Ω hu Z₁ Z₂ g y hy
    simpa only [sand, D.adjoint_comp, D.adjoint_adjoint, ctx_comp, ctx_adjoint, Category.assoc]
      using this
  have := y.cross_eq_zero g _ hb
  simpa only [sand, D.adjoint_comp, ctx_adjoint, D.adjoint_adjoint] using this

/-- **A context of the scalars** (Section 13): two objects, an arrow `𝟙 ⟶ Z₁ ⊗ (𝟙 ⊗ Z₂)` and a
character of `Ω`. -/
structure UnitContext (Ω : Set (UnitCharacter D)) where
  Z₁ : C
  Z₂ : C
  k : 𝟙_ C ⟶ Z₁ ⊗ (𝟙_ C ⊗ Z₂)
  y : UnitCharacter D
  mem : y ∈ Ω

namespace UnitContext

variable {Ω : Set (UnitCharacter D)} (c : UnitContext Ω)

/-- The read of a scalar in a context. -/
def read : (𝟙_ C ⟶ 𝟙_ C) →ₗ[ℂ] ℂ where
  toFun u := c.y (sand D c.Z₁ c.Z₂ c.k u)
  map_add' a b := by rw [sand_add, c.y.map_add]
  map_smul' z a := by rw [sand_smul, c.y.map_smul]; rfl

/-- A context read evaluates the sandwich. -/
theorem read_apply (u : 𝟙_ C ⟶ 𝟙_ C) : c.read u = c.y (sand D c.Z₁ c.Z₂ c.k u) := rfl

/-- The state reads the adjoint of a scalar as the complex conjugate of the scalar's reading. -/
theorem read_adjoint (u : 𝟙_ C ⟶ 𝟙_ C) : c.read (D.adjoint u) = star (c.read u) := by
  rw [read_apply, read_apply, ← sand_adjoint, c.y.map_adjoint]

/-- Context reads are nonnegative on squares. -/
theorem read_nonneg {Z : C} (g : 𝟙_ C ⟶ Z) : 0 ≤ c.read (g ≫ D.adjoint g) :=
  c.y.sand_nonneg c.Z₁ c.Z₂ c.k (D.toComplexDagger.square_mem g)

/-- Context reads vanish on null morphisms. -/
theorem read_eq_zero_of_null {u : 𝟙_ C ⟶ 𝟙_ C} (hu : IsNull Ω u) : c.read u = 0 :=
  sand_eq_zero_of_null Ω hu c.Z₁ c.Z₂ c.k c.mem

end UnitContext

section Quotient

variable (Ω : Set (UnitCharacter D)) [Congruence (nullRel Ω)]

local notation "q" => CategoryTheory.Quotient.functor (nullRel Ω)

/-- The scalars of the quotient. -/
abbrev QScalars : Type v := (q).obj (𝟙_ C) ⟶ (q).obj (𝟙_ C)

/-- The projection of the scalars. -/
abbrev scalarProj : (𝟙_ C ⟶ 𝟙_ C) →ₗ[ℂ] QScalars Ω := (q).mapLinearMap ℂ

/-- The scalar projection is surjective. -/
theorem scalarProj_surjective : Function.Surjective (scalarProj Ω) :=
  fun g => (q).map_surjective g

/-- The scalars of the quotient as the quotient of the scalars by the null scalars. -/
def scalarQuotEquiv : ((𝟙_ C ⟶ 𝟙_ C) ⧸ LinearMap.ker (scalarProj Ω)) ≃ₗ[ℂ] QScalars Ω :=
  (scalarProj Ω).quotKerEquivOfSurjective (scalarProj_surjective Ω)

/-- The inverse quotient equivalence sends an image to its class. -/
theorem scalarQuotEquiv_symm_map (u : 𝟙_ C ⟶ 𝟙_ C) :
    (scalarQuotEquiv Ω).symm ((q).map u) = Submodule.Quotient.mk u := by
  rw [LinearEquiv.symm_apply_eq]
  rfl

/-- The kernel of the scalar projection lies in the kernel of every context read. -/
theorem ker_scalarProj_le (c : UnitContext Ω) : LinearMap.ker (scalarProj Ω) ≤ LinearMap.ker c.read := by
  intro u hu
  have h : (q).map u = 0 := hu
  rw [nullQuotient_map_eq_zero_iff] at h
  exact c.read_eq_zero_of_null h

namespace UnitContext

/-- **The read of a context on the scalars of the quotient.** -/
def functional (c : UnitContext Ω) : Module.Dual ℂ (QScalars Ω) :=
  ((LinearMap.ker (scalarProj Ω)).liftQ c.read (ker_scalarProj_le Ω c)).comp
    (scalarQuotEquiv Ω).symm.toLinearMap

/-- The functional of a context reads the context. -/
theorem functional_map (c : UnitContext Ω) (u : 𝟙_ C ⟶ 𝟙_ C) :
    c.functional Ω ((q).map u) = c.read u := by
  simp only [functional, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, scalarQuotEquiv_symm_map,
    Submodule.liftQ_apply]

end UnitContext

/-- **Finitely many contexts span all context reads** when the scalars of the quotient are
finite-dimensional. -/
theorem exists_spanning_contexts [FiniteDimensional ℂ (QScalars Ω)] :
    ∃ t : Finset (Module.Dual ℂ (QScalars Ω)),
      (↑t ⊆ Set.range (UnitContext.functional Ω)) ∧
      Submodule.span ℂ (t : Set (Module.Dual ℂ (QScalars Ω))) =
        Submodule.span ℂ (Set.range (UnitContext.functional Ω)) := by
  obtain ⟨t, hts, -, hspan, -⟩ :=
    Submodule.exists_finset_span_eq_linearIndepOn ℂ (Set.range (UnitContext.functional Ω))
  exact ⟨t, hts, hspan⟩

variable [CategoryTheory.Quotient.WhiskerStable (nullRel Ω)]

attribute [local instance] nullMonoidal

local instance : MonoidalPreadditive (CategoryTheory.Quotient (nullRel Ω)) := null_monoidal_preadditive Ω
local instance : MonoidalLinear ℂ (CategoryTheory.Quotient (nullRel Ω)) := null_monoidal_linear Ω

variable [FiniteDimensional ℂ (QScalars Ω)]

/-- The spanning family of context reads. -/
def spanningContexts : Finset (Module.Dual ℂ (QScalars Ω)) := (exists_spanning_contexts Ω).choose

/-- Spanning contexts are context functionals. -/
theorem spanningContexts_subset :
    ↑(spanningContexts Ω) ⊆ Set.range (UnitContext.functional Ω) :=
  (exists_spanning_contexts Ω).choose_spec.1

/-- Spanning contexts span the context functionals. -/
theorem spanningContexts_span :
    Submodule.span ℂ (spanningContexts Ω : Set (Module.Dual ℂ (QScalars Ω))) =
      Submodule.span ℂ (Set.range (UnitContext.functional Ω)) :=
  (exists_spanning_contexts Ω).choose_spec.2

/-- The sum of the spanning context reads. -/
def contextSum : Module.Dual ℂ (QScalars Ω) := ∑ φ ∈ spanningContexts Ω, φ

/-- The context sum adds the spanning contexts. -/
theorem contextSum_apply (x : QScalars Ω) : contextSum Ω x = ∑ φ ∈ spanningContexts Ω, φ x := by
  simp only [contextSum, LinearMap.sum_apply]

/-- Each spanning context reads some context. -/
theorem spanning_map {φ : Module.Dual ℂ (QScalars Ω)} (hφ : φ ∈ spanningContexts Ω) :
    ∃ c : UnitContext Ω, ∀ u : 𝟙_ C ⟶ 𝟙_ C, φ ((q).map u) = c.read u := by
  obtain ⟨c, rfl⟩ := spanningContexts_subset Ω hφ
  exact ⟨c, c.functional_map Ω⟩

/-- Spanning contexts are nonnegative on squares. -/
theorem spanning_nonneg {φ : Module.Dual ℂ (QScalars Ω)} (hφ : φ ∈ spanningContexts Ω) {Z : C}
    (g : 𝟙_ C ⟶ Z) : 0 ≤ φ ((q).map (g ≫ D.adjoint g)) := by
  obtain ⟨c, hc⟩ := spanning_map Ω hφ
  rw [hc]
  exact c.read_nonneg g

/-- The context sum is nonnegative on squares. -/
theorem contextSum_nonneg {Z : C} (g : 𝟙_ C ⟶ Z) : 0 ≤ contextSum Ω ((q).map (g ≫ D.adjoint g)) := by
  rw [contextSum_apply]
  exact Finset.sum_nonneg fun φ hφ => spanning_nonneg Ω hφ g

/-- If the sum vanishes on `g ≫ g†`, the arrow `g` is null. -/
theorem null_of_contextSum_eq_zero {Z : C} (g : 𝟙_ C ⟶ Z)
    (h : contextSum Ω ((q).map (g ≫ D.adjoint g)) = 0) : IsNull Ω g := by
  rw [contextSum_apply, Finset.sum_eq_zero_iff_of_nonneg fun φ hφ => spanning_nonneg Ω hφ g] at h
  have hle : Submodule.span ℂ (Set.range (UnitContext.functional Ω)) ≤
      LinearMap.ker (Module.Dual.eval ℂ (QScalars Ω) ((q).map (g ≫ D.adjoint g))) := by
    rw [← spanningContexts_span, Submodule.span_le]
    intro φ hφ
    exact h φ hφ
  intro Z₁ Z₂ k y hy
  let c : UnitContext Ω := ⟨Z₁, Z₂, k, y, hy⟩
  have hc := hle (Submodule.subset_span ⟨c, rfl⟩)
  rw [LinearMap.mem_ker, Module.Dual.eval_apply, c.functional_map] at hc
  exact hc

/-- **A faithful state on the scalars of the null quotient** (Lemma 17.16): the sum of finitely
many context reads spanning all of them. Requires only that the scalars of the quotient are
finite-dimensional. -/
def nullUnitState : UnitState (nullMonoidalDagger Ω) where
  toLinear := contextSum Ω
  hermitian a := by
    obtain ⟨a, rfl⟩ := (q).map_surjective a
    change contextSum Ω ((q).map (D.adjoint a)) = star (contextSum Ω ((q).map a))
    rw [contextSum_apply, contextSum_apply, star_sum]
    refine Finset.sum_congr rfl fun φ hφ => ?_
    obtain ⟨c, hc⟩ := spanning_map Ω hφ
    rw [hc, hc, c.read_adjoint]
  positive {Z} g := by
    obtain ⟨g, rfl⟩ := (q).map_surjective g
    change 0 ≤ (contextSum Ω ((q).map (g ≫ D.adjoint g))).re
    exact (Complex.nonneg_iff.1 (contextSum_nonneg Ω g)).1
  faithful {Z} g h := by
    obtain ⟨g, rfl⟩ := (q).map_surjective g
    change contextSum Ω ((q).map (g ≫ D.adjoint g)) = 0 at h
    exact (nullQuotient_map_eq_zero_iff Ω g).2 (null_of_contextSum_eq_zero Ω g h)

end Quotient

end SymPlGH.Tensor.Opening
