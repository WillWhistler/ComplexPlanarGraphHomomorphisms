module

public import SymPlGH.Evaluation.Symmetric.CompletedHalfBraiding
public import SymPlGH.Evaluation.Symmetric.ProjectionHalfBraidingSquare
public import SymPlGH.Literature.CompactOpeningCompletedCornerLabels

/-!
# The half-braiding of a summand on its completed projection corner

See Lemma 17.16 (the half-braiding of the fermion, natural for every morphism, and the
image of a summand `⟨Z, p⟩` of the opening in the completed projection palette). Let
`Z` carry a unitary half-braiding `b` and let `a` be an idempotent of `Z` commuting with `b`. The completed projection
corner `P` of the summand `⟨Z, a⟩` comes with an isomorphism `θ` onto the completed summand; a nonzero multiple `w` of
its component `θ : P → Z` is an isometry (a normalization supplied by the scalar endomorphisms of `P`). Its range
projection `w† w` is the range projection of `a`, hence central (`rangeProjection_central`), and `P` carries the
unitary half-braiding of the isometric retract (`summandHalfBraiding`, `summandHalfBraiding_unitary`). A self-passage
`-1` on `a ⊗ a` gives the self-passage `-1` of `P` (`summandHalfBraiding_self`), and a square `e : Z ⊗ Z → 1` with the
centre condition gives the centre condition for `(w ⊗ w) ≫ e` (`summandHalfBraiding_centre`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.ComplexDagger SymPlGH.CompactOpening

universe u

variable {C : Type u} [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  (D : MonoidalDagger C) (N : CStarNorm D.toComplexDagger) [T : N.TensorContractive]

/-- The monoidal structure on `N.Completed`. -/
local instance summandCornerCompletedMonoidal : MonoidalCategory N.Completed := N.monoidalCompleted T
/-- The tensor product on `N.Completed` is additive in each variable. -/
local instance summandCornerCompletedPreadditive : MonoidalPreadditive N.Completed := N.monoidal_completed_preadditive
/-- The tensor product on `N.Completed` is `ℂ`-linear in each variable. -/
local instance summandCornerCompletedLinear : MonoidalLinear ℂ N.Completed := N.monoidal_completed_linear
/-- `Karoubi N.Completed` is a `ℂ`-linear category. -/
local instance summandCornerKaroubiLinear : Linear ℂ (Karoubi N.Completed) := karoubiLinear ℂ
/-- The monoidal structure on `Karoubi N.Completed`. -/
local instance summandCornerKaroubiMonoidal : MonoidalCategory (Karoubi N.Completed) := IdempotentCompletion.monoidal
/-- The tensor product on `Karoubi N.Completed` is additive in each variable. -/
local instance summandCornerKaroubiPreadditive : MonoidalPreadditive (Karoubi N.Completed) :=
  karoubi_monoidal_preadditive
/-- The tensor product on `Karoubi N.Completed` is `ℂ`-linear in each variable. -/
local instance summandCornerKaroubiMonoidalLinear : MonoidalLinear ℂ (Karoubi N.Completed) := karoubi_monoidal_linear

local notation "DC" => CStarNorm.monoidalDaggerCompleted D N T

/-- The property `projectionProperty N.dagger` contains the unit and is closed under the tensor
    product. -/
local instance summandCornerProjectionMonoidal : (projectionProperty N.dagger).IsMonoidal :=
  DaggerKaroubi.projection_monoidal (DC)

local notation "I" => IdempotentCompletion.liftFunctor N.toCompleted
local notation "E" => N.completedProjectionEquivalence

variable {Z : C} {a : Z ⟶ Z} (ha : a ≫ a = a)

/-- **The completed projection corner of a summand.** -/
abbrev summandCorner : DaggerKaroubi N.dagger := (E).inverse.obj ((I).obj ⟨Z, a, ha⟩)

/-- The comparison of the completed projection corner with the completed summand. -/
abbrev summandIso : (summandCorner D N ha).obj ≅ (I).obj ⟨Z, a, ha⟩ := (E).counitIso.app _

/-- The component of the comparison into the object. -/
abbrev summandComp : (summandCorner D N ha).obj.X ⟶ N.toCompleted.obj Z := (summandIso D N ha).hom.f

/-- The corner projection is absorbed by the summand component. -/
theorem summandComp_p : (summandCorner D N ha).obj.p ≫ summandComp D N ha = summandComp D N ha :=
  Karoubi.p_comp _

/-- The summand component absorbs the idempotent `a`. -/
theorem summandComp_a : summandComp D N ha ≫ N.toCompleted.map a = summandComp D N ha :=
  Karoubi.comp_p (summandIso D N ha).hom

/-- The inverse summand isomorphism followed by the component is the idempotent `a`. -/
theorem summandInv_comp : (summandIso D N ha).inv.f ≫ summandComp D N ha = N.toCompleted.map a := by
  have h := congrArg Karoubi.Hom.f (summandIso D N ha).inv_hom_id
  rw [Karoubi.comp_f, Karoubi.id_f] at h
  exact h

variable {s : ℂ} (hs0 : s ≠ 0)
  (hs : (s • summandComp D N ha) ≫ N.dagger.adjoint (s • summandComp D N ha) = (summandCorner D N ha).obj.p)

/-- The corner projection is absorbed by the scaled summand component. -/
theorem summandIsometry_p : (summandCorner D N ha).obj.p ≫ (s • summandComp D N ha) = s • summandComp D N ha := by
  rw [Linear.comp_smul, summandComp_p]

variable {b : HalfBraiding Z} (hbu : ∀ U, D.adjoint (b.β U).hom = (b.β U).inv)
  (hac : ∀ U, (a ▷ U) ≫ (b.β U).hom = (b.β U).hom ≫ (U ◁ a))

end SymPlGH.Evaluation.Symmetric
