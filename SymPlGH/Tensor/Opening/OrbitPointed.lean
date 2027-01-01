module

public import SymPlGH.Tensor.Opening.OrbitLabels

/-!
# The pointed orbit in the null quotient

Section 13. In the quotient of a category
with invertible labels by the null ideal of a finite label orbit `Ω`:

* the labels stay invertible (`nullLabels`, `PointCutLabels`);
* the unit algebra is `ℂ^Ω` (`nullUnitPointChart`), so each label splits into
  its point cuts;
* a nonzero arrow between point cuts of labels is an isomorphism of the cuts
  and spans their Hom corner (`null_cut_nonzero_arrow`): matching pieces have
  scalar Hom spaces. This is `UnitPointChart.cut_nonzero_arrow`
  with nondegeneracy from `nullQuotient_nondegenerate` and the star read from
  `nullUnitRead_adjoint`; the remaining groupoid, coherence and resolution
  results of `CompactOpeningPointCut*` files apply verbatim to
  this chart.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Tensor.Opening

open CategoryTheory MonoidalCategory SymPlGH.ComplexDagger SymPlGH.CompactOpening

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

variable {D : MonoidalDagger C} (Ω : Set (UnitCharacter D)) [Fintype Ω]
  [Congruence (nullRel Ω)] [CategoryTheory.Quotient.WhiskerStable (nullRel Ω)]

local notation "Q" => CategoryTheory.Quotient (nullRel Ω)
local notation "q" => CategoryTheory.Quotient.functor (nullRel Ω)

attribute [local instance] nullMonoidal

local instance : MonoidalPreadditive Q := null_monoidal_preadditive Ω
local instance : MonoidalLinear ℂ Q := null_monoidal_linear Ω

section FromAlgHom

open scoped ComplexOrder

attribute [local instance] MonoidalUnit.scalarCommRing MonoidalUnit.scalarAlgebra

variable (D)

/-- The characters produced by `unit_characters_separate` as unit characters. -/
def UnitCharacter.ofAlgHom (χ : End (𝟙_ C) →ₐ[ℂ] ℂ)
    (hadj : ∀ a, χ (End.of (D.adjoint a)) = star (χ (End.of a)))
    (hpos : ∀ a, a ∈ D.toComplexDagger.squares (𝟙_ C) → 0 ≤ χ (End.of a)) :
    UnitCharacter D where
  toFun a := χ (End.of a)
  map_add a b := _root_.map_add χ (End.of a) (End.of b)
  map_smul c a := by
    rw [show End.of (c • a) = c • End.of a from rfl, _root_.map_smul, smul_eq_mul]
  map_comp a b := by
    rw [show End.of (a ≫ b) = End.of b * End.of a from rfl, _root_.map_mul, mul_comm]
  map_id := _root_.map_one χ
  map_adjoint := hadj
  nonneg := hpos

end FromAlgHom

end SymPlGH.Tensor.Opening
