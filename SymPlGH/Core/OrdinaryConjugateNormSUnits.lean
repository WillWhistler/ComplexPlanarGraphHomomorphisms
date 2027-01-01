module

public import SymPlGH.Core.Finite.FinitePlaceSUnitGroup

/-!
# S-units from conjugate norm factors

If each value and its conjugate are integral away from a fixed finite
set of places, a finitely generated group of their products bounds the
valuation support of the values themselves.
-/

@[expose] public section

namespace SymPlGH.UnitEquation

open IsDedekindDomain
open scoped NumberField

/-- Enlarge the original set of places by the supports of generators
of the norm group. At any remaining place, the two integral valuations
multiply to one, so the first valuation is one. -/
theorem exists_finite_sUnitGroup_of_conjugateProducts
    (K : Type*) [Field K] [NumberField K]
    (conjugate : K →+* K) (values : Set K)
    (original : Set (HeightOneSpectrum (𝓞 K))) (horiginal : original.Finite)
    (integralOutside : ∀ z ∈ values, ∀ v ∉ original,
      v.valuation K z ≤ 1 ∧ v.valuation K (conjugate z) ≤ 1)
    (normGroup : Subgroup Kˣ) (hnormGroup : normGroup.FG)
    (normMembership : ∀ u : Kˣ, (u : K) ∈ values →
      u * Units.map conjugate.toMonoidHom u ∈ normGroup) :
    ∃ S : Set (HeightOneSpectrum (𝓞 K)), original ⊆ S ∧ S.Finite ∧
      (S.unit K).FG ∧ ∀ u : Kˣ, (u : K) ∈ values → u ∈ S.unit K := by
  obtain ⟨support, hsupport, hnormInUnits⟩ :=
    fg_numberField_subgroup_le_finite_sUnits K normGroup hnormGroup
  let S := original ∪ support
  have hS : S.Finite := horiginal.union hsupport
  refine ⟨S, Set.subset_union_left, hS, numberField_sUnit_subgroup_fg K S hS, ?_⟩
  intro u hu v hv
  have hOriginal : v ∉ original := fun hv' => hv (Or.inl hv')
  have hSupport : v ∉ support := fun hv' => hv (Or.inr hv')
  obtain ⟨hval, hconjugate⟩ := integralOutside (u : K) hu v hOriginal
  apply eq_one_of_one_le_mul_left hval hconjugate
  have hnorm := hnormInUnits (normMembership u hu) v hSupport
  change v.valuation K ((u : K) * conjugate (u : K)) = 1 at hnorm
  rw [map_mul] at hnorm
  exact hnorm.ge

end SymPlGH.UnitEquation
