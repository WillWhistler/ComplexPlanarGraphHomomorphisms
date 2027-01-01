module

public import SymPlGH.Core.Finite.FiniteGeneratedSubgroupSUnits

/-!
# Finite generation of finite-place S-units

The valuation map at the places in `S` has kernel given by the
ordinary integral units. For a number field and finite `S`,
Dirichlet's unit theorem and finite generation of subgroups of
finite-rank free abelian groups give a finitely generated S-unit
group.
-/

@[expose] public section

namespace SymPlGH.UnitEquation

open IsDedekindDomain
open scoped NumberField

section Dedekind

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  (S : Set (HeightOneSpectrum R))

/-- The S-unit valuations at the finitely many allowed places. -/
noncomputable def sUnitAllowedValuations : S.unit K →* S → Multiplicative ℤ where
  toFun u v := v.val.valuationOfNeZero (u : Kˣ)
  map_one' := by
    funext v
    exact map_one v.val.valuationOfNeZero
  map_mul' u w := by
    funext v
    exact map_mul v.val.valuationOfNeZero (u : Kˣ) (w : Kˣ)

/-- The ordinary units are S-units for every set of places. -/
noncomputable def integralUnitToSUnit : Rˣ →* S.unit K where
  toFun u := ⟨Units.map (algebraMap R K).toMonoidHom u, fun v _ => by
    rw [← v.valuationOfNeZero_eq]
    have hv := v.valuation_of_unit_eq (K := K) u
    exact (congrArg (fun a : Multiplicative ℤ =>
      (a : WithZero (Multiplicative ℤ))) hv).trans WithZero.coe_one⟩
  map_one' := by
    apply Subtype.ext
    exact map_one (Units.map (algebraMap R K).toMonoidHom)
  map_mul' u w := by
    apply Subtype.ext
    exact map_mul (Units.map (algebraMap R K).toMonoidHom) u w

private theorem valuation_eq_one_of_mem_allowedKer
    (u : S.unit K) (hu : u ∈ (sUnitAllowedValuations S).ker)
    (v : HeightOneSpectrum R) : v.valuation K (u : Kˣ) = 1 := by
  by_cases hv : v ∈ S
  · have h := congrFun (MonoidHom.mem_ker.mp hu) ⟨v, hv⟩
    change v.valuationOfNeZero (u : Kˣ) = 1 at h
    rw [← v.valuationOfNeZero_eq, h, WithZero.coe_one]
  · exact u.property v hv

/-- Vanishing allowed valuations are precisely the image of the
ordinary unit group. -/
theorem sUnitAllowedValuations_ker_eq_range :
    (sUnitAllowedValuations (K := K) S).ker =
      (integralUnitToSUnit (K := K) S).range := by
  ext x
  constructor
  · intro hx
    have hxInv : x⁻¹ ∈ (sUnitAllowedValuations S).ker :=
      (sUnitAllowedValuations S).ker.inv_mem hx
    obtain ⟨value, hvalue⟩ :=
      HeightOneSpectrum.mem_integers_of_valuation_le_one K (x : Kˣ)
        (fun v => (valuation_eq_one_of_mem_allowedKer S x hx v).le)
    obtain ⟨inverse, hinverse⟩ :=
      HeightOneSpectrum.mem_integers_of_valuation_le_one K (x⁻¹ : S.unit K).val
        (fun v => (valuation_eq_one_of_mem_allowedKer S x⁻¹ hxInv v).le)
    have hmul : value * inverse = 1 := by
      apply IsFractionRing.injective R K
      rw [map_mul, hvalue, hinverse, map_one]
      exact (x : Kˣ).val_inv
    refine ⟨⟨value, inverse, hmul, by rwa [mul_comm]⟩, ?_⟩
    apply Subtype.ext
    apply Units.ext
    exact hvalue
  · rintro ⟨u, rfl⟩
    apply MonoidHom.mem_ker.mpr
    funext v
    exact v.val.valuation_of_unit_eq u

end Dedekind

/-- The full group of S-units of a number field is finitely generated
when the set of allowed finite places is finite. -/
theorem numberField_sUnit_subgroup_fg
    (K : Type*) [Field K] [NumberField K]
    (S : Set (HeightOneSpectrum (𝓞 K))) (hS : S.Finite) :
    (S.unit K).FG := by
  let _ : Finite S := hS
  let _ : Module.Finite ℤ (Additive (S → Multiplicative ℤ)) :=
    Module.Finite.iff_addGroup_fg.mpr (GroupFG.iff_add_fg.mp inferInstance)
  rw [← Group.fg_iff_subgroup_fg, GroupFG.iff_add_fg, AddGroup.FG,
    ← Module.Finite.iff_addGroup_fg, Module.finite_def]
  refine Submodule.fg_of_fg_map_of_fg_inf_ker
    (sUnitAllowedValuations (K := K) S).toAdditive.toIntLinearMap ?_ ?_
  · rw [Submodule.map_top]
    exact IsNoetherian.noetherian _
  · rw [top_inf_eq, AddMonoidHom.coe_toIntLinearMap_ker,
      MonoidHom.coe_toAdditive_ker, sUnitAllowedValuations_ker_eq_range,
      Submodule.fg_iff_addSubgroup_fg, AddSubgroup.toIntSubmodule_toAddSubgroup]
    change AddGroup.FG (Additive (integralUnitToSUnit (K := K) S).range)
    rw [← GroupFG.iff_add_fg]
    infer_instance

end SymPlGH.UnitEquation
