module

public import Mathlib

/-!
# Finite-rank groups and finite sets of places

For the number-field form of the unit-equation theorem, a finitely
generated subgroup of `Kˣ` first has to be placed inside the group of
`S`-units for one finite set of finite places.  This file supplies that
arithmetic reduction using the finite-support theorem for
Dedekind valuations.  It does not assert finiteness of solutions to an
`S`-unit equation.
-/

@[expose] public section

namespace SymPlGH
namespace UnitEquation

open IsDedekindDomain
open scoped NumberField

variable (R : Type*) [CommRing R] [IsDedekindDomain R]
  (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]

/-- The finite places where a unit or its inverse fails to be integral. -/
def unitValuationSupport (u : Kˣ) : Set (HeightOneSpectrum R) :=
  HeightOneSpectrum.Support R (u : K) ∪
    HeightOneSpectrum.Support R ((u⁻¹ : Kˣ) : K)

/-- A unit has nonzero valuation at only finitely many primes. -/
theorem unitValuationSupport_finite (u : Kˣ) :
    (unitValuationSupport R K u).Finite := by
  exact (HeightOneSpectrum.Support.finite R (u : K)).union
    (HeightOneSpectrum.Support.finite R ((u⁻¹ : Kˣ) : K))

/-- A field unit is an `S`-unit when `S` includes the valuation
supports of the unit and its inverse. -/
theorem mem_sUnits_of_unitValuationSupport_subset (u : Kˣ)
    (S : Set (HeightOneSpectrum R))
    (hS : unitValuationSupport R K u ⊆ S) :
    u ∈ S.unit K := by
  intro v hv
  have hv' : v ∉ unitValuationSupport R K u := fun h => hv (hS h)
  have hu : v.valuation K (u : K) ≤ 1 :=
    le_of_not_gt (fun h => hv' (Or.inl h))
  have hui : v.valuation K ((u⁻¹ : Kˣ) : K) ≤ 1 :=
    le_of_not_gt (fun h => hv' (Or.inr h))
  apply eq_one_of_one_le_mul_left hu hui
  apply Eq.ge
  rw [← map_mul]
  simp

/-- A finitely generated subgroup of the fraction-field units is
contained in the `S`-unit group for some finite set of places. -/
theorem fg_subgroup_le_finite_sUnits (G : Subgroup Kˣ) (hG : G.FG) :
    ∃ S : Set (HeightOneSpectrum R), S.Finite ∧ G ≤ S.unit K := by
  classical
  obtain ⟨generators, hclosure, hfinite⟩ := (Subgroup.fg_iff G).mp hG
  let S : Set (HeightOneSpectrum R) :=
    ⋃ u ∈ generators, unitValuationSupport R K u
  have hS : S.Finite := by
    apply Set.Finite.biUnion hfinite
    intro u _
    exact unitValuationSupport_finite R K u
  refine ⟨S, hS, ?_⟩
  rw [← hclosure]
  rw [Subgroup.closure_le]
  intro u hu
  apply mem_sUnits_of_unitValuationSupport_subset R K u S
  intro v hv
  exact Set.mem_biUnion hu hv

/-- The specialization needed when all GH values and spectral bases lie
in one number field.  The places are the finite primes of its ring of
integers. -/
theorem fg_numberField_subgroup_le_finite_sUnits
    (L : Type*) [Field L] [NumberField L]
    (G : Subgroup Lˣ) (hG : G.FG) :
    ∃ S : Set (HeightOneSpectrum (𝓞 L)), S.Finite ∧ G ≤ S.unit L :=
  fg_subgroup_le_finite_sUnits (𝓞 L) L G hG

end UnitEquation
end SymPlGH
