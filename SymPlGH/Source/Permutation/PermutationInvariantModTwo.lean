module

public import SymPlGH.Source.Permutation.PermutationOrbitQuotient
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.AlgebraTower
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence

/-!
# Mod-two functions invariant under a finite permutation

An invariant `ZMod 2`-valued dart function is precisely a function on
the permutation's orbit quotient.  This is the dimension input for the
face-potential proof of planar curve separation.  It uses the
permutation-orbit quotient and does not depend on the four colour theorem.
-/

@[expose] public section

namespace SymPlGH.Source.Permutation

open scoped Classical

variable {α : Type*}

/-- Mod-two functions constant along one finite permutation. -/
def invariantModTwoSubmodule (permutation : Equiv.Perm α) :
    Submodule (ZMod 2) (α → ZMod 2) where
  carrier := {value | ∀ point, value (permutation point) = value point}
  zero_mem' := by intro point; simp
  add_mem' := by
    intro first second hfirst hsecond point
    simp [hfirst point, hsecond point]
  smul_mem' := by
    intro scalar value hvalue point
    simp [hvalue point]

/-- A mod two function is invariant exactly when it is constant along the permutation. -/
theorem mem_invariantModTwoSubmodule
    {permutation : Equiv.Perm α} {value : α → ZMod 2} :
    value ∈ invariantModTwoSubmodule permutation ↔
      ∀ point, value (permutation point) = value point :=
  Iff.rfl

private theorem invariant_zpow
    {permutation : Equiv.Perm α} {value : α → ZMod 2}
    (hvalue : ∀ point,
      value (permutation point) = value point) :
    ∀ (power : ℤ) (point : α),
      value ((permutation ^ power) point) = value point := by
  intro power
  induction power using Int.induction_on with
  | zero => intro point; simp
  | succ n ih =>
      intro point
      have hpower :
          (permutation ^ ((↑n : ℤ) + 1)) point =
            (permutation ^ (↑n : ℤ)) (permutation point) := by
        rw [zpow_add, zpow_one, Equiv.Perm.mul_apply]
      rw [hpower, ih (permutation point), hvalue point]
  | pred n ih =>
      intro point
      have hinverse : ∀ other,
          value (permutation⁻¹ other) = value other := by
        intro other
        have h := hvalue (permutation⁻¹ other)
        simpa using h.symm
      have hpower :
          (permutation ^ ((-↑n : ℤ) - 1)) point =
            (permutation ^ (-↑n : ℤ)) (permutation⁻¹ point) := by
        rw [sub_eq_add_neg, zpow_add, zpow_neg_one,
          Equiv.Perm.mul_apply]
      rw [hpower, ih (permutation⁻¹ point), hinverse point]

theorem invariant_of_sameCycle
    {permutation : Equiv.Perm α} {value : α → ZMod 2}
    (hvalue : ∀ point,
      value (permutation point) = value point)
    {first second : α}
    (hsame : permutation.SameCycle first second) :
    value first = value second := by
  obtain ⟨power, hpower⟩ := hsame
  rw [← hpower, invariant_zpow hvalue]

/-- Read an invariant function on the orbit quotient. -/
noncomputable def invariantModTwoToQuotient
    (permutation : Equiv.Perm α) :
    invariantModTwoSubmodule permutation →ₗ[ZMod 2]
      (OrbitQuotient permutation → ZMod 2) where
  toFun value := Quotient.lift value.1
    (fun first second hsame =>
      invariant_of_sameCycle value.2 hsame)
  map_add' := by
    intro first second
    ext orbit
    induction orbit using Quotient.ind
    rfl
  map_smul' := by
    intro scalar value
    ext orbit
    induction orbit using Quotient.ind
    rfl

/-- Pull a function on orbits back to the dart carrier. -/
noncomputable def quotientToInvariantModTwo
    (permutation : Equiv.Perm α) :
    (OrbitQuotient permutation → ZMod 2) →ₗ[ZMod 2]
      invariantModTwoSubmodule permutation where
  toFun value := ⟨fun point => value ⟦point⟧, by
    intro point
    show value ⟦permutation point⟧ = value ⟦point⟧
    congr 1
    exact Quotient.sound ⟨-1, by simp⟩⟩
  map_add' := by intro first second; ext point; rfl
  map_smul' := by intro scalar value; ext point; rfl

/-- Invariant functions and functions on orbits are linearly
equivalent. -/
noncomputable def invariantModTwoEquivQuotient
    (permutation : Equiv.Perm α) :
    invariantModTwoSubmodule permutation ≃ₗ[ZMod 2]
      (OrbitQuotient permutation → ZMod 2) :=
  LinearEquiv.ofLinearMap
    (invariantModTwoToQuotient permutation)
    (quotientToInvariantModTwo permutation)
    (by ext value orbit; induction orbit using Quotient.ind; rfl)
    (by ext value point; rfl)

/-- The mod-two dimension of the invariant function space is the
number of permutation orbits. -/
theorem finrank_invariantModTwoSubmodule
    [Fintype α] [DecidableEq α]
    (permutation : Equiv.Perm α) :
    Module.finrank (ZMod 2)
      (invariantModTwoSubmodule permutation) =
        orbitCount permutation := by
  haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
  rw [LinearEquiv.finrank_eq
      (invariantModTwoEquivQuotient permutation),
    Module.finrank_fintype_fun_eq_card,
    ← Nat.card_eq_fintype_card,
    card_orbitQuotient]

end SymPlGH.Source.Permutation
