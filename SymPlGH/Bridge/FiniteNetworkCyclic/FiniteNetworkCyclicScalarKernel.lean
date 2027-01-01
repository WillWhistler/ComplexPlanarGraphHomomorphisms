module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithContract
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
public import Mathlib.Tactic.Ring
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Batteries.Data.List.Count
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Tactic.Group

/-!
# One-generator kernels for fixed cyclic equations

For every modulus and scalar, the kernel of multiplication on `ZMod`
is a cyclic additive subgroup. A solved scalar equation is therefore
one affine coset with at most one generator. This is the algebraic
contract for diagonal Smith output; a fixed-modulus lookup can choose
the representative and generator without runtime group search.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open scoped Classical

private alias zmod_isAddCyclic := ZMod.instIsAddCyclic

/-- The homogeneous solutions of one cyclic equation. -/
def scalarKernel (modulus : ℕ) (coefficient : ZMod modulus) :
    AddSubgroup (ZMod modulus) where
  carrier := {value | coefficient * value = 0}
  zero_mem' := by simp
  add_mem' := by
    intro left right hleft hright
    change coefficient * (left + right) = 0
    rw [mul_add, hleft, hright, add_zero]
  neg_mem' := by
    intro value hvalue
    change coefficient * -value = 0
    rw [mul_neg, hvalue, neg_zero]

/-- A scalar kernel has one ring-multiple generator, even for a
composite modulus or the zero scalar. -/
theorem scalarKernel_cyclic
    (modulus : ℕ) (coefficient : ZMod modulus) :
    ∃ generator : ZMod modulus,
      coefficient * generator = 0 ∧
        ∀ value : ZMod modulus,
          coefficient * value = 0 →
            ∃ multiplier : ZMod modulus,
              value = multiplier * generator := by
  letI : IsAddCyclic (ZMod modulus) :=
    zmod_isAddCyclic modulus
  let kernel := scalarKernel modulus coefficient
  letI : IsAddCyclic kernel := inferInstance
  obtain ⟨generator, hgenerator⟩ :=
    IsAddCyclic.exists_generator (α := kernel)
  refine ⟨generator.val, generator.property, ?_⟩
  intro value hvalue
  let member : kernel := ⟨value, hvalue⟩
  obtain ⟨integer, hinteger⟩ :=
    AddSubgroup.mem_zmultiples_iff.mp (hgenerator member)
  refine ⟨(integer : ZMod modulus), ?_⟩
  have hval := congrArg Subtype.val hinteger
  simpa [zsmul_eq_mul] using hval.symm

/-- Every nonempty scalar solution set is the translate of the
single-generator kernel. -/
theorem scalarEquation_coset
    (modulus : ℕ) (coefficient target : ZMod modulus)
    (offset : ZMod modulus)
    (hoffset : coefficient * offset = target) :
    ∃ generator : ZMod modulus,
      ∀ value : ZMod modulus,
        coefficient * value = target ↔
          ∃ multiplier : ZMod modulus,
            value = offset + multiplier * generator := by
  obtain ⟨generator, hkernel, hspan⟩ :=
    scalarKernel_cyclic modulus coefficient
  refine ⟨generator, ?_⟩
  intro value
  constructor
  · intro hvalue
    obtain ⟨multiplier, hdiff⟩ := hspan (value - offset) (by
      rw [mul_sub, hvalue, hoffset, sub_self])
    refine ⟨multiplier, ?_⟩
    rw [← hdiff]
    ring
  · rintro ⟨multiplier, rfl⟩
    calc
      coefficient * (offset + multiplier * generator) =
          coefficient * offset +
            multiplier * (coefficient * generator) := by ring
      _ = target := by rw [hkernel, mul_zero, add_zero, hoffset]

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
