module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicGramFixedCRTCountProgram
public import Mathlib.GroupTheory.Index

/-!
# Cardinality of a radical preimage under a surjective generator map

The source coefficient group can have redundant generators. For a
surjective printed generator map, the preimage of any subgroup has
cardinality equal to the kernel cardinality times the subgroup
cardinality. This is the cancellation step behind the paid radical
count, independent of the chosen cyclic modulus.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open scoped Classical

/-- The preimage of a subgroup under a surjective homomorphism has size the kernel size times the
    subgroup size. -/
theorem card_addSubgroup_comap_eq_ker_mul
    {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Finite A] [Finite B]
    (generatorMap : A →+ B)
    (hsurjective : Function.Surjective generatorMap)
    (radical : AddSubgroup B) :
    Nat.card (radical.comap generatorMap) =
      Nat.card generatorMap.ker * Nat.card radical := by
  have hcomap :=
    (radical.comap generatorMap).card_mul_index
  have hkernel := generatorMap.ker.card_mul_index
  have hradical := radical.card_mul_index
  have hindex := radical.index_comap_of_surjective
    hsurjective
  have hkernelIndex : generatorMap.ker.index =
      Nat.card B := by
    rw [AddSubgroup.index_ker]
    rw [generatorMap.range_eq_top.mpr hsurjective]
    simp
  have hpositive : 0 < radical.index := by
    change 0 < Nat.card (B ⧸ radical)
    exact Nat.card_pos
  have hmul :
      Nat.card (radical.comap generatorMap) *
        radical.index =
      (Nat.card generatorMap.ker * Nat.card radical) *
        radical.index := by
    calc
      Nat.card (radical.comap generatorMap) *
          radical.index =
        Nat.card (radical.comap generatorMap) *
          (radical.comap generatorMap).index := by
            rw [hindex]
      _ = Nat.card A := hcomap
      _ = Nat.card generatorMap.ker *
          generatorMap.ker.index := hkernel.symm
      _ = Nat.card generatorMap.ker * Nat.card B := by
        rw [hkernelIndex]
      _ = Nat.card generatorMap.ker *
          (Nat.card radical * radical.index) := by
        rw [hradical]
      _ = (Nat.card generatorMap.ker * Nat.card radical) *
          radical.index := by ac_rfl
  nlinarith

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
