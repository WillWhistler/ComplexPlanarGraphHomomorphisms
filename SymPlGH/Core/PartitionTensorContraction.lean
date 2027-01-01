module

public import SymPlGH.Core.PartitionInvariantTensors

/-!
# Restriction and gluing of equality partitions

Summing over hidden ports restricts the equality partition to the
boundary. Each class wholly contained in the hidden ports contributes
one freely chosen colour.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open scoped Classical

variable {I J C K : Type*}

/-- A partition transported along a port map imposes the same
equalities when read back on its original ports. -/
theorem partitionTensor_map {A : Type*} (p : Setoid A) (f : A → I) (v : I → C)
    [Field K] :
    (partitionTensor (p.map f) v : K) = partitionTensor p (v ∘ f) := by
  have h : p.map f ≤ Setoid.ker v ↔ p ≤ Setoid.ker (v ∘ f) :=
    Setoid.gc_map_comap (f := f) _ _
  simp only [partitionTensor, h]

variable [Fintype I] [Fintype J] [Fintype C] [Field K]

end SymPlGH
