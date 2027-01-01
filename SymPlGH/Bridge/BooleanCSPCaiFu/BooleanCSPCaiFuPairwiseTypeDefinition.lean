module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuPrimitiveBlockAnchor
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuPairwiseSupportAlignment
/-!
# Cai–Fu pairwise primitive type compatibility

Definition 2.24 compares two primitive decompositions. Their
geometric union is a common partition. On each union block, the
factor support alternatives are: one whole factor with a common
antipodal support pair, or finer singleton factors coherently pinned
to one point of that pair. The predicate below records these exact
alternatives at the consumed strength, with scalar factors kept in
the primitive tables.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical BigOperators

/-- Every partition is geometrically compatible with itself. -/
theorem caiFuPrimitivePartitionsCompatible_refl
    {Port : Type} (partition : Setoid Port) :
    CaiFuPrimitivePartitionsCompatible partition partition := by
  intro _ _ _ _ _ _ _ _
  rfl

/-- The union equivalence relation for two geometrically compatible
primitive port partitions. -/
def caiFuCommonTwoPrimitivePartitions
    {Port : Type}
    (first second : Setoid Port)
    (hcompatible : CaiFuPrimitivePartitionsCompatible
      first second) : Setoid Port :=
  caiFuCommonThreePrimitivePartitions first second second
    hcompatible hcompatible
      (caiFuPrimitivePartitionsCompatible_refl second)

/-- The first primitive partition refines the pairwise common
partition. -/
theorem caiFuCommonTwo_containsFirst
    {Port : Type}
    (first second : Setoid Port)
    (hcompatible : CaiFuPrimitivePartitionsCompatible
      first second)
    {start finish : Port}
    (h : first.r start finish) :
    (caiFuCommonTwoPrimitivePartitions
      first second hcompatible).r start finish :=
  Or.inl h

/-- The second primitive partition also refines the pairwise
common partition. -/
theorem caiFuCommonTwo_containsSecond
    {Port : Type}
    (first second : Setoid Port)
    (hcompatible : CaiFuPrimitivePartitionsCompatible
      first second)
    {start finish : Port}
    (h : second.r start finish) :
    (caiFuCommonTwoPrimitivePartitions
      first second hcompatible).r start finish :=
  Or.inr (Or.inl h)

/-- The support part of Cai–Fu Definition 2.24 for two primitive
factorizations. It requires the paper's whole-factor or coherent
singleton-pin alternatives on every pairwise common block.
Geometric compatibility is carried by `hcompatible`. -/
def CaiFuPrimitiveFactorPairCompatible
    {K Port : Type} [Field K] [Fintype Port]
    (first second : Setoid Port)
    (hcompatible : CaiFuPrimitivePartitionsCompatible
      first second)
    (factorFirst : (block : Quotient first) →
      (caiFuPartitionPorts first block → Fin 2) → K)
    (factorSecond : (block : Quotient second) →
      (caiFuPartitionPorts second block → Fin 2) → K) : Prop :=
  ∀ block : Quotient
      (caiFuCommonTwoPrimitivePartitions
        first second hcompatible),
    ∃ alpha beta : caiFuPartitionPorts
        (caiFuCommonTwoPrimitivePartitions
          first second hcompatible) block → Fin 2,
      (∀ port, alpha port ≠ beta port) ∧
      CaiFuFineFactorPairCompatible first
        (caiFuCommonTwoPrimitivePartitions
          first second hcompatible)
        (caiFuCommonTwo_containsFirst
          first second hcompatible)
        factorFirst block alpha beta ∧
      CaiFuFineFactorPairCompatible second
        (caiFuCommonTwoPrimitivePartitions
          first second hcompatible)
        (caiFuCommonTwo_containsSecond
          first second hcompatible)
        factorSecond block alpha beta

/-- Compatible primitive types have a shared two-point support
envelope after regrouping on their own pairwise common partition. -/
theorem caiFuPrimitiveFactorPairCompatible_groupedSupport
    {K Port : Type} [Field K] [Fintype Port]
    (first second : Setoid Port)
    (hcompatible : CaiFuPrimitivePartitionsCompatible
      first second)
    (factorFirst : (block : Quotient first) →
      (caiFuPartitionPorts first block → Fin 2) → K)
    (factorSecond : (block : Quotient second) →
      (caiFuPartitionPorts second block → Fin 2) → K)
    (htype : CaiFuPrimitiveFactorPairCompatible
      first second hcompatible factorFirst factorSecond)
    (block : Quotient
      (caiFuCommonTwoPrimitivePartitions
        first second hcompatible)) :
    CaiFuPairSupport
      (caiFuGroupedPartitionFactor first
        (caiFuCommonTwoPrimitivePartitions
          first second hcompatible)
        (caiFuCommonTwo_containsFirst
          first second hcompatible)
        factorFirst block)
      (caiFuGroupedPartitionFactor second
        (caiFuCommonTwoPrimitivePartitions
          first second hcompatible)
        (caiFuCommonTwo_containsSecond
          first second hcompatible)
        factorSecond block) := by
  exact caiFuGroupedFactors_pairSupport_of_fineCompatibility
    first second
    (caiFuCommonTwoPrimitivePartitions
      first second hcompatible)
    (caiFuCommonTwo_containsFirst first second hcompatible)
    (caiFuCommonTwo_containsSecond first second hcompatible)
    factorFirst factorSecond block (by
      obtain ⟨alpha, beta, _, hfirst, hsecond⟩ :=
        htype block
      exact ⟨alpha, beta, hfirst, hsecond⟩)

end SymPlGH.Bridge
