module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuPrimitivePartitionUniqueness

/-!
# Invariance of Cai–Fu compatible type under primitive presentation

A nonzero signature has a unique primitive port partition and each
factor's support is the projection of the signature support.
Definition 2.24 refers only to this partition and these supports.
The following transport lemmas make its independence from scalar
choices and alternative factor tables explicit.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical BigOperators

/-- The local whole-factor/coherent-pin compatibility alternatives
are preserved when the new factor has support contained in the old
factor's support, block by block. -/
theorem CaiFuFineFactorPairCompatible.of_support_subset
    {K Port : Type} [Field K] [Fintype Port]
    (fine coarse : Setoid Port)
    (hcontains : ∀ {first second : Port},
      fine.r first second → coarse.r first second)
    (oldFactor newFactor : (block : Quotient fine) →
      (caiFuPartitionPorts fine block → Fin 2) → K)
    (hsupport : ∀ (block : Quotient fine)
      (bits : caiFuPartitionPorts fine block → Fin 2),
      newFactor block bits ≠ 0 →
        oldFactor block bits ≠ 0)
    (coarseBlock : Quotient coarse)
    (alpha beta : caiFuPartitionPorts
      coarse coarseBlock → Fin 2)
    (hcompatible : CaiFuFineFactorPairCompatible
      fine coarse hcontains oldFactor
        coarseBlock alpha beta) :
    CaiFuFineFactorPairCompatible
      fine coarse hcontains newFactor
        coarseBlock alpha beta := by
  rcases hcompatible with
    ⟨pinned, hpair, hpins⟩ |
    ⟨wholeBlock, hwhole, hunique, hfactorSupport⟩
  · left
    refine ⟨pinned, hpair, ?_⟩
    intro fineBlock hblock bits hnonzero port
    exact hpins fineBlock hblock bits
      (hsupport fineBlock bits hnonzero) port
  · right
    refine ⟨wholeBlock, hwhole, hunique, ?_⟩
    intro bits hnonzero
    exact hfactorSupport bits
      (hsupport wholeBlock bits hnonzero)

/-- Pairwise primitive type compatibility depends only on the
support of each factor, not on its nonzero scalar normalization. -/
theorem CaiFuPrimitiveFactorPairCompatible.of_support_subset
    {K Port : Type} [Field K] [Fintype Port]
    (first second : Setoid Port)
    (hcompatible : CaiFuPrimitivePartitionsCompatible
      first second)
    (oldFirst newFirst : (block : Quotient first) →
      (caiFuPartitionPorts first block → Fin 2) → K)
    (oldSecond newSecond : (block : Quotient second) →
      (caiFuPartitionPorts second block → Fin 2) → K)
    (hfirstSupport : ∀ (block : Quotient first)
      (bits : caiFuPartitionPorts first block → Fin 2),
      newFirst block bits ≠ 0 →
        oldFirst block bits ≠ 0)
    (hsecondSupport : ∀ (block : Quotient second)
      (bits : caiFuPartitionPorts second block → Fin 2),
      newSecond block bits ≠ 0 →
        oldSecond block bits ≠ 0)
    (htype : CaiFuPrimitiveFactorPairCompatible
      first second hcompatible oldFirst oldSecond) :
    CaiFuPrimitiveFactorPairCompatible
      first second hcompatible newFirst newSecond := by
  intro block
  obtain ⟨alpha, beta, hantipodal, hfirst, hsecond⟩ :=
    htype block
  refine ⟨alpha, beta, hantipodal, ?_, ?_⟩
  · exact CaiFuFineFactorPairCompatible.of_support_subset
      first
      (caiFuCommonTwoPrimitivePartitions
        first second hcompatible)
      (caiFuCommonTwo_containsFirst
        first second hcompatible)
      oldFirst newFirst hfirstSupport
      block alpha beta hfirst
  · exact CaiFuFineFactorPairCompatible.of_support_subset
      second
      (caiFuCommonTwoPrimitivePartitions
        first second hcompatible)
      (caiFuCommonTwo_containsSecond
        first second hcompatible)
      oldSecond newSecond hsecondSupport
      block alpha beta hsecond

end SymPlGH.Bridge
