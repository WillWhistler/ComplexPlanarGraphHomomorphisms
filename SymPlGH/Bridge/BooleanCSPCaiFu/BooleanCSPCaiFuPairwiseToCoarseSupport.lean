module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuPairToTripleBlockTransport

/-!
# Pairwise compatible type under a larger common partition

A Definition 2.24 comparison is made on the common partition of two
primitive decompositions. If that pairwise common block fills a block
in a larger partition, its shared support envelope transports to
the larger block without changing any factor value.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical BigOperators

/-- Transport a Definition 2.24 pairwise support comparison to any
larger block occupied by exactly one pairwise common block. -/
theorem caiFuPrimitiveFactorPairSupport_transportToCoarse
    {K Port : Type} [Field K] [Fintype Port]
    (first second coarse : Setoid Port)
    (hcompatible : CaiFuPrimitivePartitionsCompatible
      first second)
    (hPairCoarse : ∀ {left right : Port},
      (caiFuCommonTwoPrimitivePartitions
        first second hcompatible).r left right →
      coarse.r left right)
    (factorFirst : (block : Quotient first) →
      (caiFuPartitionPorts first block → Fin 2) → K)
    (factorSecond : (block : Quotient second) →
      (caiFuPartitionPorts second block → Fin 2) → K)
    (htype : CaiFuPrimitiveFactorPairCompatible
      first second hcompatible factorFirst factorSecond)
    (block : Quotient coarse)
    (hwhole : CaiFuWholeFineBlock
      (caiFuCommonTwoPrimitivePartitions
        first second hcompatible)
      coarse hPairCoarse block) :
    CaiFuPairSupport
      (caiFuGroupedPartitionFactor first coarse
        (fun h => hPairCoarse
          (caiFuCommonTwo_containsFirst
            first second hcompatible h))
        factorFirst block)
      (caiFuGroupedPartitionFactor second coarse
        (fun h => hPairCoarse
          (caiFuCommonTwo_containsSecond
            first second hcompatible h))
        factorSecond block) := by
  obtain ⟨pairBlock, hmap, hunique⟩ := hwhole
  apply caiFuGroupedPairSupport_transport_wholeMiddle
    first second
    (caiFuCommonTwoPrimitivePartitions
      first second hcompatible)
    coarse
    (caiFuCommonTwo_containsFirst
      first second hcompatible)
    (caiFuCommonTwo_containsSecond
      first second hcompatible)
    hPairCoarse factorFirst factorSecond
    pairBlock block hmap hunique
  exact caiFuPrimitiveFactorPairCompatible_groupedSupport
    first second hcompatible factorFirst factorSecond
      htype pairBlock

/-- A whole block of either source partition makes its pairwise
common block whole in a larger partition. The Definition 2.24
support comparison then transports to that larger block. -/
theorem caiFuPrimitiveFactorPairSupport_of_sourceWhole
    {K Port : Type} [Field K] [Fintype Port]
    (first second coarse : Setoid Port)
    (hcompatible : CaiFuPrimitivePartitionsCompatible
      first second)
    (hPairCoarse : ∀ {left right : Port},
      (caiFuCommonTwoPrimitivePartitions
        first second hcompatible).r left right →
      coarse.r left right)
    (factorFirst : (block : Quotient first) →
      (caiFuPartitionPorts first block → Fin 2) → K)
    (factorSecond : (block : Quotient second) →
      (caiFuPartitionPorts second block → Fin 2) → K)
    (htype : CaiFuPrimitiveFactorPairCompatible
      first second hcompatible factorFirst factorSecond)
    (block : Quotient coarse)
    (hwhole : CaiFuWholeFineBlock first coarse
        (fun h => hPairCoarse
          (caiFuCommonTwo_containsFirst
            first second hcompatible h)) block ∨
      CaiFuWholeFineBlock second coarse
        (fun h => hPairCoarse
          (caiFuCommonTwo_containsSecond
            first second hcompatible h)) block) :
    CaiFuPairSupport
      (caiFuGroupedPartitionFactor first coarse
        (fun h => hPairCoarse
          (caiFuCommonTwo_containsFirst
            first second hcompatible h))
        factorFirst block)
      (caiFuGroupedPartitionFactor second coarse
        (fun h => hPairCoarse
          (caiFuCommonTwo_containsSecond
            first second hcompatible h))
        factorSecond block) := by
  apply caiFuPrimitiveFactorPairSupport_transportToCoarse
    first second coarse hcompatible hPairCoarse
      factorFirst factorSecond htype block
  rcases hwhole with hfirst | hsecond
  · exact caiFuWholeFineBlock_lifts
      first
      (caiFuCommonTwoPrimitivePartitions
        first second hcompatible)
      coarse
      (caiFuCommonTwo_containsFirst
        first second hcompatible)
      hPairCoarse block hfirst
  · exact caiFuWholeFineBlock_lifts
      second
      (caiFuCommonTwoPrimitivePartitions
        first second hcompatible)
      coarse
      (caiFuCommonTwo_containsSecond
        first second hcompatible)
      hPairCoarse block hsecond

end SymPlGH.Bridge
