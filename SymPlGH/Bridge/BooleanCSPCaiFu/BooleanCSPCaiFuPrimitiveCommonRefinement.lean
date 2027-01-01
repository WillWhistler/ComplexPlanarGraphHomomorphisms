module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuPairwiseTripleSupport

/-!
# Cai–Fu Lemma 2.25 for primitive factor presentations

Three nonzero primitive factor presentations with pairwise compatible
types admit one exact common tensor factorization. Each common factor
is supported within a shared pair of antipodal Boolean assignments.
The geometric partition and support alignment are proved in the
preceding modules; this file assembles them with the exact table
regrouping identity.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical BigOperators

/-- Cai–Fu Lemma 2.25 at the consumed primitive-presentation
strength: original pairwise type compatibility, nonzero two-point
factors on all non-singleton primitive blocks, and exact original
factorizations imply one common factorization and aligned support. -/
theorem caiFuThreePrimitiveFactorizations_commonRefinement
    {K Port : Type} [Field K] [Fintype Port]
    (first second third : Setoid Port)
    (hfirstSecond : CaiFuPrimitivePartitionsCompatible
      first second)
    (hfirstThird : CaiFuPrimitivePartitionsCompatible
      first third)
    (hsecondThird : CaiFuPrimitivePartitionsCompatible
      second third)
    (tableFirst tableSecond tableThird :
      (Port → Fin 2) → K)
    (scalarFirst scalarSecond scalarThird : K)
    (factorFirst : (block : Quotient first) →
      (caiFuPartitionPorts first block → Fin 2) → K)
    (factorSecond : (block : Quotient second) →
      (caiFuPartitionPorts second block → Fin 2) → K)
    (factorThird : (block : Quotient third) →
      (caiFuPartitionPorts third block → Fin 2) → K)
    (hfactorFirst : ∀ bits : Port → Fin 2,
      tableFirst bits = scalarFirst *
        ∏ block : Quotient first,
          factorFirst block (fun port => bits port.val))
    (hfactorSecond : ∀ bits : Port → Fin 2,
      tableSecond bits = scalarSecond *
        ∏ block : Quotient second,
          factorSecond block (fun port => bits port.val))
    (hfactorThird : ∀ bits : Port → Fin 2,
      tableThird bits = scalarThird *
        ∏ block : Quotient third,
          factorThird block (fun port => bits port.val))
    (hprimitiveFirst : ∀ block : Quotient first,
      (∃ (firstPort secondPort : caiFuPartitionPorts
          first block), firstPort ≠ secondPort) →
      CaiFuAntipodalTwoPointAnchor (factorFirst block))
    (hprimitiveSecond : ∀ block : Quotient second,
      (∃ (firstPort secondPort : caiFuPartitionPorts
          second block), firstPort ≠ secondPort) →
      CaiFuAntipodalTwoPointAnchor (factorSecond block))
    (hprimitiveThird : ∀ block : Quotient third,
      (∃ (firstPort secondPort : caiFuPartitionPorts
          third block), firstPort ≠ secondPort) →
      CaiFuAntipodalTwoPointAnchor (factorThird block))
    (htypeFirstSecond : CaiFuPrimitiveFactorPairCompatible
      first second hfirstSecond factorFirst factorSecond)
    (htypeFirstThird : CaiFuPrimitiveFactorPairCompatible
      first third hfirstThird factorFirst factorThird)
    (htypeSecondThird : CaiFuPrimitiveFactorPairCompatible
      second third hsecondThird factorSecond factorThird) :
    let common := caiFuCommonThreePrimitivePartitions
      first second third hfirstSecond hfirstThird
        hsecondThird
    let hfirst : ∀ {left right : Port},
        first.r left right → common.r left right :=
      caiFuCommonThreePrimitivePartitions_containsFirst
        first second third hfirstSecond hfirstThird
          hsecondThird
    let hsecond : ∀ {left right : Port},
        second.r left right → common.r left right :=
      caiFuCommonThreePrimitivePartitions_containsSecond
        first second third hfirstSecond hfirstThird
          hsecondThird
    let hthird : ∀ {left right : Port},
        third.r left right → common.r left right :=
      caiFuCommonThreePrimitivePartitions_containsThird
        first second third hfirstSecond hfirstThird
          hsecondThird
    ∃ (alpha beta : (block : Quotient common) →
      caiFuPartitionPorts common block → Fin 2),
      (∀ (block : Quotient common)
        (port : caiFuPartitionPorts common block),
        alpha block port ≠ beta block port) ∧
      (∀ bits : Port → Fin 2,
        tableFirst bits = scalarFirst *
          ∏ block : Quotient common,
            caiFuGroupedPartitionFactor first common hfirst
              factorFirst block (fun port => bits port.val)) ∧
      (∀ bits : Port → Fin 2,
        tableSecond bits = scalarSecond *
          ∏ block : Quotient common,
            caiFuGroupedPartitionFactor second common hsecond
              factorSecond block (fun port => bits port.val)) ∧
      (∀ bits : Port → Fin 2,
        tableThird bits = scalarThird *
          ∏ block : Quotient common,
            caiFuGroupedPartitionFactor third common hthird
              factorThird block (fun port => bits port.val)) ∧
      (∀ (block : Quotient common)
        (bits : caiFuPartitionPorts common block → Fin 2),
        caiFuGroupedPartitionFactor first common hfirst
          factorFirst block bits ≠ 0 →
          bits = alpha block ∨ bits = beta block) ∧
      (∀ (block : Quotient common)
        (bits : caiFuPartitionPorts common block → Fin 2),
        caiFuGroupedPartitionFactor second common hsecond
          factorSecond block bits ≠ 0 →
          bits = alpha block ∨ bits = beta block) ∧
      (∀ (block : Quotient common)
        (bits : caiFuPartitionPorts common block → Fin 2),
        caiFuGroupedPartitionFactor third common hthird
          factorThird block bits ≠ 0 →
          bits = alpha block ∨ bits = beta block) := by
  classical
  dsimp
  have hsupport : ∀ block : Quotient
      (caiFuCommonThreePrimitivePartitions first second third
        hfirstSecond hfirstThird hsecondThird),
      ∃ alpha beta : caiFuPartitionPorts
          (caiFuCommonThreePrimitivePartitions first second third
            hfirstSecond hfirstThird hsecondThird) block → Fin 2,
        (∀ port, alpha port ≠ beta port) ∧
        (∀ bits,
          caiFuGroupedPartitionFactor first
            (caiFuCommonThreePrimitivePartitions first second third
              hfirstSecond hfirstThird hsecondThird)
            (caiFuCommonThreePrimitivePartitions_containsFirst
              first second third hfirstSecond hfirstThird
                hsecondThird)
            factorFirst block bits ≠ 0 →
          bits = alpha ∨ bits = beta) ∧
        (∀ bits,
          caiFuGroupedPartitionFactor second
            (caiFuCommonThreePrimitivePartitions first second third
              hfirstSecond hfirstThird hsecondThird)
            (caiFuCommonThreePrimitivePartitions_containsSecond
              first second third hfirstSecond hfirstThird
                hsecondThird)
            factorSecond block bits ≠ 0 →
          bits = alpha ∨ bits = beta) ∧
        (∀ bits,
          caiFuGroupedPartitionFactor third
            (caiFuCommonThreePrimitivePartitions first second third
              hfirstSecond hfirstThird hsecondThird)
            (caiFuCommonThreePrimitivePartitions_containsThird
              first second third hfirstSecond hfirstThird
                hsecondThird)
            factorThird block bits ≠ 0 →
          bits = alpha ∨ bits = beta) := by
    intro block
    exact caiFuCommonThree_groupedSupport_of_pairwiseTypes
      first second third hfirstSecond hfirstThird
      hsecondThird factorFirst factorSecond factorThird
      hprimitiveFirst hprimitiveSecond hprimitiveThird
      htypeFirstSecond htypeFirstThird htypeSecondThird block
  choose alpha beta hpair using hsupport
  refine ⟨alpha, beta, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro block port
    exact (hpair block).1 port
  · intro bits
    exact caiFuRegroupedPartitionFactorization_eq
      first _
      (caiFuCommonThreePrimitivePartitions_containsFirst
        first second third hfirstSecond hfirstThird
          hsecondThird)
      tableFirst scalarFirst factorFirst hfactorFirst bits
  · intro bits
    exact caiFuRegroupedPartitionFactorization_eq
      second _
      (caiFuCommonThreePrimitivePartitions_containsSecond
        first second third hfirstSecond hfirstThird
          hsecondThird)
      tableSecond scalarSecond factorSecond hfactorSecond bits
  · intro bits
    exact caiFuRegroupedPartitionFactorization_eq
      third _
      (caiFuCommonThreePrimitivePartitions_containsThird
        first second third hfirstSecond hfirstThird
          hsecondThird)
      tableThird scalarThird factorThird hfactorThird bits
  · intro block bits hvalue
    exact (hpair block).2.1 bits hvalue
  · intro block bits hvalue
    exact (hpair block).2.2.1 bits hvalue
  · intro block bits hvalue
    exact (hpair block).2.2.2 bits hvalue

end SymPlGH.Bridge
