module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuPairwiseTripleCompatibility

/-!
# Cai–Fu Lemma 2.25 support from the original pairwise types

Each non-singleton triple common block is whole in one source
primitive partition. The two Definition 2.24 comparisons involving
that source give support envelopes on their pairwise common blocks.
Exact factor transport moves both envelopes to the triple block,
where the source's two-point factor aligns them. Singleton common
blocks have only two Boolean assignments. This proves the support
part of Lemma 2.25 from the actual pairwise type premises.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical BigOperators

/-- Pairwise primitive type compatibility on the three original
pairs gives one common two-point support envelope on every block of
the triple common partition. -/
theorem caiFuCommonThree_groupedSupport_of_pairwiseTypes
    {K Port : Type} [Field K] [Fintype Port]
    (first second third : Setoid Port)
    (hfirstSecond : CaiFuPrimitivePartitionsCompatible
      first second)
    (hfirstThird : CaiFuPrimitivePartitionsCompatible
      first third)
    (hsecondThird : CaiFuPrimitivePartitionsCompatible
      second third)
    (factorFirst : (block : Quotient first) →
      (caiFuPartitionPorts first block → Fin 2) → K)
    (factorSecond : (block : Quotient second) →
      (caiFuPartitionPorts second block → Fin 2) → K)
    (factorThird : (block : Quotient third) →
      (caiFuPartitionPorts third block → Fin 2) → K)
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
      second third hsecondThird factorSecond factorThird)
    (block : Quotient
      (caiFuCommonThreePrimitivePartitions
        first second third hfirstSecond hfirstThird
          hsecondThird)) :
    ∃ alpha beta : caiFuPartitionPorts
        (caiFuCommonThreePrimitivePartitions
          first second third hfirstSecond hfirstThird
            hsecondThird) block → Fin 2,
      (∀ port, alpha port ≠ beta port) ∧
      (∀ bits,
        caiFuGroupedPartitionFactor first
          (caiFuCommonThreePrimitivePartitions
            first second third hfirstSecond hfirstThird
              hsecondThird)
          (caiFuCommonThreePrimitivePartitions_containsFirst
            first second third hfirstSecond hfirstThird
              hsecondThird)
          factorFirst block bits ≠ 0 →
        bits = alpha ∨ bits = beta) ∧
      (∀ bits,
        caiFuGroupedPartitionFactor second
          (caiFuCommonThreePrimitivePartitions
            first second third hfirstSecond hfirstThird
              hsecondThird)
          (caiFuCommonThreePrimitivePartitions_containsSecond
            first second third hfirstSecond hfirstThird
              hsecondThird)
          factorSecond block bits ≠ 0 →
        bits = alpha ∨ bits = beta) ∧
      (∀ bits,
        caiFuGroupedPartitionFactor third
          (caiFuCommonThreePrimitivePartitions
            first second third hfirstSecond hfirstThird
              hsecondThird)
          (caiFuCommonThreePrimitivePartitions_containsThird
            first second third hfirstSecond hfirstThird
              hsecondThird)
          factorThird block bits ≠ 0 →
        bits = alpha ∨ bits = beta) := by
  classical
  let common := caiFuCommonThreePrimitivePartitions
    first second third hfirstSecond hfirstThird hsecondThird
  let hfirst : ∀ {left right : Port},
      first.r left right → common.r left right :=
    caiFuCommonThreePrimitivePartitions_containsFirst
      first second third hfirstSecond hfirstThird hsecondThird
  let hsecond : ∀ {left right : Port},
      second.r left right → common.r left right :=
    caiFuCommonThreePrimitivePartitions_containsSecond
      first second third hfirstSecond hfirstThird hsecondThird
  let hthird : ∀ {left right : Port},
      third.r left right → common.r left right :=
    caiFuCommonThreePrimitivePartitions_containsThird
      first second third hfirstSecond hfirstThird hsecondThird
  let firstGrouped := caiFuGroupedPartitionFactor
    first common hfirst factorFirst block
  let secondGrouped := caiFuGroupedPartitionFactor
    second common hsecond factorSecond block
  let thirdGrouped := caiFuGroupedPartitionFactor
    third common hthird factorThird block
  by_cases hports : ∃ (anchor witness :
      caiFuPartitionPorts common block),
      anchor ≠ witness
  · rcases caiFuCommonThree_nontrivialBlock_hasWholeSource
      first second third hfirstSecond hfirstThird
        hsecondThird block hports with
      hwholeFirst | hwholeSecond | hwholeThird
    · have hanchor : CaiFuAntipodalTwoPointAnchor firstGrouped :=
        caiFuWholeFineBlock_antipodalAnchor_of_nontrivial
          first common hfirst factorFirst block
          hwholeFirst hports hprimitiveFirst
      have hpair12 : CaiFuPairSupport
          firstGrouped secondGrouped := by
        exact caiFuPrimitiveFactorPairSupport_of_sourceWhole
          first second common hfirstSecond
          (caiFuCommonTwoFirstSecond_refinesThree
            first second third hfirstSecond hfirstThird
              hsecondThird)
          factorFirst factorSecond htypeFirstSecond block
          (Or.inl hwholeFirst)
      have hpair13 : CaiFuPairSupport
          firstGrouped thirdGrouped := by
        exact caiFuPrimitiveFactorPairSupport_of_sourceWhole
          first third common hfirstThird
          (caiFuCommonTwoFirstThird_refinesThree
            first second third hfirstSecond hfirstThird
              hsecondThird)
          factorFirst factorThird htypeFirstThird block
          (Or.inl hwholeFirst)
      obtain ⟨alpha, beta, hantipodal, hne, hα, hβ,
        hsupport⟩ :=
        hanchor
      exact ⟨alpha, beta, hantipodal,
        caiFuPairwiseTwoPointSupport_alignOnAnchor
          firstGrouped secondGrouped thirdGrouped
          alpha beta hne hα hβ hsupport hpair12 hpair13⟩
    · have hanchor : CaiFuAntipodalTwoPointAnchor secondGrouped :=
        caiFuWholeFineBlock_antipodalAnchor_of_nontrivial
          second common hsecond factorSecond block
          hwholeSecond hports hprimitiveSecond
      have hpair12 : CaiFuPairSupport
          firstGrouped secondGrouped := by
        exact caiFuPrimitiveFactorPairSupport_of_sourceWhole
          first second common hfirstSecond
          (caiFuCommonTwoFirstSecond_refinesThree
            first second third hfirstSecond hfirstThird
              hsecondThird)
          factorFirst factorSecond htypeFirstSecond block
          (Or.inr hwholeSecond)
      have hpair23 : CaiFuPairSupport
          secondGrouped thirdGrouped := by
        exact caiFuPrimitiveFactorPairSupport_of_sourceWhole
          second third common hsecondThird
          (caiFuCommonTwoSecondThird_refinesThree
            first second third hfirstSecond hfirstThird
              hsecondThird)
          factorSecond factorThird htypeSecondThird block
          (Or.inl hwholeSecond)
      obtain ⟨alpha, beta, hantipodal, hne, hα, hβ,
        hsupport⟩ :=
        hanchor
      obtain ⟨hs, hf, ht⟩ :=
        caiFuPairwiseTwoPointSupport_alignOnAnchor
          secondGrouped firstGrouped thirdGrouped
          alpha beta hne hα hβ hsupport
          hpair12.symm hpair23
      exact ⟨alpha, beta, hantipodal, hf, hs, ht⟩
    · have hanchor : CaiFuAntipodalTwoPointAnchor thirdGrouped :=
        caiFuWholeFineBlock_antipodalAnchor_of_nontrivial
          third common hthird factorThird block
          hwholeThird hports hprimitiveThird
      have hpair13 : CaiFuPairSupport
          firstGrouped thirdGrouped := by
        exact caiFuPrimitiveFactorPairSupport_of_sourceWhole
          first third common hfirstThird
          (caiFuCommonTwoFirstThird_refinesThree
            first second third hfirstSecond hfirstThird
              hsecondThird)
          factorFirst factorThird htypeFirstThird block
          (Or.inr hwholeThird)
      have hpair23 : CaiFuPairSupport
          secondGrouped thirdGrouped := by
        exact caiFuPrimitiveFactorPairSupport_of_sourceWhole
          second third common hsecondThird
          (caiFuCommonTwoSecondThird_refinesThree
            first second third hfirstSecond hfirstThird
              hsecondThird)
          factorSecond factorThird htypeSecondThird block
          (Or.inr hwholeThird)
      obtain ⟨alpha, beta, hantipodal, hne, hα, hβ,
        hsupport⟩ :=
        hanchor
      obtain ⟨ht, hf, hs⟩ :=
        caiFuPairwiseTwoPointSupport_alignOnAnchor
          thirdGrouped firstGrouped secondGrouped
          alpha beta hne hα hβ hsupport
          hpair13.symm hpair23.symm
      exact ⟨alpha, beta, hantipodal, hf, hs, ht⟩
  · obtain ⟨alpha, beta, hantipodal, hsmall⟩ :=
      caiFuSingletonPartitionBlock_assignments_two
        common block hports
    exact ⟨alpha, beta, hantipodal,
      fun bits _ => hsmall bits,
      fun bits _ => hsmall bits,
      fun bits _ => hsmall bits⟩

end SymPlGH.Bridge
