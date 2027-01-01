module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuPrimitivePresentation

/-!
# Cai–Fu Lemma 2.25 at signature level

Primitive presentations of a nonzero table have a unique port
partition and uniquely determined factor supports. Thus three
pairwise compatible signature types can use one consistent triple of
presentations. The checked presentation-level common refinement then
gives an exact factorization of all three tables on one partition,
with a shared antipodal support pair on every block.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical BigOperators

/-- Three Boolean tables admit a common partition and exact factor
products, with each triple of local factors supported within the
same pointwise antipodal pair. -/
def CaiFuCommonAntipodalFactorization
    {K Port : Type} [Field K] [Fintype Port]
    (first second third : (Port → Fin 2) → K) : Prop :=
  ∃ (partition : Setoid Port)
    (scalarFirst scalarSecond scalarThird : K)
    (factorFirst factorSecond factorThird :
      (block : Quotient partition) →
        (caiFuPartitionPorts partition block → Fin 2) → K),
    (∀ bits : Port → Fin 2,
      first bits = scalarFirst *
        ∏ block : Quotient partition,
          factorFirst block (fun port => bits port.val)) ∧
    (∀ bits : Port → Fin 2,
      second bits = scalarSecond *
        ∏ block : Quotient partition,
          factorSecond block (fun port => bits port.val)) ∧
    (∀ bits : Port → Fin 2,
      third bits = scalarThird *
        ∏ block : Quotient partition,
          factorThird block (fun port => bits port.val)) ∧
    (∀ block : Quotient partition,
      ∃ alpha beta : caiFuPartitionPorts
          partition block → Fin 2,
        (∀ port, alpha port ≠ beta port) ∧
        (∀ bits, factorFirst block bits ≠ 0 →
          bits = alpha ∨ bits = beta) ∧
        (∀ bits, factorSecond block bits ≠ 0 →
          bits = alpha ∨ bits = beta) ∧
        (∀ bits, factorThird block bits ≠ 0 →
          bits = alpha ∨ bits = beta))

/-- Cai–Fu Lemma 2.25 for nonzero Boolean signature tables, with
compatible type defined from primitive presentations. The choices
made in the three pairwise comparisons are reconciled using
primitive-partition and factor-support uniqueness. -/
theorem caiFuCompatibleTypes_commonAntipodalFactorization
    {K Port : Type} [Field K] [Fintype Port]
    (first second third : (Port → Fin 2) → K)
    (hfirstNonzero : ∃ bits, first bits ≠ 0)
    (hsecondNonzero : ∃ bits, second bits ≠ 0)
    (hthirdNonzero : ∃ bits, third bits ≠ 0)
    (hfirstSecond : CaiFuCompatibleType first second)
    (hfirstThird : CaiFuCompatibleType first third)
    (hsecondThird : CaiFuCompatibleType second third) :
    CaiFuCommonAntipodalFactorization
      first second third := by
  classical
  obtain ⟨firstPresentation, secondPresentation,
    hgeometryFirstSecond, htypeFirstSecond⟩ :=
    hfirstSecond
  have hfirstThirdCompat := hfirstThird
  obtain ⟨_, thirdPresentation, _, _⟩ :=
    hfirstThird
  obtain ⟨hgeometryFirstThird, htypeFirstThird⟩ :=
    CaiFuCompatibleType.on_presentations
      first third hfirstNonzero hthirdNonzero
      hfirstThirdCompat firstPresentation thirdPresentation
  obtain ⟨hgeometrySecondThird, htypeSecondThird⟩ :=
    CaiFuCompatibleType.on_presentations
      second third hsecondNonzero hthirdNonzero
      hsecondThird secondPresentation thirdPresentation
  obtain ⟨alpha, beta, hantipodal,
    hvalueFirst, hvalueSecond, hvalueThird,
    hsupportFirst, hsupportSecond,
    hsupportThird⟩ :=
    caiFuThreePrimitiveFactorizations_commonRefinement
      firstPresentation.partition
      secondPresentation.partition
      thirdPresentation.partition
      hgeometryFirstSecond hgeometryFirstThird
      hgeometrySecondThird
      first second third
      firstPresentation.scalar
      secondPresentation.scalar
      thirdPresentation.scalar
      firstPresentation.factor
      secondPresentation.factor
      thirdPresentation.factor
      firstPresentation.table_eq
      secondPresentation.table_eq
      thirdPresentation.table_eq
      firstPresentation.nontrivial_anchor
      secondPresentation.nontrivial_anchor
      thirdPresentation.nontrivial_anchor
      htypeFirstSecond htypeFirstThird htypeSecondThird
  let common := caiFuCommonThreePrimitivePartitions
    firstPresentation.partition
    secondPresentation.partition
    thirdPresentation.partition
    hgeometryFirstSecond hgeometryFirstThird
    hgeometrySecondThird
  let firstFactor := caiFuGroupedPartitionFactor
    firstPresentation.partition common
    (caiFuCommonThreePrimitivePartitions_containsFirst
      firstPresentation.partition
      secondPresentation.partition
      thirdPresentation.partition
      hgeometryFirstSecond hgeometryFirstThird
      hgeometrySecondThird)
    firstPresentation.factor
  let secondFactor := caiFuGroupedPartitionFactor
    secondPresentation.partition common
    (caiFuCommonThreePrimitivePartitions_containsSecond
      firstPresentation.partition
      secondPresentation.partition
      thirdPresentation.partition
      hgeometryFirstSecond hgeometryFirstThird
      hgeometrySecondThird)
    secondPresentation.factor
  let thirdFactor := caiFuGroupedPartitionFactor
    thirdPresentation.partition common
    (caiFuCommonThreePrimitivePartitions_containsThird
      firstPresentation.partition
      secondPresentation.partition
      thirdPresentation.partition
      hgeometryFirstSecond hgeometryFirstThird
      hgeometrySecondThird)
    thirdPresentation.factor
  refine ⟨common,
    firstPresentation.scalar,
    secondPresentation.scalar,
    thirdPresentation.scalar,
    firstFactor, secondFactor, thirdFactor,
    hvalueFirst, hvalueSecond, hvalueThird, ?_⟩
  intro block
  exact ⟨alpha block, beta block,
    hantipodal block,
    hsupportFirst block,
    hsupportSecond block,
    hsupportThird block⟩

end SymPlGH.Bridge
