module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuPrimitivePresentation

/-!
# Symmetry of Cai–Fu compatible type

The pairwise common partition uses an ordered union in its
definition. Swapping the two primitive presentations changes that
syntax but not its port equivalence or factor-support conditions.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical

/-- Swapping the two primitive partitions leaves their common
equivalence relation unchanged. -/
theorem caiFuCommonTwoPrimitivePartitions_symm
    {Port : Type} (first second : Setoid Port)
    (hgeometry : CaiFuPrimitivePartitionsCompatible
      first second) :
    caiFuCommonTwoPrimitivePartitions second first
      (caiFuPrimitivePartitionsCompatible_symm
        first second hgeometry) =
    caiFuCommonTwoPrimitivePartitions first second
      hgeometry := by
  apply Setoid.ext
  intro start finish
  constructor
  · intro h
    rcases h with hsecond | hfirst | hfirst
    · exact Or.inr (Or.inl hsecond)
    · exact Or.inl hfirst
    · exact Or.inl hfirst
  · intro h
    rcases h with hfirst | hsecond | hsecond
    · exact Or.inr (Or.inl hfirst)
    · exact Or.inl hsecond
    · exact Or.inl hsecond

/-- Cai–Fu's pairwise primitive factor type is symmetric,
including the dependent quotient block and support witnesses. -/
theorem CaiFuPrimitiveFactorPairCompatible.symm
    {K Port : Type} [Field K] [Fintype Port]
    (first second : Setoid Port)
    (hgeometry : CaiFuPrimitivePartitionsCompatible
      first second)
    (factorFirst : (block : Quotient first) →
      (caiFuPartitionPorts first block → Fin 2) → K)
    (factorSecond : (block : Quotient second) →
      (caiFuPartitionPorts second block → Fin 2) → K)
    (htype : CaiFuPrimitiveFactorPairCompatible
      first second hgeometry factorFirst factorSecond) :
    CaiFuPrimitiveFactorPairCompatible second first
      (caiFuPrimitivePartitionsCompatible_symm
        first second hgeometry)
      factorSecond factorFirst := by
  let source := caiFuCommonTwoPrimitivePartitions
    first second hgeometry
  let target := caiFuCommonTwoPrimitivePartitions
    second first
      (caiFuPrimitivePartitionsCompatible_symm
        first second hgeometry)
  let Family : Setoid Port → Prop := fun common =>
    ∀ (hfirst : ∀ {a b : Port},
        first.r a b → common.r a b)
      (hsecond : ∀ {a b : Port},
        second.r a b → common.r a b)
      (block : Quotient common),
      ∃ alpha beta : caiFuPartitionPorts common block → Fin 2,
        (∀ port, alpha port ≠ beta port) ∧
        CaiFuFineFactorPairCompatible first common hfirst
          factorFirst block alpha beta ∧
        CaiFuFineFactorPairCompatible second common hsecond
          factorSecond block alpha beta
  have hsource : Family source := by
    intro hfirst hsecond block
    exact htype block
  have heq : source = target :=
    (caiFuCommonTwoPrimitivePartitions_symm
      first second hgeometry).symm
  have htarget : Family target := by
    exact heq ▸ hsource
  intro block
  obtain ⟨alpha, beta, hantipodal,
    hfirst, hsecond⟩ := htarget
      (caiFuCommonTwo_containsSecond second first
        (caiFuPrimitivePartitionsCompatible_symm
          first second hgeometry))
      (caiFuCommonTwo_containsFirst second first
        (caiFuPrimitivePartitionsCompatible_symm
          first second hgeometry))
      block
  exact ⟨alpha, beta, hantipodal,
    hsecond, hfirst⟩

/-- The source-facing compatible-type relation is symmetric. -/
theorem CaiFuCompatibleType.symm
    {K Port : Type} [Field K] [Fintype Port]
    {first second : (Port → Fin 2) → K}
    (hcompatible : CaiFuCompatibleType first second) :
    CaiFuCompatibleType second first := by
  obtain ⟨firstP, secondP, hgeometry, htype⟩ :=
    hcompatible
  exact ⟨secondP, firstP,
    caiFuPrimitivePartitionsCompatible_symm
      firstP.partition secondP.partition hgeometry,
    CaiFuPrimitiveFactorPairCompatible.symm
      firstP.partition secondP.partition hgeometry
      firstP.factor secondP.factor htype⟩

end SymPlGH.Bridge
