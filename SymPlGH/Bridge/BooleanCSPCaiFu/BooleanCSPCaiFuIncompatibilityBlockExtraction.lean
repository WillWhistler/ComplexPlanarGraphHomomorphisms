module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuWholeDiscreteDeletedMismatch
/-!
# Extracting a nontrivial incompatible common block

A singleton block of the pairwise common primitive partition is
automatically compatible for arbitrary factor tables: its two
Boolean assignments are the constant zero and constant one tables.
Consequently any failure of pairwise primitive factor compatibility
has a common block with at least two distinct physical ports.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical BigOperators

/-- On a singleton coarse block, the unique fine block is also a
singleton and every factor is compatible with the constant-zero and
constant-one antipodal patterns. -/
theorem caiFuFineFactorPairCompatible_of_singletonCoarse
    {K Port : Type} [Field K] [Fintype Port]
    (fine coarse : Setoid Port)
    (hcontains : ∀ {first second : Port},
      fine.r first second → coarse.r first second)
    (factor : (block : Quotient fine) →
      (caiFuPartitionPorts fine block → Fin 2) → K)
    (anchor : Port)
    (hsingle : ∀ port : Port,
      coarse.r anchor port → port = anchor) :
    CaiFuFineFactorPairCompatible fine coarse hcontains
      factor (Quotient.mk coarse anchor)
      (fun _ => 0) (fun _ => 1) := by
  right
  refine ⟨Quotient.mk fine anchor, rfl, ?_, ?_⟩
  · intro block hblock
    induction block using Quotient.inductionOn with
    | _ port =>
        have hrel : coarse.r anchor port :=
          Quotient.exact hblock.symm
        have heq := hsingle port hrel
        subst port
        rfl
  · intro fineBits _
    let pivot : caiFuPartitionPorts fine
        (Quotient.mk fine anchor) := ⟨anchor, rfl⟩
    have hbit : fineBits pivot = 0 ∨
        fineBits pivot = 1 := by
      omega
    rcases hbit with hzero | hone
    · left
      funext port
      have hrel : coarse.r anchor port.val :=
        hcontains (Quotient.exact port.property.symm)
      have heq : port.val = anchor := hsingle port.val hrel
      have hport : port = pivot := Subtype.ext heq
      simpa [hport] using hzero
    · right
      funext port
      have hrel : coarse.r anchor port.val :=
        hcontains (Quotient.exact port.property.symm)
      have heq : port.val = anchor := hsingle port.val hrel
      have hport : port = pivot := Subtype.ext heq
      simpa [hport] using hone

/-- A common block with two physical ports on which no antipodal
support pair satisfies both primitive fine-factor clauses. -/
def CaiFuIncompatibleCommonBlock
    {K Port : Type} [Field K] [Fintype Port]
    (first second : Setoid Port)
    (hgeometry : CaiFuPrimitivePartitionsCompatible first second)
    (firstFactor : (block : Quotient first) →
      (caiFuPartitionPorts first block → Fin 2) → K)
    (secondFactor : (block : Quotient second) →
      (caiFuPartitionPorts second block → Fin 2) → K)
    (block : Quotient
      (caiFuCommonTwoPrimitivePartitions
        first second hgeometry)) : Prop :=
  (∃ firstPort secondPort : caiFuPartitionPorts
      (caiFuCommonTwoPrimitivePartitions
        first second hgeometry) block,
    firstPort ≠ secondPort) ∧
  ¬ ∃ alpha beta : caiFuPartitionPorts
      (caiFuCommonTwoPrimitivePartitions
        first second hgeometry) block → Fin 2,
    (∀ port, alpha port ≠ beta port) ∧
    CaiFuFineFactorPairCompatible first
      (caiFuCommonTwoPrimitivePartitions
        first second hgeometry)
      (caiFuCommonTwo_containsFirst
        first second hgeometry)
      firstFactor block alpha beta ∧
    CaiFuFineFactorPairCompatible second
      (caiFuCommonTwoPrimitivePartitions
        first second hgeometry)
      (caiFuCommonTwo_containsSecond
        first second hgeometry)
      secondFactor block alpha beta

/-- A failure of pairwise primitive factor compatibility is witnessed
on a common block with at least two distinct physical ports. -/
theorem caiFuPrimitiveFactorPairCompatible_failure_nontrivialBlock
    {K Port : Type} [Field K] [Fintype Port]
    (first second : Setoid Port)
    (hgeometry : CaiFuPrimitivePartitionsCompatible first second)
    (firstFactor : (block : Quotient first) →
      (caiFuPartitionPorts first block → Fin 2) → K)
    (secondFactor : (block : Quotient second) →
      (caiFuPartitionPorts second block → Fin 2) → K)
    (hfailure : ¬ CaiFuPrimitiveFactorPairCompatible
      first second hgeometry firstFactor secondFactor) :
    ∃ block : Quotient
      (caiFuCommonTwoPrimitivePartitions
        first second hgeometry),
      CaiFuIncompatibleCommonBlock first second hgeometry
        firstFactor secondFactor block := by
  classical
  change ¬ ∀ block : Quotient
      (caiFuCommonTwoPrimitivePartitions
        first second hgeometry),
    ∃ alpha beta : caiFuPartitionPorts
      (caiFuCommonTwoPrimitivePartitions
        first second hgeometry) block → Fin 2,
      (∀ port, alpha port ≠ beta port) ∧
      CaiFuFineFactorPairCompatible first
        (caiFuCommonTwoPrimitivePartitions
          first second hgeometry)
        (caiFuCommonTwo_containsFirst
          first second hgeometry)
        firstFactor block alpha beta ∧
      CaiFuFineFactorPairCompatible second
        (caiFuCommonTwoPrimitivePartitions
          first second hgeometry)
        (caiFuCommonTwo_containsSecond
          first second hgeometry)
        secondFactor block alpha beta at hfailure
  obtain ⟨block, hbad⟩ := Classical.not_forall.mp hfailure
  refine ⟨block, ?_, hbad⟩
  by_contra hsmall
  induction block using Quotient.inductionOn with
  | _ anchor =>
      let common := caiFuCommonTwoPrimitivePartitions
        first second hgeometry
      have hsingle : ∀ port : Port,
          common.r anchor port → port = anchor := by
        intro port hrel
        by_contra hneq
        apply hsmall
        refine ⟨⟨anchor, rfl⟩,
          ⟨port, Quotient.sound
            (common.iseqv.symm hrel)⟩, ?_⟩
        intro heq
        exact hneq (congrArg Subtype.val heq).symm
      apply hbad
      refine ⟨(fun _ => 0), (fun _ => 1),
        (by intro _; exact (by decide : (0 : Fin 2) ≠ 1)),
        ?_, ?_⟩
      · exact caiFuFineFactorPairCompatible_of_singletonCoarse
          first common
          (caiFuCommonTwo_containsFirst
            first second hgeometry)
          firstFactor anchor hsingle
      · exact caiFuFineFactorPairCompatible_of_singletonCoarse
          second common
          (caiFuCommonTwo_containsSecond
            first second hgeometry)
          secondFactor anchor hsingle

/-- For specified primitive presentations of an incompatible pair,
compatible partition geometry forces a concrete nontrivial common
block where the fine-factor clauses fail. -/
theorem CaiFuCompatibleType.failure_nontrivialBlock
    {K Port : Type} [Field K] [Fintype Port]
    {firstTable secondTable : (Port → Fin 2) → K}
    (firstP : CaiFuPrimitivePresentation firstTable)
    (secondP : CaiFuPrimitivePresentation secondTable)
    (hgeometry : CaiFuPrimitivePartitionsCompatible
      firstP.partition secondP.partition)
    (hfailure : ¬ CaiFuCompatibleType
      firstTable secondTable) :
    ∃ block : Quotient
      (caiFuCommonTwoPrimitivePartitions
        firstP.partition secondP.partition hgeometry),
      CaiFuIncompatibleCommonBlock
        firstP.partition secondP.partition hgeometry
        firstP.factor secondP.factor block := by
  exact caiFuPrimitiveFactorPairCompatible_failure_nontrivialBlock
    firstP.partition secondP.partition hgeometry
    firstP.factor secondP.factor (by
      intro htype
      exact hfailure ⟨firstP, secondP, hgeometry, htype⟩)

/-- Every nontrivial pairwise common block is already a whole block
of at least one of the two primitive partitions. -/
theorem caiFuCommonTwo_nontrivialBlock_hasWholeSource
    {Port : Type}
    (first second : Setoid Port)
    (hgeometry : CaiFuPrimitivePartitionsCompatible first second)
    (block : Quotient
      (caiFuCommonTwoPrimitivePartitions
        first second hgeometry))
    (hports : ∃ firstPort secondPort : caiFuPartitionPorts
      (caiFuCommonTwoPrimitivePartitions
        first second hgeometry) block,
      firstPort ≠ secondPort) :
    CaiFuWholeFineBlock first
      (caiFuCommonTwoPrimitivePartitions
        first second hgeometry)
      (caiFuCommonTwo_containsFirst
        first second hgeometry) block ∨
    CaiFuWholeFineBlock second
      (caiFuCommonTwoPrimitivePartitions
        first second hgeometry)
      (caiFuCommonTwo_containsSecond
        first second hgeometry) block := by
  rcases caiFuCommonThree_nontrivialBlock_hasWholeSource
    first second second hgeometry hgeometry
    (caiFuPrimitivePartitionsCompatible_refl second)
    block hports with hfirst | hsecond | hthird
  · exact Or.inl hfirst
  · exact Or.inr hsecond
  · exact Or.inr hthird

/-- A presentation-independent type failure with compatible
primitive geometry has a concrete bad nontrivial block, whole on
one of its two sides. -/
theorem CaiFuCompatibleType.failure_wholeSource
    {K Port : Type} [Field K] [Fintype Port]
    {firstTable secondTable : (Port → Fin 2) → K}
    (firstP : CaiFuPrimitivePresentation firstTable)
    (secondP : CaiFuPrimitivePresentation secondTable)
    (hgeometry : CaiFuPrimitivePartitionsCompatible
      firstP.partition secondP.partition)
    (hfailure : ¬ CaiFuCompatibleType
      firstTable secondTable) :
    ∃ block : Quotient
      (caiFuCommonTwoPrimitivePartitions
        firstP.partition secondP.partition hgeometry),
      CaiFuIncompatibleCommonBlock
        firstP.partition secondP.partition hgeometry
        firstP.factor secondP.factor block ∧
      (CaiFuWholeFineBlock firstP.partition
        (caiFuCommonTwoPrimitivePartitions
          firstP.partition secondP.partition hgeometry)
        (caiFuCommonTwo_containsFirst
          firstP.partition secondP.partition hgeometry)
        block ∨
      CaiFuWholeFineBlock secondP.partition
        (caiFuCommonTwoPrimitivePartitions
          firstP.partition secondP.partition hgeometry)
        (caiFuCommonTwo_containsSecond
          firstP.partition secondP.partition hgeometry)
        block) := by
  obtain ⟨block, hbad⟩ :=
    CaiFuCompatibleType.failure_nontrivialBlock
      firstP secondP hgeometry hfailure
  exact ⟨block, hbad,
    caiFuCommonTwo_nontrivialBlock_hasWholeSource
      firstP.partition secondP.partition hgeometry
      block hbad.1⟩

end SymPlGH.Bridge
