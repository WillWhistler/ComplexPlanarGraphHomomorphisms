module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuPrimitiveSupportProjection

/-!
# Semantic invariant of Cai–Fu primitive port partitions

Two ports are support-coupled when both can change and every pair of
nonzero table assignments changes them together. Such ports must
belong to the same block in *any* nonzero tensor factorization:
otherwise one can replace one block while leaving the other fixed.
For primitive generalized-equality factors the converse also holds,
which makes the partition independent of a chosen presentation.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical BigOperators

/-- A table-intrinsic relation: equal ports, or two flexible ports
that always change together across nonzero assignments. -/
def CaiFuSupportCoupledPort
    {K Port : Type} [Zero K]
    (table : (Port → Fin 2) → K)
    (first second : Port) : Prop :=
  first = second ∨
    (∃ bits other : Port → Fin 2,
      table bits ≠ 0 ∧ table other ≠ 0 ∧
      bits first ≠ other first) ∧
    (∀ bits other : Port → Fin 2,
      table bits ≠ 0 → table other ≠ 0 →
      (bits first ≠ other first ↔
        bits second ≠ other second))

/-- Support-coupled distinct ports cannot lie in different blocks
of any nonzero tensor factorization. The proof changes the first
block to a second supported local assignment while freezing all
other blocks at the first global assignment. -/
theorem caiFuSupportCoupledPort_partitionRelated
    {K Port : Type} [Field K] [Fintype Port]
    (partition : Setoid Port)
    (table : (Port → Fin 2) → K)
    (scalar : K)
    (factor : (block : Quotient partition) →
      (caiFuPartitionPorts partition block → Fin 2) → K)
    (hfactor : ∀ bits : Port → Fin 2,
      table bits = scalar *
        ∏ block : Quotient partition,
          factor block (fun port => bits port.val))
    (hnonzero : ∃ bits : Port → Fin 2,
      table bits ≠ 0)
    (first second : Port)
    (hcoupled : CaiFuSupportCoupledPort table
      first second) :
    partition.r first second := by
  classical
  rcases hcoupled with hsame |
    ⟨⟨bits, other, hbits, hother, hchange⟩,
      hchangeTogether⟩
  · subst second
    exact partition.iseqv.refl first
  by_contra hnotRelated
  let block : Quotient partition :=
    Quotient.mk partition first
  have hsecondOutside :
      Quotient.mk partition second ≠ block := by
    intro hsame
    exact hnotRelated (Quotient.exact hsame.symm)
  let localBits : caiFuPartitionPorts partition block →
      Fin 2 := fun port => other port.val
  have hlocalNonzero : factor block localBits ≠ 0 := by
    apply (caiFuPrimitiveFactor_support_iff_globalProjection
      partition table scalar factor hfactor hnonzero
      block localBits).mpr
    exact ⟨other, hother, fun _ => rfl⟩
  let changed := caiFuReplacePartitionBlock
    partition block bits localBits
  have hchanged : table changed ≠ 0 :=
    caiFuReplacePartitionBlock_nonzero
      partition table scalar factor hfactor
      bits hbits block localBits hlocalNonzero
  have hfirstValue : changed first = other first := by
    exact caiFuReplacePartitionBlock_on
      partition block bits localBits
        (⟨first, rfl⟩ :
          caiFuPartitionPorts partition block)
  have hsecondValue : changed second = bits second := by
    simp [changed, caiFuReplacePartitionBlock,
      hsecondOutside]
  have hcoupledChange :=
    (hchangeTogether bits changed hbits hchanged).mp
      (by simpa [hfirstValue] using hchange)
  exact hcoupledChange hsecondValue.symm

/-- Assignments in an antipodal two-point support set change at any
two ports simultaneously. -/
theorem caiFuAntipodalAssignments_changeTogether
    {Port : Type}
    (alpha beta : Port → Fin 2)
    (hantipodal : ∀ port, alpha port ≠ beta port)
    (firstBits secondBits : Port → Fin 2)
    (hfirst : firstBits = alpha ∨ firstBits = beta)
    (hsecond : secondBits = alpha ∨ secondBits = beta)
    (firstPort secondPort : Port) :
    (firstBits firstPort ≠ secondBits firstPort ↔
      firstBits secondPort ≠ secondBits secondPort) := by
  rcases hfirst with rfl | rfl <;>
    rcases hsecond with rfl | rfl
  · simp
  · simp [hantipodal]
  · exact ⟨fun _ => (hantipodal secondPort).symm,
      fun _ => (hantipodal firstPort).symm⟩
  · simp

/-- If two distinct ports lie in one primitive generalized-equality
block, the table changes them together. The factor's two antipodal
nonzero entries supply witnesses that both ports really vary. -/
theorem caiFuPartitionRelated_supportCoupledPort
    {K Port : Type} [Field K] [Fintype Port]
    (partition : Setoid Port)
    (table : (Port → Fin 2) → K)
    (scalar : K)
    (factor : (block : Quotient partition) →
      (caiFuPartitionPorts partition block → Fin 2) → K)
    (hfactor : ∀ bits : Port → Fin 2,
      table bits = scalar *
        ∏ block : Quotient partition,
          factor block (fun port => bits port.val))
    (hnonzero : ∃ bits : Port → Fin 2,
      table bits ≠ 0)
    (hprimitive : ∀ block : Quotient partition,
      (∃ (firstPort secondPort : caiFuPartitionPorts
          partition block), firstPort ≠ secondPort) →
      CaiFuAntipodalTwoPointAnchor (factor block))
    (first second : Port)
    (hrelated : partition.r first second) :
    CaiFuSupportCoupledPort table first second := by
  classical
  by_cases hsame : first = second
  · exact Or.inl hsame
  right
  let block : Quotient partition :=
    Quotient.mk partition first
  let firstPort : caiFuPartitionPorts partition block :=
    ⟨first, rfl⟩
  let secondPort : caiFuPartitionPorts partition block :=
    ⟨second, (Quotient.sound hrelated).symm⟩
  have hports : ∃ (port other :
      caiFuPartitionPorts partition block),
      port ≠ other := by
    refine ⟨firstPort, secondPort, ?_⟩
    intro hport
    exact hsame (congrArg Subtype.val hport)
  obtain ⟨alpha, beta, hantipodal, _, hα, hβ,
    hsupport⟩ := hprimitive block hports
  have halphaGlobal :=
    (caiFuPrimitiveFactor_support_iff_globalProjection
      partition table scalar factor hfactor hnonzero
      block alpha).mp hα
  have hbetaGlobal :=
    (caiFuPrimitiveFactor_support_iff_globalProjection
      partition table scalar factor hfactor hnonzero
      block beta).mp hβ
  obtain ⟨firstBits, hfirstNonzero,
    hfirstRestriction⟩ := halphaGlobal
  obtain ⟨secondBits, hsecondNonzero,
    hsecondRestriction⟩ := hbetaGlobal
  constructor
  · refine ⟨firstBits, secondBits,
      hfirstNonzero, hsecondNonzero, ?_⟩
    have hαport := hfirstRestriction firstPort
    have hβport := hsecondRestriction firstPort
    simpa [firstPort, hαport, hβport] using
      hantipodal firstPort
  · intro bits other hbits hother
    let localBits : caiFuPartitionPorts partition block →
        Fin 2 := fun port => bits port.val
    let localOther : caiFuPartitionPorts partition block →
        Fin 2 := fun port => other port.val
    have hlocalBits : factor block localBits ≠ 0 := by
      apply (caiFuPrimitiveFactor_support_iff_globalProjection
        partition table scalar factor hfactor hnonzero
        block localBits).mpr
      exact ⟨bits, hbits, fun _ => rfl⟩
    have hlocalOther : factor block localOther ≠ 0 := by
      apply (caiFuPrimitiveFactor_support_iff_globalProjection
        partition table scalar factor hfactor hnonzero
        block localOther).mpr
      exact ⟨other, hother, fun _ => rfl⟩
    have hchange := caiFuAntipodalAssignments_changeTogether
      alpha beta hantipodal localBits localOther
      (hsupport localBits hlocalBits)
      (hsupport localOther hlocalOther)
      firstPort secondPort
    exact hchange

/-- The primitive port partition of a nonzero table is unique. Both
decompositions induce exactly the table-intrinsic support-coupling
relation on physical ports. -/
theorem caiFuPrimitivePortPartitions_unique
    {K Port : Type} [Field K] [Fintype Port]
    (first second : Setoid Port)
    (table : (Port → Fin 2) → K)
    (scalarFirst scalarSecond : K)
    (factorFirst : (block : Quotient first) →
      (caiFuPartitionPorts first block → Fin 2) → K)
    (factorSecond : (block : Quotient second) →
      (caiFuPartitionPorts second block → Fin 2) → K)
    (hfactorFirst : ∀ bits : Port → Fin 2,
      table bits = scalarFirst *
        ∏ block : Quotient first,
          factorFirst block (fun port => bits port.val))
    (hfactorSecond : ∀ bits : Port → Fin 2,
      table bits = scalarSecond *
        ∏ block : Quotient second,
          factorSecond block (fun port => bits port.val))
    (hnonzero : ∃ bits : Port → Fin 2,
      table bits ≠ 0)
    (hprimitiveFirst : ∀ block : Quotient first,
      (∃ (firstPort secondPort : caiFuPartitionPorts
          first block), firstPort ≠ secondPort) →
      CaiFuAntipodalTwoPointAnchor (factorFirst block))
    (hprimitiveSecond : ∀ block : Quotient second,
      (∃ (firstPort secondPort : caiFuPartitionPorts
          second block), firstPort ≠ secondPort) →
      CaiFuAntipodalTwoPointAnchor (factorSecond block)) :
    first = second := by
  apply Setoid.ext
  intro port other
  constructor
  · intro hrelated
    apply caiFuSupportCoupledPort_partitionRelated
      second table scalarSecond factorSecond
        hfactorSecond hnonzero port other
    exact caiFuPartitionRelated_supportCoupledPort
      first table scalarFirst factorFirst hfactorFirst
        hnonzero hprimitiveFirst port other hrelated
  · intro hrelated
    apply caiFuSupportCoupledPort_partitionRelated
      first table scalarFirst factorFirst
        hfactorFirst hnonzero port other
    exact caiFuPartitionRelated_supportCoupledPort
      second table scalarSecond factorSecond hfactorSecond
        hnonzero hprimitiveSecond port other hrelated

/-- Once the primitive partition is fixed, every factor's support
is uniquely determined by the global table. Scalar differences
between decompositions do not affect pairwise compatible type. -/
theorem caiFuPrimitiveFactors_support_unique
    {K Port : Type} [Field K] [Fintype Port]
    (partition : Setoid Port)
    (table : (Port → Fin 2) → K)
    (scalarFirst scalarSecond : K)
    (factorFirst factorSecond :
      (block : Quotient partition) →
        (caiFuPartitionPorts partition block → Fin 2) → K)
    (hfactorFirst : ∀ bits : Port → Fin 2,
      table bits = scalarFirst *
        ∏ block : Quotient partition,
          factorFirst block (fun port => bits port.val))
    (hfactorSecond : ∀ bits : Port → Fin 2,
      table bits = scalarSecond *
        ∏ block : Quotient partition,
          factorSecond block (fun port => bits port.val))
    (hnonzero : ∃ bits : Port → Fin 2,
      table bits ≠ 0)
    (block : Quotient partition)
    (bits : caiFuPartitionPorts partition block → Fin 2) :
    factorFirst block bits ≠ 0 ↔
      factorSecond block bits ≠ 0 := by
  rw [caiFuPrimitiveFactor_support_iff_globalProjection
      partition table scalarFirst factorFirst
        hfactorFirst hnonzero block bits,
    caiFuPrimitiveFactor_support_iff_globalProjection
      partition table scalarSecond factorSecond
        hfactorSecond hnonzero block bits]

end SymPlGH.Bridge
