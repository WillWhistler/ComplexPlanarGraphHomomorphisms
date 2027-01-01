module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuSingletonProductPinExtraction

/-!
# From grouped antipodal support to singleton pinning

On a coarse block split into singleton primitive factors, a
nonzero grouped product supported in an antipodal pair forces every
fine unary factor to be pinned coherently to one pair member. This
is the converse direction needed to extract an outside witness from
a bad whole-versus-discrete common block.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical BigOperators

/-- Under discrete fine geometry and a nonzero grouped value,
antipodal support of the grouped factor implies the primitive
singleton-pin clause of Cai–Fu Definition 2.24. -/
theorem caiFuFineFactorPairCompatible_discrete_of_groupedSupport
    {K Port : Type} [Field K] [Fintype Port]
    (fine coarse : Setoid Port)
    (hcontains : ∀ {first second : Port},
      fine.r first second → coarse.r first second)
    (factor : (block : Quotient fine) →
      (caiFuPartitionPorts fine block → Fin 2) → K)
    (coarseBlock : Quotient coarse)
    (hdiscrete : CaiFuDiscreteOnBlock
      fine coarse coarseBlock)
    (hports : ∃ first second : caiFuPartitionPorts
      coarse coarseBlock, first ≠ second)
    (alpha beta : caiFuPartitionPorts coarse
      coarseBlock → Fin 2)
    (hantipodal : ∀ port, alpha port ≠ beta port)
    (hsupport : ∀ bits,
      caiFuGroupedPartitionFactor fine coarse hcontains
        factor coarseBlock bits ≠ 0 →
      bits = alpha ∨ bits = beta)
    (hnonzero : ∃ bits,
      caiFuGroupedPartitionFactor fine coarse hcontains
        factor coarseBlock bits ≠ 0) :
    CaiFuFineFactorPairCompatible fine coarse hcontains
      factor coarseBlock alpha beta := by
  classical
  let unary : caiFuPartitionPorts coarse coarseBlock →
      Fin 2 → K :=
    fun port state =>
      factor (Quotient.mk fine port.val) (fun _ => state)
  have hproductSupport : ∀ bits,
      caiFuSingletonFactorProduct unary bits ≠ 0 →
        bits = alpha ∨ bits = beta := by
    intro bits hvalue
    apply hsupport bits
    rw [caiFuGroupedPartitionFactor_eq_singletonProduct
      fine coarse hcontains factor coarseBlock hdiscrete]
    exact hvalue
  have hproductNonzero : ∃ bits,
      caiFuSingletonFactorProduct unary bits ≠ 0 := by
    obtain ⟨bits, hvalue⟩ := hnonzero
    refine ⟨bits, ?_⟩
    rw [caiFuGroupedPartitionFactor_eq_singletonProduct
      fine coarse hcontains factor coarseBlock hdiscrete]
      at hvalue
    exact hvalue
  obtain ⟨pinned, hpair, hpin⟩ :=
    caiFuSingletonFactorProduct_antipodalSupport_pinned
      unary alpha beta hantipodal hports
      hproductSupport hproductNonzero
  left
  refine ⟨pinned, hpair, ?_⟩
  intro fineBlock hblock fineBits hvalue finePort
  let coarsePort := caiFuFinePortToCoarsePort
    fine coarse hcontains fineBlock coarseBlock
      hblock finePort
  have hconstant : fineBits =
      fun _ => fineBits finePort := by
    funext current
    have hrel : fine.r finePort.val current.val :=
      Quotient.exact
        (finePort.property.trans current.property.symm)
    have heqVal : finePort.val = current.val :=
      hdiscrete finePort.val current.val
        coarsePort.property hrel
    have heqPort : current = finePort :=
      Subtype.ext heqVal.symm
    exact congrArg fineBits heqPort
  have hlocal : unary coarsePort
      (fineBits finePort) ≠ 0 := by
    have hblockFine :
        Quotient.mk fine coarsePort.val =
          fineBlock := finePort.property
    change factor (Quotient.mk fine coarsePort.val)
      (fun _ => fineBits finePort) ≠ 0
    rw [hblockFine, ← hconstant]
    exact hvalue
  exact hpin coarsePort (fineBits finePort) hlocal

/-- Every grouped factor of a nonzero primitive presentation has a
nonzero local value, regardless of the chosen coarsening. -/
theorem CaiFuPrimitivePresentation.groupedFactor_nonzero
    {K Port : Type} [Field K] [Fintype Port]
    {table : (Port → Fin 2) → K}
    (presentation : CaiFuPrimitivePresentation table)
    (coarse : Setoid Port)
    (hcontains : ∀ {first second : Port},
      presentation.partition.r first second →
        coarse.r first second)
    (hnonzero : ∃ bits, table bits ≠ 0)
    (block : Quotient coarse) :
    ∃ bits, caiFuGroupedPartitionFactor
      presentation.partition coarse hcontains
        presentation.factor block bits ≠ 0 := by
  exact caiFuCommonPartition_factorNonzero
    coarse table presentation.scalar
    (caiFuGroupedPartitionFactor
      presentation.partition coarse hcontains
      presentation.factor)
    (fun bits =>
      caiFuRegroupedPartitionFactorization_eq
        presentation.partition coarse hcontains
        table presentation.scalar presentation.factor
        presentation.table_eq bits)
    hnonzero block

end SymPlGH.Bridge
