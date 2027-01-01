module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuProductContractionClosure
/-!
# Zero-weight compatibility for small selected primitive blocks

The zero-weight case of Cai–Fu Lemma 3.4 has two elementary selected
block sizes. A singleton block disappears under contraction. A block
with two physical ports leaves one unary factor. In either case the
explicit restricted primitive partition is the same for zero and
nonzero weights, so their local support envelopes establish
compatible type.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical BigOperators

/-- All unary contractions of a primitive table at a singleton
selected block have compatible type, including a cancelling weight. -/
theorem CaiFuPrimitivePresentation.singletonBlock_weightsCompatible
    {K Port : Type} [Field K] [Fintype Port]
    {table : (Port → Fin 2) → K}
    (presentation : CaiFuPrimitivePresentation table)
    (removed : Port)
    (hsingleton : ∀ port : Port,
      presentation.partition.r removed port →
        port = removed)
    (firstWeight secondWeight : K) :
    CaiFuCompatibleType
      (caiFuDeletePortUnary table removed firstWeight)
      (caiFuDeletePortUnary table removed secondWeight) := by
  let firstP := presentation.deleteSingletonPort
    removed hsingleton firstWeight
  let secondP := presentation.deleteSingletonPort
    removed hsingleton secondWeight
  refine ⟨firstP, secondP,
    caiFuPrimitivePartitionsCompatible_refl _, ?_⟩
  exact caiFuPrimitiveFactorPairCompatible_samePartition_of_envelopes
    (caiFuRestrictedPartition presentation.partition removed)
    (presentation.deletedFactor removed firstWeight)
    (presentation.deletedFactor removed secondWeight)
    (presentation.deletedFactor_pairEnvelope
      removed firstWeight secondWeight)

/-- If the old selected primitive block consists exactly of the
removed port and one survivor, its restricted block is a singleton. -/
theorem caiFuRestrictedSelectedBlock_singleton_of_pair
    {Port : Type} (partition : Setoid Port)
    (removed survivor : Port)
    (hclass : ∀ port : Port,
      partition.r removed port →
        port = removed ∨ port = survivor)
    (block : Quotient
      (caiFuRestrictedPartition partition removed))
    (hselected : caiFuRestrictedQuotientMap
      partition removed block =
        Quotient.mk partition removed) :
    ∀ first second : caiFuPartitionPorts
        (caiFuRestrictedPartition partition removed) block,
      first = second := by
  intro first second
  have hport (port : caiFuPartitionPorts
      (caiFuRestrictedPartition partition removed)
        block) : port.val.val = survivor := by
    have hquotient : Quotient.mk partition port.val.val =
        Quotient.mk partition removed := by
      calc
        Quotient.mk partition port.val.val =
            caiFuRestrictedQuotientMap
              partition removed
              (Quotient.mk
                (caiFuRestrictedPartition
                  partition removed) port.val) := rfl
        _ = caiFuRestrictedQuotientMap
              partition removed block := by
          rw [port.property]
        _ = Quotient.mk partition removed := hselected
    have hrelated : partition.r removed port.val.val :=
      partition.iseqv.symm (Quotient.exact hquotient)
    rcases hclass port.val.val hrelated with hremoved | hsurvivor
    · exact False.elim (port.val.property hremoved)
    · exact hsurvivor
  apply Subtype.ext
  apply Subtype.ext
  exact (hport first).trans (hport second).symm

end SymPlGH.Bridge
