module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuFinitePrimitiveTensor
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuPrimitivePresentationProductType

/-!
# Primitive quotient blocks as finite tensor leaves

The factors in a nonzero Cai–Fu primitive presentation are nonzero
on the restrictions of one common physical witness.  After ordering
each quotient block, the factor is therefore a genuine primitive
tensor leaf, including the unary case.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical BigOperators

variable {K Port : Type} [Field K] [Fintype Port]
variable {table : (Port → Fin 2) → K}

/-- A nonzero physical table has a nonzero presentation scalar. -/
theorem CaiFuPrimitivePresentation.scalar_ne_zero
    (presentation : CaiFuPrimitivePresentation table)
    (hnonzero : ∃ bits, table bits ≠ 0) :
    presentation.scalar ≠ 0 := by
  obtain ⟨bits, hbits⟩ := hnonzero
  rw [presentation.table_eq bits] at hbits
  exact left_ne_zero_of_mul hbits

/-- Every nonempty quotient block of a nonzero primitive presentation
is a finite tensor leaf after choosing an order for its physical ports. -/
structure CaiFuPrimitiveBlockLeaf
    (presentation : CaiFuPrimitivePresentation table)
    (block : Quotient presentation.partition) where
  tree : CaiFuFinitePrimitiveTensor K
    (Fintype.card
      (caiFuPartitionPorts presentation.partition block))
  exact : ∀ bits, tree.table bits =
    caiFuReindexedTable
      (caiFuPartitionPortsOrder presentation.partition block)
      (presentation.factor block) bits

end SymPlGH.Bridge
