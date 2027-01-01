module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuIncompatibleSupportDeletion

/-!
# One-port contraction of a primitive tensor presentation

The unary sum at a physical port changes only its own quotient
block. Every other primitive factor is independent of the filled
bit, so it can be pulled outside the two-state sum. This is the
global tensor identity needed to update primitive presentations in
the incompatible-type arity induction.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical BigOperators

/-- Factors outside the block containing a removed port are
independent of which Boolean state fills that port. -/
theorem caiFuOtherBlockFactorProduct_fillRemovedPort
    {K Port : Type} [Field K] [Fintype Port]
    (partition : Setoid Port)
    (factor : (block : Quotient partition) →
      (caiFuPartitionPorts partition block → Fin 2) → K)
    (removed : Port)
    (firstState secondState : Fin 2)
    (remaining : {port : Port // port ≠ removed} → Fin 2) :
    caiFuOtherBlockFactorProduct partition factor
        (Quotient.mk partition removed)
        (caiFuFillRemovedPort removed firstState remaining) =
      caiFuOtherBlockFactorProduct partition factor
        (Quotient.mk partition removed)
        (caiFuFillRemovedPort removed secondState remaining) := by
  classical
  unfold caiFuOtherBlockFactorProduct
  apply Finset.prod_congr rfl
  intro block _
  by_cases hblock : block = Quotient.mk partition removed
  · simp [hblock]
  · simp only [hblock, ite_false]
    congr 1
    funext port
    have hport : port.val ≠ removed := by
      intro heq
      apply hblock
      rw [← heq]
      exact port.property.symm
    simp [caiFuFillRemovedPort_other, hport]

/-- Contracting one physical port of a primitive product gives the
unary contraction of that block times the unchanged product of all
other blocks. The same baseline assignment is used for every other
factor, so the equation remains exact when the unary sum cancels. -/
theorem CaiFuPrimitivePresentation.deletePort_tensorIdentity
    {K Port : Type} [Field K] [Fintype Port]
    {table : (Port → Fin 2) → K}
    (presentation : CaiFuPrimitivePresentation table)
    (removed : Port) (weight : K)
    (remaining : {port : Port // port ≠ removed} → Fin 2) :
    caiFuDeletePortUnary table removed weight remaining =
      presentation.scalar *
        (∑ state : Fin 2,
          (if state = 0 then (1 : K) else weight) *
            presentation.factor
              (Quotient.mk presentation.partition removed)
              (fun port =>
                caiFuFillRemovedPort removed state
                  remaining port.val)) *
        caiFuOtherBlockFactorProduct
          presentation.partition presentation.factor
          (Quotient.mk presentation.partition removed)
          (caiFuFillRemovedPort removed 0 remaining) := by
  classical
  let selected : Quotient presentation.partition :=
    Quotient.mk presentation.partition removed
  have hother : ∀ state : Fin 2,
      caiFuOtherBlockFactorProduct
        presentation.partition presentation.factor
        selected
        (caiFuFillRemovedPort removed state remaining) =
      caiFuOtherBlockFactorProduct
        presentation.partition presentation.factor
        selected
        (caiFuFillRemovedPort removed 0 remaining) := by
    intro state
    exact caiFuOtherBlockFactorProduct_fillRemovedPort
      presentation.partition presentation.factor
      removed state 0 remaining
  unfold caiFuDeletePortUnary
  calc
    (∑ state : Fin 2,
      (if state = 0 then (1 : K) else weight) *
        table (caiFuFillRemovedPort removed state
          remaining)) =
      ∑ state : Fin 2,
        (if state = 0 then (1 : K) else weight) *
          (presentation.scalar *
            (presentation.factor selected
              (fun port => caiFuFillRemovedPort
                removed state remaining port.val) *
              caiFuOtherBlockFactorProduct
                presentation.partition presentation.factor
                selected
                (caiFuFillRemovedPort removed state
                  remaining))) := by
        apply Finset.sum_congr rfl
        intro state _
        rw [presentation.table_eq,
          caiFuPartitionFactorProduct_splitOne
            presentation.partition presentation.factor
            selected]
    _ = presentation.scalar *
        (∑ state : Fin 2,
          (if state = 0 then (1 : K) else weight) *
            presentation.factor selected
              (fun port => caiFuFillRemovedPort
                removed state remaining port.val)) *
        caiFuOtherBlockFactorProduct
          presentation.partition presentation.factor
          selected
          (caiFuFillRemovedPort removed 0 remaining) := by
        simp_rw [hother]
        rw [Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro state _
        ring

end SymPlGH.Bridge
