module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuUnaryDeleteReindex
/-!
# Nonzero whole signatures after deleting a primitive port

A nonzero primitive tensor remains nonzero after a nonzero `[1,w]`
unary contraction at a port whose primitive block has a survivor.
Its selected antipodal factor cannot cancel at the projection of
either original support point, and all other factors remain nonzero
at the original assignment.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical BigOperators

/-- Restricting the original global assignment to the selected old
primitive block and then filling its deleted local port agrees with
the corresponding global fill, pointwise on that block. -/
theorem caiFuSelectedLocalFill_original
    {Port : Type} (partition : Setoid Port)
    (removed : Port) (bits : Port → Fin 2)
    (state : Fin 2)
    (port : caiFuPartitionPorts partition
      (Quotient.mk partition removed)) :
    caiFuFillRemovedPort
      (⟨removed, rfl⟩ : caiFuPartitionPorts partition
        (Quotient.mk partition removed))
      state
      (caiFuWithoutPort
        (⟨removed, rfl⟩ : caiFuPartitionPorts partition
          (Quotient.mk partition removed))
        (fun localPort => bits localPort.val)) port =
      caiFuFillRemovedPort removed state
        (caiFuWithoutPort removed bits) port.val := by
  classical
  by_cases hport : port.val = removed
  · have hlocal : port =
        (⟨removed, rfl⟩ : caiFuPartitionPorts partition
          (Quotient.mk partition removed)) :=
      Subtype.ext hport
    subst port
    simp
  · have hlocal : port ≠
        (⟨removed, rfl⟩ : caiFuPartitionPorts partition
          (Quotient.mk partition removed)) := by
      intro h
      exact hport (congrArg Subtype.val h)
    simp [caiFuFillRemovedPort_other, hport, hlocal,
      caiFuWithoutPort]

/-- A nonzero primitive table stays nonzero under one nonzero unary
deletion as long as its selected block contains another physical
port. -/
theorem CaiFuPrimitivePresentation.deletePort_nonzero
    {K Port : Type} [Field K] [Fintype Port]
    {table : (Port → Fin 2) → K}
    (presentation : CaiFuPrimitivePresentation table)
    (removed survivor : Port)
    (hsurvivor : survivor ≠ removed)
    (hrelated : presentation.partition.r survivor removed)
    (weight : K) (hweight : weight ≠ 0)
    (hnonzero : ∃ bits, table bits ≠ 0) :
    ∃ remaining : {port : Port // port ≠ removed} → Fin 2,
      caiFuDeletePortUnary table removed weight
        remaining ≠ 0 := by
  classical
  obtain ⟨bits, hbits⟩ := hnonzero
  let selected : Quotient presentation.partition :=
    Quotient.mk presentation.partition removed
  let selectedBits : caiFuPartitionPorts
      presentation.partition selected → Fin 2 :=
    fun port => bits port.val
  let otherProduct := caiFuOtherBlockFactorProduct
    presentation.partition presentation.factor selected bits
  have hsplit : table bits =
      presentation.scalar *
        (presentation.factor selected selectedBits *
          otherProduct) := by
    rw [presentation.table_eq,
      caiFuPartitionFactorProduct_splitOne]
  have hproduct : presentation.scalar *
      (presentation.factor selected selectedBits *
        otherProduct) ≠ 0 := by
    simpa only [← hsplit] using hbits
  have hscalar : presentation.scalar ≠ 0 := by
    exact (mul_ne_zero_iff.mp hproduct).1
  have hselectedValue :
      presentation.factor selected selectedBits ≠ 0 := by
    exact (mul_ne_zero_iff.mp
      (mul_ne_zero_iff.mp hproduct).2).1
  have hother : otherProduct ≠ 0 := by
    exact (mul_ne_zero_iff.mp
      (mul_ne_zero_iff.mp hproduct).2).2
  let removedLocal : caiFuPartitionPorts
      presentation.partition selected := ⟨removed, rfl⟩
  let survivorLocal : caiFuPartitionPorts
      presentation.partition selected :=
    ⟨survivor, Quotient.sound hrelated⟩
  have hlocalDistinct : removedLocal ≠ survivorLocal := by
    intro h
    exact hsurvivor (congrArg Subtype.val h).symm
  obtain ⟨alpha, beta, hantipodal, _,
      halpha, hbeta, hsupport⟩ :=
    presentation.nontrivial_anchor selected
      ⟨removedLocal, survivorLocal, hlocalDistinct⟩
  have hlocalNonzero : caiFuDeletePortUnary
      (presentation.factor selected) removedLocal weight
      (caiFuWithoutPort removedLocal selectedBits) ≠ 0 := by
    rcases hsupport selectedBits hselectedValue with
      hα | hβ
    · rw [hα]
      exact caiFuDeletePortUnary_atAntipode_nonzero
        (presentation.factor selected) alpha beta
        removedLocal survivorLocal
        hlocalDistinct.symm hantipodal hsupport
        weight hweight halpha
    · rw [hβ]
      exact caiFuDeletePortUnary_atAntipode_nonzero
        (presentation.factor selected) beta alpha
        removedLocal survivorLocal hlocalDistinct.symm
        (fun port => (hantipodal port).symm)
        (fun localBits hvalue => by
          rcases hsupport localBits hvalue with hα | hβ
          · exact Or.inr hα
          · exact Or.inl hβ)
        weight hweight hbeta
  let remaining := caiFuWithoutPort removed bits
  refine ⟨remaining, ?_⟩
  rw [presentation.deletePort_tensorIdentity removed weight
    remaining]
  have hsum :
      (∑ state : Fin 2,
        (if state = 0 then (1 : K) else weight) *
          presentation.factor selected
            (fun port => caiFuFillRemovedPort removed state
              remaining port.val)) =
        caiFuDeletePortUnary
          (presentation.factor selected) removedLocal
          weight (caiFuWithoutPort removedLocal
            selectedBits) := by
    unfold caiFuDeletePortUnary
    apply Finset.sum_congr rfl
    intro state _
    congr 1
    apply congrArg (presentation.factor selected)
    funext port
    exact (caiFuSelectedLocalFill_original
      presentation.partition removed bits state port).symm
  have hotherBaseline :
      caiFuOtherBlockFactorProduct
        presentation.partition presentation.factor selected
        (caiFuFillRemovedPort removed 0 remaining) =
      otherProduct := by
    change caiFuOtherBlockFactorProduct
        presentation.partition presentation.factor selected
        (caiFuFillRemovedPort removed 0 remaining) =
      caiFuOtherBlockFactorProduct
        presentation.partition presentation.factor selected bits
    calc
      _ = caiFuOtherBlockFactorProduct
          presentation.partition presentation.factor selected
          (caiFuFillRemovedPort removed (bits removed)
            remaining) := by
            exact caiFuOtherBlockFactorProduct_fillRemovedPort
              presentation.partition presentation.factor
              removed 0 (bits removed) remaining
      _ = _ := by simp [remaining]
  rw [hsum, hotherBaseline]
  exact mul_ne_zero (mul_ne_zero hscalar hlocalNonzero)
    hother

end SymPlGH.Bridge
