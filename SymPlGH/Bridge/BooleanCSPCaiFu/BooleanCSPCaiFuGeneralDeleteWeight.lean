module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuSingletonDeletedPresentation
/-!
# One good-weight interface for every primitive block

The selected block of a port is either a singleton or has another
port. The former requires avoiding the one cancelling weight of its
unary factor; the latter requires a nonzero weight to preserve its
antipodal two-point anchor. Both requirements can be encoded as
nonvanishing of a single nonzero unary table.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical

/-- A nonzero unary table whose normalized contraction records the
only possible bad weight for deleting this port. For a nontrivial
block it is `[0,1]`, so its value is the weight itself. -/
noncomputable def CaiFuPrimitivePresentation.goodWeightUnary
    {K Port : Type} [Field K] [Fintype Port]
    {table : (Port → Fin 2) → K}
    (presentation : CaiFuPrimitivePresentation table)
    (removed : Port) : Fin 2 → K := by
  classical
  by_cases hsingleton : ∀ port : Port,
      presentation.partition.r removed port →
        port = removed
  · exact presentation.singletonUnary removed
  · exact fun bit => if bit = 0 then 0 else 1

/-- If the removed port forms a singleton block, the chosen good unary weight at that port is its
    singleton unary. -/
theorem CaiFuPrimitivePresentation.goodWeightUnary_of_singleton
    {K Port : Type} [Field K] [Fintype Port]
    {table : (Port → Fin 2) → K}
    (presentation : CaiFuPrimitivePresentation table)
    (removed : Port)
    (hsingleton : ∀ port : Port,
      presentation.partition.r removed port →
        port = removed) :
    presentation.goodWeightUnary removed =
      presentation.singletonUnary removed := by
  unfold CaiFuPrimitivePresentation.goodWeightUnary
  split
  · rfl
  · rename_i hnot
    exact False.elim (hnot hsingleton)

/-- If the removed port lies in a block with other ports, the chosen good unary weight at that port
    is `(0, 1)`. -/
theorem CaiFuPrimitivePresentation.goodWeightUnary_of_nontrivial
    {K Port : Type} [Field K] [Fintype Port]
    {table : (Port → Fin 2) → K}
    (presentation : CaiFuPrimitivePresentation table)
    (removed : Port)
    (hnontrivial : ¬ ∀ port : Port,
      presentation.partition.r removed port →
        port = removed) :
    presentation.goodWeightUnary removed =
      (fun bit => if bit = 0 then (0 : K) else 1) := by
  unfold CaiFuPrimitivePresentation.goodWeightUnary
  split
  · rename_i hsingle
    exact False.elim (hnontrivial hsingle)
  · rfl

/-- The good-weight unary is nonzero whenever the original whole
primitive table is nonzero. -/
theorem CaiFuPrimitivePresentation.goodWeightUnary_nonzero
    {K Port : Type} [Field K] [Fintype Port]
    {table : (Port → Fin 2) → K}
    (presentation : CaiFuPrimitivePresentation table)
    (removed : Port)
    (hnonzero : ∃ bits, table bits ≠ 0) :
    ∃ bit : Fin 2,
      presentation.goodWeightUnary removed bit ≠ 0 := by
  classical
  by_cases hsingleton : ∀ port : Port,
      presentation.partition.r removed port →
        port = removed
  · rw [presentation.goodWeightUnary_of_singleton
      removed hsingleton]
    exact presentation.singletonUnary_nonzero
      removed hsingleton hnonzero
  · refine ⟨1, ?_⟩
    rw [presentation.goodWeightUnary_of_nontrivial
      removed hsingleton]
    simp

/-- A nonzero value of the good-weight unary gives an exact
restricted primitive presentation and a nonzero contracted whole
table, whether the removed old block is singleton or nontrivial. -/
theorem CaiFuPrimitivePresentation.goodWeight_contract
    {K Port : Type} [Field K] [Fintype Port]
    {table : (Port → Fin 2) → K}
    (presentation : CaiFuPrimitivePresentation table)
    (removed : Port)
    (hnonzero : ∃ bits, table bits ≠ 0)
    (weight : K)
    (hgood : caiFuUnaryWeightValue
      (presentation.goodWeightUnary removed) weight ≠ 0) :
    ∃ contracted : CaiFuPrimitivePresentation
        (caiFuDeletePortUnary table removed weight),
      contracted.partition =
        caiFuRestrictedPartition
          presentation.partition removed ∧
      ∃ bits, caiFuDeletePortUnary table removed weight
        bits ≠ 0 := by
  classical
  by_cases hsingleton : ∀ port : Port,
      presentation.partition.r removed port →
        port = removed
  · have hscalar : presentation.singletonDeletedScalar
        removed weight ≠ 0 := by
      rw [presentation.singletonDeletedScalar_eq_weightValue]
      rw [presentation.goodWeightUnary_of_singleton
        removed hsingleton] at hgood
      exact hgood
    exact ⟨presentation.deleteSingletonPort
        removed hsingleton weight, rfl,
      presentation.deleteSingletonPort_nonzero
        removed hsingleton weight hscalar hnonzero⟩
  · have hweight : weight ≠ 0 := by
      rw [presentation.goodWeightUnary_of_nontrivial
        removed hsingleton] at hgood
      simpa [caiFuUnaryWeightValue]
        using hgood
    have hexists : ∃ survivor : Port,
        presentation.partition.r removed survivor ∧
          survivor ≠ removed := by
      push Not at hsingleton
      exact hsingleton
    obtain ⟨survivor, hrelated, hsurvivor⟩ :=
      hexists
    have hreverse : presentation.partition.r
        survivor removed :=
      presentation.partition.iseqv.symm hrelated
    exact ⟨presentation.deletePort removed survivor
        hsurvivor hreverse weight hweight,
      rfl,
      presentation.deletePort_nonzero removed survivor
        hsurvivor hreverse weight hweight hnonzero⟩

end SymPlGH.Bridge
