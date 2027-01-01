module

public import SymPlGH.Problem.CaiChenSource.CaiChenSourceBuiltPacketRecord

/-!
# Prior-state shape carried by a completed packet record

Projecting the tagged entries of a completed record to their class
states gives exactly `d` states. Under the class-sweep hypotheses,
each state frame has the checked one-class row bound. These are the
physical shape facts consumed by the next union expansion.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- The printed record has exactly one tagged entry per numeric
class, so its projected prior-state list has length `d`. -/
theorem completedHigherPacketRecordProgram_priorStates_length
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (reset : PhysicalTypeSearchFullState
      (NumericSwapSequenceContext
        (ExactOriginalRaySource P L scalar)) d)
    (retained : SplitLocalClassRetained P L scalar) :
    (((completedHigherPacketRecordProgram P L scalar
      fallback operation reset).run retained).2.map
        (fun entry => entry.2.2)).length = d := by
  rw [completedHigherPacketRecordProgram_run]
  simpa only [List.length_map] using
    originalMarginalHigherClassSweepProgram_at_length
      P L scalar fallback operation reset retained

/-- Under the checked class-sweep resources, every class state
printed in the completed record has a frame of at most
`n*d+n*d*d` rows at the represented split arity `n`. -/
theorem completedHigherPacketRecordProgram_priorStates_rows
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (certificate : FiniteTypeStructuralCertificate P L)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (reset : PhysicalTypeSearchFullState
      (NumericSwapSequenceContext
        (ExactOriginalRaySource P L scalar)) d)
    (retained : SplitLocalClassRetained P L scalar)
    (hpositive : 0 <
      originalMarginalPrefixArity P L
        retained.1.val.val.1)
    (hvalid : IsValidOriginalMarginalPhysicalRecordAt
      P L operation scalar fallback
        (retained.1.val, retained.2))
    (hpreservesClass : ∀ classId : Fin d,
      PreservesRelation operation
        (OriginalMarginalRayClassFiber P L scalar
          fallback retained.1.val classId)) :
    ∀ state ∈
      (((completedHigherPacketRecordProgram P L scalar
        fallback operation reset).run retained).2.map
          (fun entry => entry.2.2)),
      state.2.length ≤
        originalMarginalPrefixArity P L
          retained.1.val.val.1 * d +
        originalMarginalPrefixArity P L
          retained.1.val.val.1 * d * d := by
  obtain ⟨hsource, hcache, hclosed, hroot⟩ :=
    hvalid
  obtain ⟨_, _, hpreservesSupport, hmarkers,
    hrows, hframe⟩ := hsource
  have hprops :=
    originalMarginalHigherClassSweepProgram_at_properties
      P L certificate scalar fallback operation
      hmalTsev reset retained.1 hpositive
      hpreservesSupport retained.2.1.1 hmarkers
      retained.2.1.2 hrows hframe retained.2.2
      hcache hclosed hroot hpreservesClass
  intro state hstate
  rw [completedHigherPacketRecordProgram_run] at hstate
  obtain ⟨entry, hentry, rfl⟩ :=
    List.mem_map.mp hstate
  obtain ⟨_, _, _, _, _, _, hbound⟩ :=
    hprops.1 entry hentry
  exact hbound

end SymPlGH.Problem.CaiChen
