module

public import SymPlGH.Problem.CaiChen.CaiChenCompletedPacketRecordPriorShape
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOFixedSplitPacketSemantics

/-!
# Paper-BO row bound for completed class entries
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Under block orthogonality, every prior state of the completed packet record has at most `k d +
    k d²` rows, where `k` is the prefix arity. -/
theorem completedHigherPacketRecordProgram_priorStates_rows_of_paperBO
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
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
    originalMarginalHigherClassSweepProgram_at_properties_of_paperBO
      P L hBO scalar fallback operation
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
