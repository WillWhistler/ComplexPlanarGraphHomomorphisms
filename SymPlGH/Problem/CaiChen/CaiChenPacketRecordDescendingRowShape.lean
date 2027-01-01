module

public import SymPlGH.Problem.CaiChen.CaiChenPacketRecordDescendingFrame

/-!
# Row arity through the physical descending printer

The frame predicate tests only typed rows. To use the printed list as
a source at the next split, every physical row must separately have
the lower prefix arity.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Union expansion preserves the common arity of selected class
frames; final-coordinate projection lowers that arity by one. -/
theorem descendingClassStates_dropLast_rows_length
    {d n : ℕ} (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (relation : SplitLocalClassState d →
      (Fin n → Fin d) → Prop)
    (states : List (SplitLocalClassState d))
    (hstates : ∀ state ∈ states,
      state.1.length = n ∧
      (∀ candidate ∈ state.2,
        candidate.length = n) ∧
      PreservesRelation operation (relation state) ∧
      MalTsevFrame (relation state)
        (fun tuple => List.ofFn tuple ∈ state.2))
    (markers : List Unit)
    (hmarkers : markers.length = n) :
    ∀ row ∈
      (malTsevDropLastFrameProgram d).run
        ((unionExpandedFrameProgram d fallback operation).run
          (markers, states)), row.length = n - 1 := by
  intro row hrow
  rw [malTsevDropLastFrameProgram_run] at hrow
  obtain ⟨full, hfull, rfl⟩ := List.mem_map.mp hrow
  rw [unionExpandedFrameProgram_run] at hfull
  have hlength := unionExpandedFrameRows_length fallback
    operation hmalTsev relation states hstates markers
      hmarkers full hfull
  simpa [List.length_dropLast, hlength]

/-- Every physical row printed from a checked completed record has
exactly one coordinate fewer than the current split prefix. -/
theorem completedHigherPacketRecordProgram_descendingFrame_row_length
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
    (hpositive : 0 < originalMarginalPrefixArity P L
      retained.1.val.val.1)
    (hvalid : IsValidOriginalMarginalPhysicalRecordAt
      P L operation scalar fallback
        (retained.1.val, retained.2))
    (hpreservesClass : ∀ classId : Fin d,
      PreservesRelation operation
        (OriginalMarginalRayClassFiber P L scalar
          fallback retained.1.val classId)) :
    ∀ row ∈
      (packetRecordDescendingFrameProgram P L fallback
        operation).run
          ((completedHigherPacketRecordProgram P L scalar
            fallback operation reset).run retained),
      row.length = originalMarginalPrefixArity P L
        retained.1.val.val.1 - 1 := by
  obtain ⟨hsource, hcache, hclosed, hroot⟩ := hvalid
  obtain ⟨_, _, hpreservesSupport, hlen,
    hrows, hframe⟩ := hsource
  let source := retained.1
  let markers := retained.2.1.1
  let rows := retained.2.1.2
  let cache := retained.2.2
  let packets :=
    (originalMarginalHigherNonemptyPacketsProgramAt
      P L scalar fallback operation reset).run retained
  let packet := originalMarginalHigherPacketAt
    P L scalar fallback source.val
      source.property.1 source.property.2
  let classOf := classOfNonemptyFrameState P
    (originalSplitMarginal P L source.val.val.1
      source.property.1) packet fallback
  obtain ⟨hpackets, _, _⟩ :=
    originalMarginalHigherNonemptyPackets_at_properties
      P L certificate scalar fallback operation
      hmalTsev reset source hpositive hpreservesSupport
      markers hlen rows hrows hframe cache hcache
      hclosed hroot hpreservesClass
  let selected := (survivingClassStatesProgram P).run packets
  let relation : SplitLocalClassState d →
      (Fin (originalMarginalPrefixArity P L
        source.val.val.1) → Fin d) → Prop :=
    fun state pre => packet.label pre = some (classOf state)
  have hselected : ∀ state ∈ selected,
      state.1.length =
        originalMarginalPrefixArity P L source.val.val.1 ∧
      (∀ candidate ∈ state.2,
        candidate.length =
          originalMarginalPrefixArity P L source.val.val.1) ∧
      PreservesRelation operation (relation state) ∧
      MalTsevFrame (relation state)
        (fun tuple => List.ofFn tuple ∈ state.2) := by
    intro state hstate
    obtain ⟨entry, hentry, heq, _⟩ :=
      (mem_survivingClassStatesProgram_iff
        P packets state).mp hstate
    subst state
    have h := hpackets entry hentry
    exact ⟨h.2.1, h.2.2.1, h.2.2.2.1,
      h.2.2.2.2⟩
  have hshape := descendingClassStates_dropLast_rows_length
    fallback operation hmalTsev relation selected
      hselected markers hlen
  intro row hrow
  rw [completedHigherPacketRecordProgram_descendingFrame_eq_at]
    at hrow
  exact hshape row hrow

end SymPlGH.Problem.CaiChen
