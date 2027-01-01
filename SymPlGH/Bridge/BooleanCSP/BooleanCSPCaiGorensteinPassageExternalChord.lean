module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPCaiGorensteinPassageRegroup
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPCaiGorensteinWholeChordSegments
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuMatchgateForcedPorts

/-!
# External degrees of whole-chord passage choices

Each original boundary port sees precisely the first or the last
segment of a selected chord. This identifies its degree with the
original chord degree, including uncrossed chords whose first and
last segment are the same physical edge.
-/

@[expose] public section

namespace SymPlGH.Bridge.CaiGorenstein

open scoped Classical
noncomputable section

variable {n : ℕ} (boundary : ParabolicBoundary n)

private theorem external_segment_unique
    (edge : BoundaryChord n) (port : Fin n)
    (first second : Fin ((boundary.orderedCrossings edge).count + 1))
    (hfirst :
      boundary.segmentSource ⟨edge, first⟩ = .inl port ∨
      boundary.segmentTarget ⟨edge, first⟩ = .inl port)
    (hsecond :
      boundary.segmentSource ⟨edge, second⟩ = .inl port ∨
      boundary.segmentTarget ⟨edge, second⟩ = .inl port) :
    first = second := by
  rcases hfirst with hfirst | hfirst <;> rcases hsecond with hsecond | hsecond
  · have a := (boundary.segmentSource_eq_external_iff ⟨edge, first⟩ port).mp hfirst
    have b := (boundary.segmentSource_eq_external_iff ⟨edge, second⟩ port).mp hsecond
    exact Fin.ext (a.1.trans b.1.symm)
  · have a := (boundary.segmentSource_eq_external_iff ⟨edge, first⟩ port).mp hfirst
    have b := (boundary.segmentTarget_eq_external_iff ⟨edge, second⟩ port).mp hsecond
    exact False.elim ((ne_of_lt edge.property) (a.2.trans b.2.symm))
  · have a := (boundary.segmentTarget_eq_external_iff ⟨edge, first⟩ port).mp hfirst
    have b := (boundary.segmentSource_eq_external_iff ⟨edge, second⟩ port).mp hsecond
    exact False.elim ((ne_of_lt edge.property) (b.2.trans a.2.symm))
  · have a := (boundary.segmentTarget_eq_external_iff ⟨edge, first⟩ port).mp hfirst
    have b := (boundary.segmentTarget_eq_external_iff ⟨edge, second⟩ port).mp hsecond
    exact Fin.ext (a.1.trans b.1.symm)

/-- Original-port degree in a whole-chord segment set equals the
degree of its selected original chord set. -/
theorem wholeChordSegments_externalDegree
    (selected : Finset (BoundaryChord n)) (port : Fin n) :
    ((boundary.wholeChordSegments selected).filter (fun segment =>
      boundary.segmentSource segment = .inl port ∨
      boundary.segmentTarget segment = .inl port)).card =
        chordDegree selected port := by
  unfold chordDegree
  apply Finset.card_bij (fun segment _ => segment.1)
  · intro segment member
    obtain ⟨inSegments, incident⟩ := Finset.mem_filter.mp member
    have inChords := (boundary.mem_wholeChordSegments selected segment).mp inSegments
    rcases incident with source | target
    · have endpoint := (boundary.segmentSource_eq_external_iff segment port).mp source
      exact Finset.mem_filter.mpr ⟨inChords, Or.inl endpoint.2⟩
    · have endpoint := (boundary.segmentTarget_eq_external_iff segment port).mp target
      exact Finset.mem_filter.mpr ⟨inChords, Or.inr endpoint.2⟩
  · intro first firstMember second secondMember same
    rcases first with ⟨edgeFirst, indexFirst⟩
    rcases second with ⟨edgeSecond, indexSecond⟩
    change edgeFirst = edgeSecond at same
    subst edgeSecond
    have firstIncident := (Finset.mem_filter.mp firstMember).2
    have secondIncident := (Finset.mem_filter.mp secondMember).2
    have equal := external_segment_unique boundary edgeFirst port indexFirst indexSecond
      firstIncident secondIncident
    subst indexSecond
    rfl
  · intro edge member
    obtain ⟨selectedEdge, incident⟩ := Finset.mem_filter.mp member
    rcases incident with first | last
    · let segment : PassageSegment boundary := ⟨edge, 0⟩
      have belongs : segment ∈
          (boundary.wholeChordSegments selected).filter (fun segment =>
            boundary.segmentSource segment = .inl port ∨
            boundary.segmentTarget segment = .inl port) := by
        apply Finset.mem_filter.mpr
        constructor
        · exact (boundary.mem_wholeChordSegments selected segment).mpr selectedEdge
        · left
          exact (boundary.segmentSource_eq_external_iff segment port).mpr ⟨rfl, first⟩
      exact ⟨segment, belongs, rfl⟩

    · let segment : PassageSegment boundary :=
        ⟨edge, Fin.last (boundary.orderedCrossings edge).count⟩
      have belongs : segment ∈
          (boundary.wholeChordSegments selected).filter (fun segment =>
            boundary.segmentSource segment = .inl port ∨
            boundary.segmentTarget segment = .inl port) := by
        apply Finset.mem_filter.mpr
        constructor
        · exact (boundary.mem_wholeChordSegments selected segment).mpr selectedEdge
        · right
          exact (boundary.segmentTarget_eq_external_iff segment port).mpr ⟨rfl, last⟩
      exact ⟨segment, belongs, rfl⟩

/-- For whole-chord segment selections the external degree test is
the original principal-Pfaffian matching condition. -/
theorem wholeChordSegments_externalPerfect_iff
    (word : Fin n → Fin 2) (selected : Finset (BoundaryChord n)) :
    ExternalPassagePerfect boundary word (boundary.wholeChordSegments selected) ↔
      ChordPerfect (caiFuRetainedMatchgatePorts word) selected := by
  constructor
  · intro perfect port
    have degree := perfect port
    rw [wholeChordSegments_externalDegree boundary] at degree
    simpa [caiFuRetainedMatchgatePorts, ChordPerfect] using degree
  · intro perfect port
    rw [wholeChordSegments_externalDegree boundary]
    have degree := perfect port
    simpa [caiFuRetainedMatchgatePorts, ChordPerfect] using degree

/-- Reindex a finite sum over consistent segment selections by the
unique set of whole original chords they select. -/
theorem sum_consistentSegments_eq_chords {K : Type} [AddCommMonoid K]
    (weight : Finset (PassageSegment boundary) → K) :
    letI := Fintype.ofFinite (PassageSegment boundary)
    letI := Fintype.ofFinite (BoundaryChord n)
    (∑ segments : Finset (PassageSegment boundary),
      if PassageSegmentConsistent boundary segments then weight segments else 0) =
      ∑ selected : Finset (BoundaryChord n),
        weight (boundary.wholeChordSegments selected) := by
  let := Fintype.ofFinite (PassageSegment boundary)
  let := Fintype.ofFinite (BoundaryChord n)
  have filter_eq :
      Finset.univ.filter (PassageSegmentConsistent boundary) =
        Finset.univ.image boundary.wholeChordSegments := by
    ext segments
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro consistent
      exact ⟨boundary.selectedChords segments,
        boundary.wholeChordSegments_selectedChords segments consistent⟩
    · rintro ⟨selected, rfl⟩
      exact boundary.wholeChordSegments_consistent selected
  calc
    _ = ∑ segments ∈ Finset.univ.filter (PassageSegmentConsistent boundary),
        weight segments := (Finset.sum_filter (PassageSegmentConsistent boundary) weight).symm
    _ = ∑ segments ∈ Finset.univ.image boundary.wholeChordSegments,
        weight segments := by rw [filter_eq]
    _ = _ := by
      rw [Finset.sum_image]
      intro first _ second _ same
      have selectedEq := congrArg boundary.selectedChords same
      simpa only [boundary.selectedChords_wholeChordSegments] using selectedEq

end
end SymPlGH.Bridge.CaiGorenstein
