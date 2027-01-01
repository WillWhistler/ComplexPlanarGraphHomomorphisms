module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPCaiGorensteinPassageExternalChord

/-!
# Signed passage graph equals the original chord matching polynomial

The seven-edge crossover cell transmits each whole chosen chord and
contributes one minus sign exactly when both crossing chords occur.
This proves the exact matrix-weighted identity before invoking the
separate Pfaffian theorem.
-/

@[expose] public section

namespace SymPlGH.Bridge.CaiGorenstein

open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} (boundary : ParabolicBoundary n)

/-- The numbered planar passage graph has exactly the crossing-signed
matching sum on the original boundary chords, for every deletion word
and arbitrary matrix entries, including zero weights. -/
theorem numberedPassageGraph_signature_eq_crossingSignedChordSum
    {K : Type} [Field K]
    (matrix : Matrix (Fin n) (Fin n) K) (word : Fin n → Fin 2) :
    (boundary.numberedPassageGraph matrix).signature word =
      crossingSignedChordSum matrix (caiFuRetainedMatchgatePorts word) := by
  let := Fintype.ofFinite (PassageSegment boundary)
  let := Fintype.ofFinite (BoundaryCrossing n)
  let := Fintype.ofFinite (BoundaryChord n)
  calc
    _ = ∑ segments : Finset (PassageSegment boundary),
        if ExternalPassagePerfect boundary word segments then
          (∏ segment ∈ segments,
            if segment.2.val = 0 then
              matrix segment.1.val.1 segment.1.val.2 else 1) *
          (∏ site : BoundaryCrossing n,
            (caiGorensteinCrossoverGraph K).signature
              (crossingDeletionWord boundary segments site))
        else 0 := numberedPassageGraph_signature_eq_segmentProduct boundary matrix word
    _ = ∑ segments : Finset (PassageSegment boundary),
        if PassageSegmentConsistent boundary segments then
          (if ExternalPassagePerfect boundary word segments then
            (∏ segment ∈ segments,
              if segment.2.val = 0 then
                matrix segment.1.val.1 segment.1.val.2 else 1) *
            (∏ site : BoundaryCrossing n,
              (caiGorensteinCrossoverGraph K).signature
                (crossingDeletionWord boundary segments site))
          else 0)
        else 0 := by
      apply Finset.sum_congr rfl
      intro segments _
      by_cases consistent : PassageSegmentConsistent boundary segments
      · simp [consistent]
      · have zero := crossingCell_signProduct_zero_of_inconsistent
          (K := K) boundary segments consistent
        simp [consistent, zero]
    _ = ∑ selected : Finset (BoundaryChord n),
        if ExternalPassagePerfect boundary word (boundary.wholeChordSegments selected) then
          (∏ segment ∈ boundary.wholeChordSegments selected,
            if segment.2.val = 0 then
              matrix segment.1.val.1 segment.1.val.2 else 1) *
          (∏ site : BoundaryCrossing n,
            (caiGorensteinCrossoverGraph K).signature
              (crossingDeletionWord boundary (boundary.wholeChordSegments selected) site))
        else 0 := sum_consistentSegments_eq_chords boundary _
    _ = crossingSignedChordSum matrix (caiFuRetainedMatchgatePorts word) := by
      unfold crossingSignedChordSum
      apply Finset.sum_congr rfl
      intro selected _
      have externalIff := wholeChordSegments_externalPerfect_iff boundary word selected
      have weight :
          (∏ segment ∈ boundary.wholeChordSegments selected,
            if segment.2.val = 0 then
              matrix segment.1.val.1 segment.1.val.2 else 1) =
          ∏ edge ∈ selected, matrix edge.val.1 edge.val.2 := by
        simpa only [ParabolicBoundary.passageWeight] using
          boundary.wholeChordSegments_weightProduct matrix selected
      have sign := boundary.wholeChordSegments_cellSign K selected
      by_cases perfect : ChordPerfect (caiFuRetainedMatchgatePorts word) selected
      · have external := externalIff.mpr perfect
        simp only [ite_eq_left perfect, ite_eq_left external, weight, sign]
        exact mul_comm _ _
      · have external : ¬ ExternalPassagePerfect boundary word
            (boundary.wholeChordSegments selected) := fun h => perfect (externalIff.mp h)
        simp only [ite_eq_right perfect, ite_eq_right external]

end
end SymPlGH.Bridge.CaiGorenstein
