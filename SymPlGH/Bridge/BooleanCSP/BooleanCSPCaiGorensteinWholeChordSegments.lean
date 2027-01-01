module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPCaiGorensteinPassageLocalDegree
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPCaiGorensteinChordSum

/-!
# Whole chord choices in the passage graph

All segments of one chord have the same selection bit once opposite
ports of each crossover agree. This recovers the original chord
choices and pays each matrix entry just once.
-/

@[expose] public section

namespace SymPlGH.Bridge.CaiGorenstein.ParabolicBoundary

open scoped Classical BigOperators

noncomputable section

variable {n : ℕ} (boundary : ParabolicBoundary n)

def chordSegment (edge : BoundaryChord n) :
    Fin ((boundary.orderedCrossings edge).count + 1) ↪ PassageSegment boundary where
  toFun i := ⟨edge, i⟩
  inj' := fun _ _ same => eq_of_heq (Sigma.ext_iff.mp same).2

/-- All trimmed segments of the selected original chords. -/
def wholeChordSegments (selected : Finset (BoundaryChord n)) : Finset (PassageSegment boundary) :=
  selected.biUnion (fun edge => Finset.univ.map (boundary.chordSegment edge))

@[simp]
theorem mem_wholeChordSegments (selected : Finset (BoundaryChord n))
    (segment : PassageSegment boundary) :
    segment ∈ boundary.wholeChordSegments selected ↔ segment.1 ∈ selected := by
  constructor
  · intro member
    obtain ⟨edge, inChords, inside⟩ := Finset.mem_biUnion.mp member
    obtain ⟨index, _, equal⟩ := Finset.mem_map.mp inside
    exact (congrArg Sigma.fst equal) ▸ inChords
  · intro inChords
    exact Finset.mem_biUnion.mpr ⟨segment.1, inChords,
      Finset.mem_map.mpr ⟨segment.2, Finset.mem_univ _, rfl⟩⟩

/-- Read the selection bit of the first segment of each chord. -/
def selectedChords (segments : Finset (PassageSegment boundary)) : Finset (BoundaryChord n) :=
  let := Fintype.ofFinite (BoundaryChord n)
  Finset.univ.filter (fun edge => (⟨edge, 0⟩ : PassageSegment boundary) ∈ segments)

@[simp]
theorem mem_selectedChords (segments : Finset (PassageSegment boundary)) (edge : BoundaryChord n) :
    edge ∈ boundary.selectedChords segments ↔ (⟨edge, 0⟩ : PassageSegment boundary) ∈ segments := by
  simp [selectedChords]

@[simp]
theorem selectedChords_wholeChordSegments (selected : Finset (BoundaryChord n)) :
    boundary.selectedChords (boundary.wholeChordSegments selected) = selected := by
  ext edge
  simp

/-- All trimmed segments of one chosen chord contribute just its
matrix entry, placed on the first segment. -/
theorem wholeChordSegments_weightProduct {K : Type} [Field K]
    (matrix : Matrix (Fin n) (Fin n) K) (selected : Finset (BoundaryChord n)) :
    (∏ segment ∈ boundary.wholeChordSegments selected, boundary.passageWeight matrix (.inl segment)) =
      ∏ edge ∈ selected, matrix edge.val.1 edge.val.2 := by
  unfold wholeChordSegments
  rw [Finset.prod_biUnion]
  · apply Finset.prod_congr rfl
    intro edge _
    rw [Finset.prod_map]
    change (∏ i : Fin ((boundary.orderedCrossings edge).count + 1),
      if i.val = 0 then matrix edge.val.1 edge.val.2 else 1) = _
    exact (Finset.prod_eq_single_of_mem (0 : Fin ((boundary.orderedCrossings edge).count + 1))
        (Finset.mem_univ _)
        (s := Finset.univ)
        (f := fun i : Fin ((boundary.orderedCrossings edge).count + 1) =>
          if i.val = 0 then matrix edge.val.1 edge.val.2 else 1)
        (fun i _ different => by
          have nz : i.val ≠ 0 := fun zero => different (Fin.ext zero)
          exact ite_eq_right nz)).trans (by simp)
  · intro first firstMem second secondMem different
    apply Finset.disjoint_left.mpr
    intro segment firstProof secondProof
    obtain ⟨firstIndex, _, firstEq⟩ := Finset.mem_map.mp firstProof
    obtain ⟨secondIndex, _, secondEq⟩ := Finset.mem_map.mp secondProof
    exact different (congrArg Sigma.fst (firstEq.trans secondEq.symm))

/-- The selected chord's incoming segment is the one incident to
its arrival port, with the matching statement for the outgoing side. -/
theorem crossingPortSegment_eq_arriving (edge : BoundaryChord n) (site : CrossingOnChord edge) :
    boundary.crossingPortSegment site.val (arrivalPort edge site.val) = boundary.arrivingSegment edge site :=
  ((boundary.segment_incident_crossingPort_iff
    (boundary.arrivingSegment edge site) site.val (arrivalPort edge site.val)).mp
    (Or.inr ((boundary.segmentTarget_eq_arriving_iff (boundary.arrivingSegment edge site) edge site).mpr rfl))).symm

theorem crossingPortSegment_eq_departing (edge : BoundaryChord n) (site : CrossingOnChord edge) :
    boundary.crossingPortSegment site.val (departurePort edge site.val) = boundary.departingSegment edge site :=
  ((boundary.segment_incident_crossingPort_iff
    (boundary.departingSegment edge site) site.val (departurePort edge site.val)).mp
    (Or.inl ((boundary.segmentSource_eq_departing_iff (boundary.departingSegment edge site) edge site).mpr rfl))).symm

private theorem adjacent_segment_mem_iff
    (segments : Finset (PassageSegment boundary))
    (consistent : PassageSegmentConsistent boundary segments)
    (edge : BoundaryChord n) (index : Fin (boundary.orderedCrossings edge).count) :
    (⟨edge, index.castSucc⟩ : PassageSegment boundary) ∈ segments ↔
      (⟨edge, index.succ⟩ : PassageSegment boundary) ∈ segments := by
  let on := (boundary.orderedCrossings edge).sites index
  have equal :
      crossingDeletionWord boundary segments on.val (arrivalPort edge on.val) =
        crossingDeletionWord boundary segments on.val (departurePort edge on.val) := by
    rcases on.property with first | second
    · simpa only [arrivalPort, departurePort, ite_eq_left first] using (consistent on.val).1
    · have different : edge ≠ on.val.val.1 := second.trans_ne on.val.first_ne_second.symm
      simpa only [arrivalPort, departurePort, ite_eq_right different] using (consistent on.val).2
  unfold crossingDeletionWord at equal
  rw [boundary.crossingPortSegment_eq_arriving edge on,
    boundary.crossingPortSegment_eq_departing edge on] at equal
  have arrive : boundary.arrivingSegment edge on = ⟨edge, index.castSucc⟩ := by
    unfold arrivingSegment on
    rw [Equiv.symm_apply_apply]
  have depart : boundary.departingSegment edge on = ⟨edge, index.succ⟩ := by
    unfold departingSegment on
    rw [Equiv.symm_apply_apply]
  rw [arrive, depart] at equal
  by_cases before : (⟨edge, index.castSucc⟩ : PassageSegment boundary) ∈ segments <;>
    by_cases after : (⟨edge, index.succ⟩ : PassageSegment boundary) ∈ segments <;>
    simp [before, after] at equal ⊢

/-- The compatibility of the signed cells forces every original
chord to be selected as a whole or omitted as a whole. -/
theorem wholeChordSegments_selectedChords
    (segments : Finset (PassageSegment boundary)) (consistent : PassageSegmentConsistent boundary segments) :
    boundary.wholeChordSegments (boundary.selectedChords segments) = segments := by
  ext segment
  rcases segment with ⟨edge, index⟩
  rw [mem_wholeChordSegments, mem_selectedChords]
  induction index using Fin.induction with
  | zero => rfl
  | succ index ih => exact ih.trans (boundary.adjacent_segment_mem_iff segments consistent edge index)

/-- Whole-chord segment sets pass both selected bits through each
cell on their respective diagonals. -/
theorem wholeChordSegments_consistent (selected : Finset (BoundaryChord n)) :
    PassageSegmentConsistent boundary (boundary.wholeChordSegments selected) := by
  intro site
  simp [crossingDeletionWord, crossingPortSegment, arrivingSegment, departingSegment]

/-- The product of the physical signed cell factors is exactly the
sign of the sites whose two original chords are both selected. -/
theorem wholeChordSegments_cellSign (K : Type) [Field K] (selected : Finset (BoundaryChord n)) :
    let := Fintype.ofFinite (BoundaryCrossing n)
    (∏ site : BoundaryCrossing n, (caiGorensteinCrossoverGraph K).signature
      (crossingDeletionWord boundary (boundary.wholeChordSegments selected) site)) =
      (-1 : K) ^ (selectedCrossingSites selected).card := by
  let := Fintype.ofFinite (BoundaryCrossing n)
  have localValue (site : BoundaryCrossing n) :
      (caiGorensteinCrossoverGraph K).signature
          (crossingDeletionWord boundary (boundary.wholeChordSegments selected) site) =
        if site.val.1 ∈ selected ∧ site.val.2 ∈ selected then -1 else 1 := by
    rcases boundary.wholeChordSegments_consistent selected site with ⟨first, second⟩
    rw [caiGorensteinCrossoverGraph_signature, ite_eq_left ⟨first, second⟩]
    by_cases first : site.val.1 ∈ selected <;>
      by_cases second : site.val.2 ∈ selected <;>
      simp [crossingDeletionWord, crossingPortSegment, arrivingSegment, first, second]
  simp_rw [localValue]
  unfold selectedCrossingSites
  rw [← Finset.prod_filter, Finset.prod_const]

end
end SymPlGH.Bridge.CaiGorenstein.ParabolicBoundary
