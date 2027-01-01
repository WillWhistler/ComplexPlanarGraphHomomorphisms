module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPCaiGorensteinPassageGraph

/-!
# Incidence of trimmed chord segments

A crossover port has one incident segment, indexed by its position
in one of the two chords. The original ports see just the first and
last segments, with the same incidences as the original chords.
-/

@[expose] public section

namespace SymPlGH.Bridge.CaiGorenstein

open scoped Classical
noncomputable section

variable {n : ℕ}

theorem BoundaryCrossing.first_ne_second (site : BoundaryCrossing n) : site.val.1 ≠ site.val.2 := by
  intro same
  exact (lt_irrefl _) (by simpa only [same] using site.property.1)

private theorem arrivalPort_injective_on_site {site : BoundaryCrossing n} {first second : BoundaryChord n}
    (onFirst : first = site.val.1 ∨ first = site.val.2)
    (onSecond : second = site.val.1 ∨ second = site.val.2)
    (same : arrivalPort first site = arrivalPort second site) : first = second := by
  rcases onFirst with rfl | rfl <;> rcases onSecond with rfl | rfl
  · rfl
  · simp [arrivalPort, site.first_ne_second.symm] at same
  · simp [arrivalPort, site.first_ne_second.symm] at same
  · rfl

private theorem departurePort_injective_on_site {site : BoundaryCrossing n} {first second : BoundaryChord n}
    (onFirst : first = site.val.1 ∨ first = site.val.2)
    (onSecond : second = site.val.1 ∨ second = site.val.2)
    (same : departurePort first site = departurePort second site) : first = second := by
  rcases onFirst with rfl | rfl <;> rcases onSecond with rfl | rfl
  · rfl
  · simp [departurePort, site.first_ne_second.symm] at same
  · simp [departurePort, site.first_ne_second.symm] at same
  · rfl

private theorem arrival_ne_departure (first second : BoundaryChord n) (site other : BoundaryCrossing n) :
    arrivalPort first site ≠ departurePort second other := by
  by_cases one : first = site.val.1 <;> by_cases two : second = other.val.1 <;>
    simp [arrivalPort, departurePort, one, two]

namespace ParabolicBoundary

variable (boundary : ParabolicBoundary n)

/-- The segment entering this crossing on the specified chord. -/
def arrivingSegment (edge : BoundaryChord n) (site : CrossingOnChord edge) : PassageSegment boundary :=
  ⟨edge, ((boundary.orderedCrossings edge).sites.symm site).castSucc⟩

/-- The segment leaving this crossing on the specified chord. -/
def departingSegment (edge : BoundaryChord n) (site : CrossingOnChord edge) : PassageSegment boundary :=
  ⟨edge, ((boundary.orderedCrossings edge).sites.symm site).succ⟩

/-- The first and last segment indices are allowed to coincide on an
uncrossed chord. -/
theorem segmentSource_eq_external_iff (segment : PassageSegment boundary) (port : Fin n) :
    boundary.segmentSource segment = .inl port ↔
      segment.2.val = 0 ∧ segment.1.val.1 = port := by
  by_cases start : segment.2.val = 0 <;> simp [segmentSource, start]

theorem segmentTarget_eq_external_iff (segment : PassageSegment boundary) (port : Fin n) :
    boundary.segmentTarget segment = .inl port ↔
      segment.2.val = (boundary.orderedCrossings segment.1).count ∧ segment.1.val.2 = port := by
  by_cases next : segment.2.val < (boundary.orderedCrossings segment.1).count
  · have different := ne_of_lt next
    simp [segmentTarget, next, different]
  · have bound := segment.2.isLt
    have last : segment.2.val = (boundary.orderedCrossings segment.1).count := by omega
    simp [segmentTarget, last]

theorem segmentTarget_eq_arriving_iff (segment : PassageSegment boundary) (edge : BoundaryChord n)
    (site : CrossingOnChord edge) :
    boundary.segmentTarget segment = .inr (site.val, .inl (arrivalPort edge site.val)) ↔
      segment = boundary.arrivingSegment edge site := by
  constructor
  · rintro equal
    rcases segment with ⟨chord, slot⟩
    by_cases next : slot.val < (boundary.orderedCrossings chord).count
    · let index : Fin (boundary.orderedCrossings chord).count := ⟨slot.val, next⟩
      let found := (boundary.orderedCrossings chord).sites index
      have slotCast : index.castSucc = slot := Fin.ext rfl
      have printed := boundary.segmentTarget_before_crossing chord index
      rw [slotCast] at printed
      rw [printed] at equal
      change Sum.inr (found.val, Sum.inl (arrivalPort chord found.val)) = _ at equal
      have siteEqual : found.val = site.val := congrArg Prod.fst (Sum.inr.inj equal)
      have portEqual : arrivalPort chord site.val = arrivalPort edge site.val := by
        have ports := Sum.inl.inj (congrArg Prod.snd (Sum.inr.inj equal))
        simpa only [siteEqual] using ports
      have on : chord = site.val.val.1 ∨ chord = site.val.val.2 := by
        simpa only [siteEqual] using found.property
      have chordEqual := arrivalPort_injective_on_site on site.property portEqual
      subst chord
      have foundEqual : found = site := Subtype.ext siteEqual
      have indexEqual : index = (boundary.orderedCrossings edge).sites.symm site := by
        apply (boundary.orderedCrossings edge).sites.injective
        change found = _
        rw [Equiv.apply_symm_apply]
        exact foundEqual
      rw [← slotCast, indexEqual]
      rfl
    · simp [segmentTarget, next] at equal
  · rintro rfl
    unfold arrivingSegment
    rw [boundary.segmentTarget_before_crossing, Equiv.apply_symm_apply]

theorem segmentSource_eq_departing_iff (segment : PassageSegment boundary) (edge : BoundaryChord n)
    (site : CrossingOnChord edge) :
    boundary.segmentSource segment = .inr (site.val, .inl (departurePort edge site.val)) ↔
      segment = boundary.departingSegment edge site := by
  constructor
  · rintro equal
    rcases segment with ⟨chord, slot⟩
    by_cases start : slot.val = 0
    · simp [segmentSource, start] at equal
    · let index : Fin (boundary.orderedCrossings chord).count := ⟨slot.val - 1, by
        have bound := slot.isLt
        omega⟩
      let found := (boundary.orderedCrossings chord).sites index
      have slotSucc : index.succ = slot := by
        apply Fin.ext
        change slot.val - 1 + 1 = slot.val
        omega
      have printed := boundary.segmentSource_after_crossing chord index
      rw [slotSucc] at printed
      rw [printed] at equal
      change Sum.inr (found.val, Sum.inl (departurePort chord found.val)) = _ at equal
      have siteEqual : found.val = site.val := congrArg Prod.fst (Sum.inr.inj equal)
      have portEqual : departurePort chord site.val = departurePort edge site.val := by
        have ports := Sum.inl.inj (congrArg Prod.snd (Sum.inr.inj equal))
        simpa only [siteEqual] using ports
      have on : chord = site.val.val.1 ∨ chord = site.val.val.2 := by
        simpa only [siteEqual] using found.property
      have chordEqual := departurePort_injective_on_site on site.property portEqual
      subst chord
      have foundEqual : found = site := Subtype.ext siteEqual
      have indexEqual : index = (boundary.orderedCrossings edge).sites.symm site := by
        apply (boundary.orderedCrossings edge).sites.injective
        change found = _
        rw [Equiv.apply_symm_apply]
        exact foundEqual
      rw [← slotSucc, indexEqual]
      rfl
  · rintro rfl
    unfold departingSegment
    rw [boundary.segmentSource_after_crossing, Equiv.apply_symm_apply]

private theorem segmentSource_ne_arrival (segment : PassageSegment boundary) (edge : BoundaryChord n)
    (site : BoundaryCrossing n) :
    boundary.segmentSource segment ≠ .inr (site, .inl (arrivalPort edge site)) := by
  by_cases start : segment.2.val = 0
  · (simp only [segmentSource, dite_eq_left start]; exact Sum.inl_ne_inr)
  · intro equal
    simp only [segmentSource, dite_eq_right start] at equal
    have ports := Sum.inl.inj (congrArg Prod.snd (Sum.inr.inj equal))
    exact arrival_ne_departure _ _ _ _ ports.symm

private theorem segmentTarget_ne_departure (segment : PassageSegment boundary) (edge : BoundaryChord n)
    (site : BoundaryCrossing n) :
    boundary.segmentTarget segment ≠ .inr (site, .inl (departurePort edge site)) := by
  by_cases next : segment.2.val < (boundary.orderedCrossings segment.1).count
  · intro equal
    simp only [segmentTarget, dite_eq_left next] at equal
    have ports := Sum.inl.inj (congrArg Prod.snd (Sum.inr.inj equal))
    exact arrival_ne_departure _ _ _ _ ports
  · (simp only [segmentTarget, dite_eq_right next]; exact Sum.inl_ne_inr)

/-- Port order is arrival on the first chord, arrival on the second,
departure on the first, and departure on the second. -/
def crossingPortSegment (site : BoundaryCrossing n) : Fin 4 → PassageSegment boundary :=
  ![boundary.arrivingSegment site.val.1 ⟨site, Or.inl rfl⟩,
    boundary.arrivingSegment site.val.2 ⟨site, Or.inr rfl⟩,
    boundary.departingSegment site.val.1 ⟨site, Or.inl rfl⟩,
    boundary.departingSegment site.val.2 ⟨site, Or.inr rfl⟩]

/-- Each of the four local ports sees exactly its designated segment. -/
theorem segment_incident_crossingPort_iff (segment : PassageSegment boundary)
    (site : BoundaryCrossing n) (port : Fin 4) :
    (boundary.segmentSource segment = .inr (site, .inl port) ∨
      boundary.segmentTarget segment = .inr (site, .inl port)) ↔
      segment = boundary.crossingPortSegment site port := by
  have before (edge : BoundaryChord n) (atSite : CrossingOnChord edge) :
      (boundary.segmentSource segment = .inr (atSite.val, .inl (arrivalPort edge atSite.val)) ∨
        boundary.segmentTarget segment = .inr (atSite.val, .inl (arrivalPort edge atSite.val))) ↔
      segment = boundary.arrivingSegment edge atSite := by
    rw [or_iff_right (boundary.segmentSource_ne_arrival segment edge atSite.val)]
    exact boundary.segmentTarget_eq_arriving_iff segment edge atSite
  have after (edge : BoundaryChord n) (atSite : CrossingOnChord edge) :
      (boundary.segmentSource segment = .inr (atSite.val, .inl (departurePort edge atSite.val)) ∨
        boundary.segmentTarget segment = .inr (atSite.val, .inl (departurePort edge atSite.val))) ↔
      segment = boundary.departingSegment edge atSite := by
    rw [or_iff_left (boundary.segmentTarget_ne_departure segment edge atSite.val)]
    exact boundary.segmentSource_eq_departing_iff segment edge atSite
  fin_cases port
  · simpa [arrivalPort, crossingPortSegment] using before site.val.1 ⟨site, Or.inl rfl⟩
  · simpa [arrivalPort, crossingPortSegment, site.first_ne_second.symm] using before site.val.2 ⟨site, Or.inr rfl⟩
  · simpa [departurePort, crossingPortSegment] using after site.val.1 ⟨site, Or.inl rfl⟩
  · simpa [departurePort, crossingPortSegment, site.first_ne_second.symm] using after site.val.2 ⟨site, Or.inr rfl⟩

/-- The two central vertices can only be matched by an edge of their
own crossover cell. -/
theorem segment_not_incident_crossoverInterior (segment : PassageSegment boundary)
    (site : BoundaryCrossing n) (vertex : Fin 2) :
    ¬ (boundary.segmentSource segment = .inr (site, .inr vertex) ∨
      boundary.segmentTarget segment = .inr (site, .inr vertex)) := by
  have source : boundary.segmentSource segment ≠ .inr (site, .inr vertex) := by
    by_cases start : segment.2.val = 0
    · (simp only [segmentSource, dite_eq_left start]; exact Sum.inl_ne_inr)
    · intro equal
      simp only [segmentSource, dite_eq_right start] at equal
      exact Sum.inl_ne_inr (congrArg Prod.snd (Sum.inr.inj equal))
  have target : boundary.segmentTarget segment ≠ .inr (site, .inr vertex) := by
    by_cases next : segment.2.val < (boundary.orderedCrossings segment.1).count
    · intro equal
      simp only [segmentTarget, dite_eq_left next] at equal
      exact Sum.inl_ne_inr (congrArg Prod.snd (Sum.inr.inj equal))
    · (simp only [segmentTarget, dite_eq_right next]; exact Sum.inl_ne_inr)
  exact not_or.mpr ⟨source, target⟩

end ParabolicBoundary
end
end SymPlGH.Bridge.CaiGorenstein
