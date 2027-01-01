module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPCaiGorensteinParabolicBoundary

/-!
# The exact crossing sites in the complete chord drawing

A crossing is indexed by the unique ordering of its two interleaved
chords. The underlying point has exactly those two open chords through
it. Along any given chord its incident crossing abscissas are distinct.
-/

@[expose] public section

namespace SymPlGH.Bridge.CaiGorenstein

noncomputable section

/-- A chord in the increasing boundary order. -/
abbrev BoundaryChord (n : ℕ) := {ends : Fin n × Fin n // ends.1 < ends.2}

/-- The orientation of an alternating pair in which the first left
endpoint comes first. -/
def BoundaryChord.Interleaves {n : ℕ} (first second : BoundaryChord n) : Prop :=
  first.val.1 < second.val.1 ∧ second.val.1 < first.val.2 ∧ first.val.2 < second.val.2

instance {n : ℕ} (first second : BoundaryChord n) : Decidable (first.Interleaves second) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

abbrev BoundaryCrossing (n : ℕ) :=
  {chords : BoundaryChord n × BoundaryChord n // chords.1.Interleaves chords.2}

namespace ParabolicBoundary

variable {n : ℕ} (boundary : ParabolicBoundary n)

/-- The literal upper half-plane arc of one ordered pair. -/
def chord (edge : BoundaryChord n) : ParabolicChord where
  left := boundary.position edge.val.1
  right := boundary.position edge.val.2
  ordered := boundary.position.strictMono edge.property

private theorem chord_injective : Function.Injective boundary.chord := by
  intro first second equality
  apply Subtype.ext
  exact Prod.ext (boundary.position.injective (congrArg ParabolicChord.left equality))
    (boundary.position.injective (congrArg ParabolicChord.right equality))

theorem chord_alternates {first second : BoundaryChord n}
    (crosses : first.Interleaves second) : (boundary.chord first).Alternates (boundary.chord second) :=
  Or.inl ⟨boundary.position.strictMono crosses.1, boundary.position.strictMono crosses.2.1,
    boundary.position.strictMono crosses.2.2⟩

/-- The unique real abscissa at a specified crossing. -/
def crossingAbscissa (site : BoundaryCrossing n) : ℝ :=
  Classical.choose (ParabolicChord.existsUnique_meets_of_alternating (boundary.chord_alternates site.property))

theorem crossingAbscissa_meets (site : BoundaryCrossing n) :
    (boundary.chord site.val.1).Meets (boundary.chord site.val.2) (boundary.crossingAbscissa site) :=
  (Classical.choose_spec (ParabolicChord.existsUnique_meets_of_alternating
    (boundary.chord_alternates site.property))).1

/-- The crossing point in unflattened straight-line coordinates. -/
def crossingPoint (site : BoundaryCrossing n) : ℝ × ℝ :=
  let x := boundary.crossingAbscissa site
  (x, x ^ 2 + (boundary.chord site.val.1).height x)

/-- An open chord at this crossing point is one of the two printed
chords of the site. -/
theorem chord_at_crossing_iff (site : BoundaryCrossing n) (edge : BoundaryChord n) :
    ((boundary.chord edge).HasInteriorAbscissa (boundary.crossingAbscissa site) ∧
      (boundary.crossingAbscissa site) ^ 2 + (boundary.chord edge).height (boundary.crossingAbscissa site) =
        (boundary.crossingPoint site).2) ↔ edge = site.val.1 ∨ edge = site.val.2 := by
  let x := boundary.crossingAbscissa site
  let first := boundary.chord site.val.1
  let second := boundary.chord site.val.2
  have meet : first.Meets second x := boundary.crossingAbscissa_meets site
  constructor
  · rintro ⟨inside, heightEq⟩
    by_contra neither
    have differentFirst : site.val.1 ≠ edge := fun equal => neither (Or.inl equal.symm)
    have differentSecond : site.val.2 ≠ edge := fun equal => neither (Or.inr equal.symm)
    have siteDistinct : site.val.1 ≠ site.val.2 := by
      intro equal
      have ordered := site.property.1
      rw [equal] at ordered
      exact (lt_irrefl _) ordered
    have thirdMeet : first.Meets (boundary.chord edge) x := by
      refine ⟨meet.1, inside, ?_⟩
      change x ^ 2 + (boundary.chord edge).height x = x ^ 2 + first.height x at heightEq
      exact (add_left_cancel heightEq).symm
    exact boundary.noTriple first second (boundary.chord edge)
      ⟨site.val.1.val.1, rfl⟩ ⟨site.val.1.val.2, rfl⟩
      ⟨site.val.2.val.1, rfl⟩ ⟨site.val.2.val.2, rfl⟩
      ⟨edge.val.1, rfl⟩ ⟨edge.val.2, rfl⟩
      (fun equal => siteDistinct (boundary.chord_injective equal))
      (fun equal => differentFirst (boundary.chord_injective equal))
      (fun equal => differentSecond (boundary.chord_injective equal)) x meet thirdMeet
  · rintro (rfl | rfl)
    · exact ⟨meet.1, rfl⟩
    · exact ⟨meet.2.1, congrArg (fun height => x ^ 2 + height) meet.2.2.symm⟩

/-- No two different indexed sites occupy the same physical point. -/
theorem crossingPoint_injective : Function.Injective boundary.crossingPoint := by
  intro one two equal
  have abscissa : boundary.crossingAbscissa one = boundary.crossingAbscissa two := congrArg Prod.fst equal
  have left : one.val.1 = two.val.1 ∨ one.val.1 = two.val.2 := by
    apply (boundary.chord_at_crossing_iff two one.val.1).mp
    rw [← abscissa, ← equal]
    exact (boundary.chord_at_crossing_iff one one.val.1).mpr (Or.inl rfl)
  have right : one.val.2 = two.val.1 ∨ one.val.2 = two.val.2 := by
    apply (boundary.chord_at_crossing_iff two one.val.2).mp
    rw [← abscissa, ← equal]
    exact (boundary.chord_at_crossing_iff one one.val.2).mpr (Or.inr rfl)
  have orderOne : one.val.1.val.1 < one.val.2.val.1 := one.property.1
  have orderTwo : two.val.1.val.1 < two.val.2.val.1 := two.property.1
  rcases left with left | left <;> rcases right with right | right
  · rw [left, right] at orderOne
    exact (lt_irrefl _ orderOne).elim
  · exact Subtype.ext (Prod.ext left right)
  · rw [left, right] at orderOne
    exact ((not_lt_of_gt orderTwo) orderOne).elim
  · rw [left, right] at orderOne
    exact (lt_irrefl _ orderOne).elim

/-- On one passage, the abscissa alone determines the incident site. -/
theorem crossingAbscissa_injective_on_chord (edge : BoundaryChord n)
    {one two : BoundaryCrossing n} (onOne : edge = one.val.1 ∨ edge = one.val.2)
    (onTwo : edge = two.val.1 ∨ edge = two.val.2)
    (same : boundary.crossingAbscissa one = boundary.crossingAbscissa two) : one = two := by
  have first := ((boundary.chord_at_crossing_iff one edge).mpr onOne).2
  have second := ((boundary.chord_at_crossing_iff two edge).mpr onTwo).2
  apply boundary.crossingPoint_injective
  apply Prod.ext same
  rw [← first, ← second, same]

end ParabolicBoundary

end

end SymPlGH.Bridge.CaiGorenstein
