module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPCaiGorensteinCrossingSites

/-!
# Ordered crossing lists of the complete chord passages

Each passage lists all its own crossing sites exactly once in
increasing order of their abscissas. The endpoints fit at either end
of the list. This order is used for the physical segments between
successive signed crossover gadgets.
-/

@[expose] public section

namespace SymPlGH.Bridge.CaiGorenstein

noncomputable section
open scoped Classical

/-- One crossing encountered along this chord. -/
abbrev CrossingOnChord {n : ℕ} (edge : BoundaryChord n) :=
  {site : BoundaryCrossing n // edge = site.val.1 ∨ edge = site.val.2}

/-- Every site of a chord, numbered in its geometric order. -/
structure OrderedCrossings {n : ℕ} (boundary : ParabolicBoundary n) (edge : BoundaryChord n) where
  count : ℕ
  sites : Fin count ≃ CrossingOnChord edge
  increasing : StrictMono (fun i => boundary.crossingAbscissa (sites i).val)

namespace ParabolicBoundary

variable {n : ℕ} (boundary : ParabolicBoundary n)

/-- Enumerate exactly the crossings along an open chord from its first
endpoint to its second. The empty list applies to uncrossed chords. -/
def orderedCrossings (edge : BoundaryChord n) : OrderedCrossings boundary edge := by
  letI : Fintype (CrossingOnChord edge) := Fintype.ofFinite _
  let x : CrossingOnChord edge ↪ ℝ := ⟨fun site => boundary.crossingAbscissa site.val,
    fun a b same => Subtype.ext (boundary.crossingAbscissa_injective_on_chord edge a.property b.property same)⟩
  let positions : Finset ℝ := (Finset.univ : Finset (CrossingOnChord edge)).map x
  let toPositions : CrossingOnChord edge ≃ {p // p ∈ positions} :=
    Equiv.ofBijective (fun site => ⟨x site, Finset.mem_map.mpr ⟨site, Finset.mem_univ _, rfl⟩⟩) (by
      constructor
      · intro a b same
        exact x.injective (congrArg Subtype.val same)
      · rintro ⟨p, present⟩
        obtain ⟨site, _, equal⟩ := Finset.mem_map.mp present
        exact ⟨site, Subtype.ext equal⟩)
  let ordered : Fin positions.card ≃o {p : ℝ // p ∈ positions} := positions.orderIsoOfFin rfl
  let sites := ordered.toEquiv.trans toPositions.symm
  refine ⟨positions.card, sites, ?_⟩
  have position (index : Fin positions.card) :
      boundary.crossingAbscissa (sites index).val = (ordered index).val := by
    exact congrArg Subtype.val (toPositions.apply_symm_apply (ordered index))
  intro a b less
  simp only [position]
  exact ordered.strictMono less

/-- The printed crossings lie strictly inside the passage. -/
theorem orderedCrossings_inside (edge : BoundaryChord n)
    (index : Fin (boundary.orderedCrossings edge).count) :
    (boundary.chord edge).HasInteriorAbscissa
      (boundary.crossingAbscissa ((boundary.orderedCrossings edge).sites index).val) :=
  ((boundary.chord_at_crossing_iff _ edge).mpr ((boundary.orderedCrossings edge).sites index).property).1

end ParabolicBoundary

end

end SymPlGH.Bridge.CaiGorenstein
