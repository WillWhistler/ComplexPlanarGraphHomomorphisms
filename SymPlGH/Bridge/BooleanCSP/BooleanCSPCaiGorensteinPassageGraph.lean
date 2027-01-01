module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPCaiGorensteinOrderedPassages
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPCaiGorensteinCrossoverMatchgate

/-!
# The graph obtained by replacing every crossed chord pair

Each chord is a passage with one segment between consecutive sites.
The segment at its first endpoint carries the matrix weight. At a
crossing the first chord uses ports 0 and 2 and the second uses ports
1 and 3. All other edges are the actual seven-edge signed gadgets.
-/

@[expose] public section

namespace SymPlGH.Bridge.CaiGorenstein

open PlanarHom PlanarHom.MultiGraph

noncomputable section
open scoped Classical

abbrev CrossoverVertex := Fin 4 ⊕ Fin 2
abbrev PassageInternalVertex (n : ℕ) := BoundaryCrossing n × CrossoverVertex
abbrev PassageVertex (n : ℕ) := Fin n ⊕ PassageInternalVertex n
abbrev PassageSegment {n : ℕ} (boundary : ParabolicBoundary n) :=
  Σ edge : BoundaryChord n, Fin ((boundary.orderedCrossings edge).count + 1)
abbrev PassageEdge {n : ℕ} (boundary : ParabolicBoundary n) :=
  PassageSegment boundary ⊕ (BoundaryCrossing n × Fin 7)

/-- The port encountered on the first side of a crossing along a
specified passage. -/
def arrivalPort {n : ℕ} (edge : BoundaryChord n) (site : BoundaryCrossing n) : Fin 4 :=
  if edge = site.val.1 then 0 else 1

/-- The opposite port through which the same passage leaves. -/
def departurePort {n : ℕ} (edge : BoundaryChord n) (site : BoundaryCrossing n) : Fin 4 :=
  if edge = site.val.1 then 2 else 3

private theorem arrivalPort_lt_two {n : ℕ} (edge : BoundaryChord n) (site : BoundaryCrossing n) :
    (arrivalPort edge site).val < 2 := by
  by_cases first : edge = site.val.1 <;> simp [arrivalPort, first]

private theorem departurePort_ge_two {n : ℕ} (edge : BoundaryChord n) (site : BoundaryCrossing n) :
    2 ≤ (departurePort edge site).val := by
  by_cases first : edge = site.val.1 <;> simp [departurePort, first]

private theorem departurePort_ne_arrivalPort {n : ℕ} {edge : BoundaryChord n}
    {before after : BoundaryCrossing n} : departurePort edge before ≠ arrivalPort edge after := by
  intro equal
  have departure := departurePort_ge_two edge before
  rw [equal] at departure
  exact (not_lt_of_ge departure) (arrivalPort_lt_two edge after)

namespace ParabolicBoundary

variable {n : ℕ} (boundary : ParabolicBoundary n)

/-- A segment starts at the old left endpoint or the preceding
crossing's departure port. -/
def segmentSource (segment : PassageSegment boundary) : PassageVertex n :=
  let ordered := boundary.orderedCrossings segment.1
  if zero : segment.2.val = 0 then Sum.inl segment.1.val.1
  else
    let site := (ordered.sites ⟨segment.2.val - 1, by
      change segment.2.val - 1 < (boundary.orderedCrossings segment.1).count
      have bound := segment.2.isLt
      omega⟩).val
    Sum.inr (site, Sum.inl (departurePort segment.1 site))

/-- A segment ends at the next crossing's arrival port or at the
old right endpoint. -/
def segmentTarget (segment : PassageSegment boundary) : PassageVertex n :=
  let ordered := boundary.orderedCrossings segment.1
  if next : segment.2.val < ordered.count then
    let site := (ordered.sites ⟨segment.2.val, next⟩).val
    Sum.inr (site, Sum.inl (arrivalPort segment.1 site))
  else Sum.inl segment.1.val.2

private theorem segmentEnds_distinct (segment : PassageSegment boundary) :
    boundary.segmentSource segment ≠ boundary.segmentTarget segment := by
  by_cases start : segment.2.val = 0
  · simp only [segmentSource, segmentTarget, dite_eq_left start]
    split_ifs
    · simp
    · exact fun same => (ne_of_lt segment.1.property) (Sum.inl.inj same)
  · simp only [segmentSource, segmentTarget, dite_eq_right start]
    split_ifs
    · intro same
      have ports := Sum.inl.inj (congrArg Prod.snd (Sum.inr.inj same))
      exact departurePort_ne_arrivalPort ports
    · simp

/-- The segment before a crossing presents its exact arrival port. -/
theorem segmentTarget_before_crossing (edge : BoundaryChord n)
    (index : Fin (boundary.orderedCrossings edge).count) :
    boundary.segmentTarget ⟨edge, index.castSucc⟩ =
      let site := ((boundary.orderedCrossings edge).sites index).val
      Sum.inr (site, Sum.inl (arrivalPort edge site)) := by
  simp [segmentTarget, index.isLt]

/-- The segment after a crossing starts at its exact opposite port. -/
theorem segmentSource_after_crossing (edge : BoundaryChord n)
    (index : Fin (boundary.orderedCrossings edge).count) :
    boundary.segmentSource ⟨edge, index.succ⟩ =
      let site := ((boundary.orderedCrossings edge).sites index).val
      Sum.inr (site, Sum.inl (departurePort edge site)) := by
  simp [segmentSource]

/-- The complete incidence graph before choosing finite numeric
indices. Crossing gadget edges and passage segments have disjoint
edge types. -/
def passageGraph : MultiGraph (PassageVertex n) (PassageEdge boundary) where
  src := Sum.elim boundary.segmentSource fun entry =>
    Sum.inr (entry.1, (caiGorensteinCrossoverGraph ℚ).source entry.2)
  dst := Sum.elim boundary.segmentTarget fun entry =>
    Sum.inr (entry.1, (caiGorensteinCrossoverGraph ℚ).target entry.2)

theorem passageGraph_distinct (edge : PassageEdge boundary) :
    boundary.passageGraph.src edge ≠ boundary.passageGraph.dst edge := by
  cases edge with
  | inl segment => exact boundary.segmentEnds_distinct segment
  | inr localEdge =>
      intro equal
      exact (caiGorensteinCrossoverGraph ℚ).distinct localEdge.2
        (congrArg Prod.snd (Sum.inr.inj equal))

/-- Place the desired coefficient on the first segment of each
passage and unit weights on its other segments. -/
def passageWeight {K : Type} [Field K] (matrix : Matrix (Fin n) (Fin n) K) : PassageEdge boundary → K
  | .inl segment => if segment.2.val = 0 then matrix segment.1.val.1 segment.1.val.2 else 1
  | .inr gadget => (caiGorensteinCrossoverGraph K).weight gadget.2

end ParabolicBoundary

end

end SymPlGH.Bridge.CaiGorenstein
