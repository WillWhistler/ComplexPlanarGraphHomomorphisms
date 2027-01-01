module

public import SymPlGH.Source.Map.MapVertexCornerJoin
public import SymPlGH.Source.Map.MapFaceCycleIterate
public import SymPlGH.Source.Permutation.PermutationSwapSafeWalk
public import SymPlGH.Source.Map.MapDisjointSumJoinFace
/-!
# Protected face arcs through a finite corner-join schedule

All joins use the same numbered dart carrier. Their rotation targets
are recorded at the moment of each join. If a face arc in the initial
map avoids every recorded target, the same numbered arc survives the
whole schedule pointwise. The join sites need not be distinct or
planar; those properties can be supplied separately by a caller.
-/

@[expose] public section

namespace SymPlGH.Source

/-- A map whose dart carrier has a fixed size, allowing a literal
list of numbered corner pairs to be applied at every stage. -/
abbrev FixedDartMap (n : ℕ) := {code : MapCode // code.dartCount = n}

namespace FixedDartMap

/-- Join the two vertex corners of a site in a fixed-dart map. -/
def join {n : ℕ} (state : FixedDartMap n)
    (site : Fin n × Fin n) : FixedDartMap n :=
  ⟨state.val.joinVertexCorners
      (Fin.cast state.property.symm site.1)
      (Fin.cast state.property.symm site.2),
    state.property⟩

/-- The face rotation of a fixed-dart map, as a function on `Fin n`. -/
def faceStep {n : ℕ} (state : FixedDartMap n) : Fin n → Fin n :=
  fun dart => Fin.cast state.property
    (state.val.faceRotation (Fin.cast state.property.symm dart))

/-- The rotation of a fixed-dart map, as a function on `Fin n`. -/
def rotationTarget {n : ℕ} (state : FixedDartMap n)
    (dart : Fin n) : Fin n :=
  Fin.cast state.property
    (state.val.rotation (Fin.cast state.property.symm dart))

/-- Join the corners of a list of sites in order. -/
def joinFold {n : ℕ} (state : FixedDartMap n)
    (sites : List (Fin n × Fin n)) : FixedDartMap n :=
  sites.foldl join state

/-- The actual rotation targets of every scheduled join, evaluated
against the map just before that join. -/
def joinTargets {n : ℕ} (state : FixedDartMap n) :
    List (Fin n × Fin n) → List (Fin n × Fin n)
  | [] => []
  | site :: rest =>
      (state.rotationTarget site.1, state.rotationTarget site.2) ::
        joinTargets (state.join site) rest

/-- A corner join keeps a map well formed. -/
theorem join_wellFormed {n : ℕ} (state : FixedDartMap n)
    (hwell : state.val.WellFormed) (site : Fin n × Fin n) :
    (state.join site).val.WellFormed :=
  state.val.joinVertexCorners_wellFormed hwell _ _

/-- A fold of corner joins keeps a map well formed. -/
theorem joinFold_wellFormed {n : ℕ} (state : FixedDartMap n)
    (hwell : state.val.WellFormed)
    (sites : List (Fin n × Fin n)) :
    (state.joinFold sites).val.WellFormed := by
  induction sites generalizing state with
  | nil => exact hwell
  | cons site rest ih =>
      exact ih (state.join site) (state.join_wellFormed hwell site)

end FixedDartMap

namespace MapCode

end MapCode
end SymPlGH.Source
