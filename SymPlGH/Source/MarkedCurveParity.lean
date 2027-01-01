module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Nat.Bits
public import Batteries.Tactic.Alias
public import Batteries.Tactic.SeqFocus
public import Mathlib.Data.Int.DivMod
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Finite crossing parity for marked curves in a disc

A marked walk records successive regions occupied by one curve. A side
certificate for a second curve assigns a bit to each region and certifies
that the first curve changes side exactly at its transversal crossings
with the second. This finite interface isolates the topological task:
constructing side certificates from a planar rotation system. The
telescoping theorem then handles repeated visits and self-intersections
without a simplicity hypothesis on either curve.

Boundary points are numbered clockwise. The open cyclic interval from
`first` to `last` represents one side of a reference boundary arc. Two
pairs of ends alternate exactly when one end of the first pair lies in
this interval and the other does not.
-/

@[expose] public section

namespace SymPlGH.Source.MarkedCurve

/-- A finite directed walk of allowed elementary moves. -/
inductive Walk {Region : Type} (Step : Region → Region → Type) :
    Region → Region → Type
  | refl (region : Region) : Walk Step region region
  | cons {first middle last : Region}
      (move : Step first middle)
      (remaining : Walk Step middle last) :
      Walk Step first last

/-- Crossing data whose side bit changes precisely on transversal
crossings with a fixed reference curve. The condition is imposed only
on moves that actually occur in the finite route graph. -/
structure SideCertificate {Region : Type}
    (Step : Region → Region → Type) where
  side : Region → Bool
  crosses : {first last : Region} → Step first last → Bool
  crossing_eq_sideChange :
    ∀ {first last} (move : Step first last),
      crosses move = (side first ^^ side last)

/-- The literal number of transversal crossings on a finite walk. -/
def crossingCount {Region : Type}
    {Step : Region → Region → Type}
    (certificate : SideCertificate Step)
    {first last : Region} : Walk Step first last → ℕ
  | .refl _ => 0
  | .cons move remaining =>
      (if certificate.crosses move then 1 else 0) +
        crossingCount certificate remaining

/-- Strict clockwise interval between two numbered boundary points. -/
def CyclicBetween {boundaryCount : ℕ}
    (first last point : Fin boundaryCount) : Prop :=
  if first.val < last.val then
    first.val < point.val ∧ point.val < last.val
  else
    first.val < point.val ∨ point.val < last.val

/-- Whether a point lies cyclically between two boundary points is decidable. -/
instance instDecidableCyclicBetween {boundaryCount : ℕ}
    (first last point : Fin boundaryCount) :
    Decidable (CyclicBetween first last point) := by
  unfold CyclicBetween
  infer_instance

/-- The two pairs of boundary ends alternate in cyclic order. The
formula is independent of which side of the second arc was called `1`. -/
def EndsAlternate {boundaryCount : ℕ}
    (first last referenceFirst referenceLast : Fin boundaryCount) : Prop :=
  decide (CyclicBetween referenceFirst referenceLast first) ^^
    decide (CyclicBetween referenceFirst referenceLast last) = true

/-- Whether two pairs of ends alternate on the boundary is decidable. -/
instance instDecidableEndsAlternate {boundaryCount : ℕ}
    (first last referenceFirst referenceLast : Fin boundaryCount) :
    Decidable
      (EndsAlternate first last referenceFirst referenceLast) := by
  unfold EndsAlternate
  infer_instance

/-- In a finite marked disc, each numbered boundary point occupies one
region of the route graph. -/
structure BoundaryMarking (Region : Type) (boundaryCount : ℕ) where
  regionAt : Fin boundaryCount → Region

end SymPlGH.Source.MarkedCurve
