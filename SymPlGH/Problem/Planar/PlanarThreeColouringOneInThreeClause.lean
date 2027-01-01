module

public import SymPlGH.Problem.Planar.PlanarThreeColouringBooleanNot
public import SymPlGH.Problem.Counting.CountingOneInThreeCNF
public import SymPlGH.Source.Map.MapComponentReachability

/-!
# A factor-one planar three-colouring clause cell

The three signal vertices lie on one face in occurrence order. Given a
triangle coloured `(false, reference, true)` and externally Boolean
signal colours, this finite map has exactly one colouring of its five
internal vertices precisely when one signal is true. The external
Boolean guards and propagation of the colour frame belong to a later
global construction; this is a checked local cell.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Source

/-- The dart's graph vertex. This table is constant around every
rotation cycle and gives the endpoints of the seventeen paired edges. -/
def oneInThreeClauseVertex : Fin 34 → Fin 11 := ![
  0, 1, 0, 2, 0, 6, 1, 2, 1, 7, 2, 10,
  3, 6, 3, 10, 4, 8, 4, 9, 5, 7,
  5, 8, 6, 10, 7, 9, 7, 10, 8, 9,
  9, 10]

/-- Anchor colours, three Boolean signals, and five private colours. -/
def oneInThreeClauseColour
    (bits : Fin 3 → Bool) (privateColour : Fin 5 → Fin 3) :
    Fin 11 → Fin 3 := ![
  0, 1, 2,
  boolSignalColour (bits 0),
  boolSignalColour (bits 1),
  boolSignalColour (bits 2),
  privateColour 0, privateColour 1, privateColour 2,
  privateColour 3, privateColour 4]

/-- The unique private-colour word for each satisfying input. Its value
on an unsatisfying input is immaterial. -/
def oneInThreeClausePrivate (bits : Fin 3 → Bool) :
    Fin 5 → Fin 3 :=
  if bits 0 then ![1, 2, 2, 1, 0]
  else if bits 1 then ![2, 2, 1, 0, 1]
  else ![2, 0, 1, 2, 1]

/-- Endpoints of the seventeen numbered graph edges. -/
def oneInThreeClauseEdge : Fin 17 → Fin 11 × Fin 11 := ![
  (0, 1), (0, 2), (0, 6), (1, 2), (1, 7), (2, 10),
  (3, 6), (3, 10), (4, 8), (4, 9), (5, 7), (5, 8),
  (6, 10), (7, 9), (7, 10), (8, 9), (9, 10)]

/-- A vertex colouring of the clause cell is proper on all its edges. -/
def OneInThreeClauseEdgesProper (colour : Fin 11 → Fin 3) : Prop :=
  ∀ edge : Fin 17,
    colour (oneInThreeClauseEdge edge).1 ≠
      colour (oneInThreeClauseEdge edge).2

instance (colour : Fin 11 → Fin 3) :
    Decidable (OneInThreeClauseEdgesProper colour) := by
  unfold OneInThreeClauseEdgesProper
  infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000 in
/-- The seventeen elementary edge constraints have a unique private
solution precisely for the three satisfying input patterns. -/
theorem oneInThreeClause_edges_iff_oneInThree :
    ∀ (bits : Fin 3 → Bool) (privateColour : Fin 5 → Fin 3),
      OneInThreeClauseEdgesProper
          (oneInThreeClauseColour bits privateColour) ↔
        OneInThree (bits 0) (bits 1) (bits 2) ∧
          privateColour = oneInThreeClausePrivate bits := by
  decide

end SymPlGH.Problem
