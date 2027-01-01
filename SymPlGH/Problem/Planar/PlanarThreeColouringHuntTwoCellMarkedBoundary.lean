module

public import SymPlGH.Problem.Planar.PlanarThreeColouringHuntMarkedCell
public import SymPlGH.Problem.Planar.PlanarPottsDisjointSumJoin

/-!
# Literal two-cell Hunt boundary with optional marks

Each cell is the 64-dart weak crossover or the 66-dart marked cell.
The first cell's east port joins the second cell's west port in the
horizontal case; its south port joins the second cell's north port in
the vertical case. The displayed face walks certify all eight choices
of orientation and two Boolean marks on the actual joined map.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Source

set_option maxRecDepth 8192

/-- `false` is the 64-dart unmarked cell; `true` is the 66-dart cell. -/
def huntOptionalMarkedCellInput (marked : Bool) : PlanarPottsInput :=
  if marked then huntMarkedCellInput else huntWeakCrossoverInput

/-- The physical exterior W,N,E,S port of either cell. -/
def huntOptionalMarkedCellPort (marked : Bool) (side : Fin 4) :
    Fin (huntOptionalMarkedCellInput marked).val.dartCount := by
  cases marked with
  | false => exact huntWeakCrossoverPort side
  | true => exact huntMarkedCellPort side

/-- The exterior face has eight positions per unmarked cell and seven
per marked cell. One join concatenates the two exterior faces. -/
def huntOptionalMarkedTwoCellOuterLength
    (firstMarked secondMarked : Bool) : ℕ :=
  if firstMarked then (if secondMarked then 14 else 15)
  else (if secondMarked then 15 else 16)

/-- `huntOptionalMarkedTwoCellOuterLength firstMarked secondMarked` is nonzero. -/
instance huntOptionalMarkedTwoCellOuterLength_neZero
    (firstMarked secondMarked : Bool) :
    NeZero (huntOptionalMarkedTwoCellOuterLength firstMarked secondMarked) :=
  ⟨by cases firstMarked <;> cases secondMarked <;> decide⟩

end SymPlGH.Problem
