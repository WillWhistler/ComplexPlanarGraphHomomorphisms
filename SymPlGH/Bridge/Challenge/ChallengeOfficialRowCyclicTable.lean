module

public import SymPlGH.Core.ListIndexedWordLookup
public import Mathlib.Data.List.Rotate
public import Mathlib.Data.List.Nodup
public import Mathlib.Tactic
public import SymPlGH.Bridge.Map.MapPhysicalFaceGaugePaletteFamily

/-!
# A cyclic official row reads one fixed palette table

The official row-orbit decoder looks up every ordered port in a
canonical numeric tour. If that tour is a cyclic rotation of the
ordered row's numeric darts, duplicate-free lookup is precisely a
cyclic reading of its selected signature table.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Source
open SymPlGH.Core

/-- The numeric darts of an official row on a shore. -/
def officialRowNumericDarts
    (raw : RawCode) (shore : Bool)
    (row : Row raw.edgeCount) :
    List (Fin (raw.edgeCount * 2)) :=
  List.ofFn fun port : Fin row.ports.length =>
    dartEquiv raw (row.ports.get port, shore)

/-- A row has as many numeric darts as ports. -/
@[simp] theorem officialRowNumericDarts_length
    (raw : RawCode) (shore : Bool)
    (row : Row raw.edgeCount) :
    (officialRowNumericDarts raw shore row).length =
      row.ports.length := by
  simp [officialRowNumericDarts]

end SymPlGH.Bridge
