module

public import SymPlGH.Bridge.Challenge.ChallengeOfficialRowOrbitOrder

/-!
# Exact right-shore cyclic numeric orbit rows

The right-shore analogue keeps the side tag used by the official
inverse-dart table decoder.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Source
open SymPlGH.Source.MapCode

/-- Ordered numeric darts of one right-shore official row. -/
def officialRightRowNumericDarts
    (raw : RawCode) (index : Fin raw.right.length) :
    List (Fin (raw.edgeCount * 2)) :=
  List.ofFn fun port : Fin (raw.right.get index).ports.length =>
    dartEquiv raw (edgeAt raw.right ⟨index, port⟩, true)

/-- The numeric dart row of a right vertex has one dart per port. -/
@[simp] theorem officialRightRowNumericDarts_length
    (raw : RawCode) (index : Fin raw.right.length) :
    (officialRightRowNumericDarts raw index).length =
      (raw.right.get index).ports.length := by
  simp [officialRightRowNumericDarts]

/-- The numeric dart at a port of a right row is the `true` dart of the edge at that port. -/
@[simp] theorem officialRightRowNumericDarts_get
    (raw : RawCode) (index : Fin raw.right.length)
    (port : Fin (officialRightRowNumericDarts raw index).length) :
    (officialRightRowNumericDarts raw index).get port =
      dartEquiv raw
        (edgeAt raw.right
          ⟨index, Fin.cast
            (officialRightRowNumericDarts_length raw index) port⟩,
          true) := by
  simp only [List.get_eq_getElem]
  simp only [officialRightRowNumericDarts, List.getElem_ofFn]
  apply congrArg (fun j : Fin (raw.right.get index).ports.length =>
    dartEquiv raw (edgeAt raw.right ⟨index, j⟩, true))
  exact Fin.ext rfl

end SymPlGH.Bridge
