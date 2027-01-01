module

public import SymPlGH.Source.Map.MapOrbitPortListCyclicRow
public import SymPlGH.Bridge.Challenge.ChallengeActiveRowOrbitTensor

/-!
# Exact cyclic numeric orbit rows of official vertices

The official port order of each positive-arity row follows the
numeric map rotation. Unit incidence makes its numeric darts
duplicate-free. Hence the numeric orbit list started at its first
port is exactly the ordered official row, including one-port rows.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Source
open SymPlGH.Source.MapCode

/-- Ordered numeric darts of one left-shore official row. -/
def officialLeftRowNumericDarts
    (raw : RawCode) (index : Fin raw.left.length) :
    List (Fin (raw.edgeCount * 2)) :=
  List.ofFn fun port : Fin (raw.left.get index).ports.length =>
    dartEquiv raw (edgeAt raw.left ⟨index, port⟩, false)

/-- The numeric dart row of a left vertex has one dart per port. -/
@[simp] theorem officialLeftRowNumericDarts_length
    (raw : RawCode) (index : Fin raw.left.length) :
    (officialLeftRowNumericDarts raw index).length =
      (raw.left.get index).ports.length := by
  simp [officialLeftRowNumericDarts]

/-- The numeric dart of a left row at a port is the index of the left dart of the edge at that
    port. -/
@[simp] theorem officialLeftRowNumericDarts_get
    (raw : RawCode) (index : Fin raw.left.length)
    (port : Fin (officialLeftRowNumericDarts raw index).length) :
    (officialLeftRowNumericDarts raw index).get port =
      dartEquiv raw
        (edgeAt raw.left
          ⟨index, Fin.cast
            (officialLeftRowNumericDarts_length raw index) port⟩,
          false) := by
  simp only [List.get_eq_getElem]
  simp only [officialLeftRowNumericDarts, List.getElem_ofFn]
  apply congrArg (fun j : Fin (raw.left.get index).ports.length =>
    dartEquiv raw (edgeAt raw.left ⟨index, j⟩, false))
  exact Fin.ext rfl

end SymPlGH.Bridge
