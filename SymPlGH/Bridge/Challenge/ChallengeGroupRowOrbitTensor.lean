module

public import SymPlGH.Bridge.Challenge.ChallengeActiveRowOrbitPorts
public import SymPlGH.Bridge.Challenge.ChallengeGroupMapLabels
public import SymPlGH.Core.ListIndexedWordLookup

/-!
# Ordered official row tables on numeric orbit words

The group label at each ordered official port can be read from any
numeric dart word containing that port. The table uses the official
port order, even when the numeric orbit word begins elsewhere or runs
in another cyclic phase. A wrong word length gives zero.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Source
open SymPlGH.Core

/-- Evaluate one official row from a numeric word covering its ports.
The explicit membership witness makes the coordinate lookup total. -/
def officialGroupRowOrbitTensor
    {G K : Type} [Group G] [Zero K]
    {d : ℕ} (side : List (Statement.Signature K d))
    (code : RawCode) (rotation : Equiv.Perm (Dart code))
    (states : Fin d ≃ G) (shore : Bool)
    (row : Row code.edgeCount)
    (tour : List (Fin (toMapCode code rotation).dartCount))
    (hports : ∀ j : Fin row.ports.length,
      dartEquiv code (row.ports.get j, shore) ∈ tour)
    (word : List G) : K :=
  if hlabel : row.label < side.length then
    let signature := side.get ⟨row.label, hlabel⟩
    if harity : row.ports.length = signature.arity then
      if hlength : word.length = tour.length then
        officialGroupSignatureTable signature states shore
          (fun port =>
            let j : Fin row.ports.length :=
              ⟨port.val, by simpa [harity] using port.isLt⟩
            indexedWordLookup tour
              (dartEquiv code (row.ports.get j, shore))
              (hports j) word hlength)
      else 0
    else 0
  else 0

end SymPlGH.Bridge
