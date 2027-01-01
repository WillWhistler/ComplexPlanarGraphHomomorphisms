module

public import SymPlGH.Bridge.Map.MapPhysicalFaceGaugeSolvedAssignment

/-!
# The printed physical value in face and charge coordinates

The checked face-gauge instance has one satisfying extension of its
prefix and root-charge variables for every normalized face potential
and nonroot charge assignment.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Source
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Problem.CSP
open SymPlGH.Core.RankedRootedTree
open scoped Classical BigOperators

variable {code : MapCode} {hwell : code.WellFormed}
    {G R : Type} [Group G] [Fintype G]
    [CommSemiring R] [Nontrivial R] {faceCount : ℕ}
    {certificate : MapTreeCotreeCertificate code hwell}
    (matchData : PhysicalFaceGaugePaletteMatch
      certificate G R faceCount)

end SymPlGH.Bridge
