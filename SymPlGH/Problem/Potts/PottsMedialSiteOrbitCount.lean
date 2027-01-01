module

public import SymPlGH.Problem.Potts.PottsMedialSitePermutation
public import SymPlGH.Source.FinitePairing
public import SymPlGH.Source.OrbitCountRotation
public import SymPlGH.Source.Permutation.PermutationOrbitProductIdentity
public import Mathlib.Tactic

/-!
# One medial site orbit per source edge

The local four-port site rotation is a single quarter-turn on the
four Boolean port states above each source edge representative.
-/

@[expose] public section

namespace SymPlGH.Problem.PottsMedial

open SymPlGH.Source
open SymPlGH.Source.FinitePairing
open SymPlGH.Source.Permutation

/-- The four port positions of a site, with the first Boolean choosing
the paired source dart and the second choosing own or successor. -/
def quarterTurn : Equiv.Perm (Bool × Bool) :=
  siteRotation (Equiv.swap false true)
    (fun side => by cases side <;> decide)

end SymPlGH.Problem.PottsMedial
