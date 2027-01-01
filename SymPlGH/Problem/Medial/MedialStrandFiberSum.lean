module

public import SymPlGH.Problem.Medial.MedialStrandBoundary
public import SymPlGH.Problem.Potts.PottsMedialSiteOrbitCount
public import SymPlGH.Source.Map.MapGeneratedComponents
public import Mathlib.Tactic
public import Mathlib
/-!
# The two-to-one medial strand sum

The straight-ahead strand-difference map is onto the planar
dart-bicycle space, and its kernel has two elements. Every weighted
sum depending only on the edge differences therefore has one factor
of two. The edge product below has one factor per pairing orbit,
so a loop or parallel edge remains one labelled occurrence.
-/

@[expose] public section

namespace SymPlGH.Medial

open SymPlGH.Source
open SymPlGH.Source.Permutation
open scoped Classical BigOperators

noncomputable section

noncomputable instance : AddCommGroup (ZMod 2) :=
  (ZMod.instField 2).toDivisionRing.toAddCommGroup

/-- A physical edge is one orbit of the fixed-point-free dart pairing. -/
abbrev SourceEdge
    (code : MapCode) (hwell : code.WellFormed) :=
  OrbitQuotient (code.pairingPermutation hwell)

end
end SymPlGH.Medial
