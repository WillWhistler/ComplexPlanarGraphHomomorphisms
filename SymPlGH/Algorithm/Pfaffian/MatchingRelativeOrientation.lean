module

public import SymPlGH.Algorithm.Pfaffian.MatchingRepresentationSign

/-!
# Relative orientation equations for perfect matchings

Fixing one perfect matching removes the arbitrary common Pfaffian sign.
An orientation corrects all matching signs exactly when its character on
the symmetric difference with the reference matching equals the relative
intrinsic sign. This is the finite parity equation that a planar
Kasteleyn construction needs to solve. No planar existence claim is made
here.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open Finset
open scoped Classical
open scoped symmDiff

noncomputable section

/-- The unavoidable common sign is a unit: it is always `1` or `−1`.
An evaluator can therefore recover the unsigned partition by multiplying
the Pfaffian by the same sign. -/
theorem relativeSign_sq_one
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (base : Finset (Fin e))
    (hbase : IsPerfectSelection edges base)
    (flip : Fin e → Bool) :
    (orientationCharacter flip base *
        matchingSetSign edges base hbase) *
      (orientationCharacter flip base *
        matchingSetSign edges base hbase) = 1 := by
  have hchar := orientationCharacter_sq_one flip base
  have hsign := matchingSetSign_sq_one edges base hbase
  calc
    (orientationCharacter flip base *
        matchingSetSign edges base hbase) *
      (orientationCharacter flip base *
        matchingSetSign edges base hbase) =
      (orientationCharacter flip base *
        orientationCharacter flip base) *
      (matchingSetSign edges base hbase *
        matchingSetSign edges base hbase) := by ring
    _ = 1 := by rw [hchar, hsign, mul_one]

end
end SymPlGH.Algorithm.Pfaffian
