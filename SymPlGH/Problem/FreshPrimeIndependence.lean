module

public import SymPlGH.Problem.SeparatedPrimeProductMaps
public import SymPlGH.Core.SplitPrimeCharacterField
public import SymPlGH.Core.Finite.FinitePrimeSeparation
/-!
# Fresh prime coordinates for GH product recovery

The finite rational-prime character already embeds a free exponent
table into rational units. Adding one new coordinate gives an explicit
unit whose powers cannot equal a quotient of products supported only
on the old coordinates. This supplies the local independence resource
used by the promotion interpolation theorem.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open SymPlGH.Core

variable {I J : Type} [Fintype J]

/-- Embed rational units into any field with a rational algebra map. -/
noncomputable def rationalUnitsToExactField
    (K : Type) [Field K] [Algebra ℚ K] : ℚˣ →* Kˣ := by
  letI : CharZero K := Algebra.charZero_of_charZero ℚ K
  exact SymPlGH.Core.rationalUnitsToField (F := K)

end SymPlGH.GHStatement
