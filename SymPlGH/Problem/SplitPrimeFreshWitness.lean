module

public import SymPlGH.Problem.FreshPrimeIndependence
public import SymPlGH.Problem.Nonplanar.NonplanarExactPurification

/-!
# A fresh prime for an exact split-prime character

The purification character has a free coordinate table and
a torsion factor. The next unused rational prime is independent of all
its values. The torsion factor is removed by one common finite order.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open SymPlGH.Core

/-- The shared exact-field split-prime character under the rational
algebra instance supplied by a fixed presentation. -/
noncomputable def splitPrimeCharacterExact
    (K G T J : Type)
    [Field K] [Algebra ℚ K]
    [CommGroup G] [CommGroup T] [Fintype J]
    (split : G ≃* (J → Multiplicative ℤ) × T)
    (original : G →* Kˣ) : G →* Kˣ := by
  letI : CharZero K := Algebra.charZero_of_charZero ℚ K
  exact SymPlGH.Core.splitPrimeCharacterInField
    (F := K) J split original

/-- The split prime character at `g` is the original character on the torsion part of `g` times the
    rational prime character of its free part. -/
theorem splitPrimeCharacterExact_factor
    (K G T J : Type)
    [Field K] [Algebra ℚ K]
    [CommGroup G] [CommGroup T] [Fintype J]
    (split : G ≃* (J → Multiplicative ℤ) × T)
    (original : G →* Kˣ) (g : G) :
    splitPrimeCharacterExact K G T J split original g =
      original (split.symm (1, (split g).2)) *
        rationalUnitsToExactField K
          (finiteRationalPrimeCharacter J (split g).1) := by
  change rationalUnitsToExactField K
      (finiteRationalPrimeCharacter J (split g).1) *
        original (split.symm (1, (split g).2)) = _
  ac_rfl

end SymPlGH.GHStatement
