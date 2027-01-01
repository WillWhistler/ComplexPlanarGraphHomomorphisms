module

public import SymPlGH.Problem.Planar.PlanarThreeColouringOneInThreeClause
/-!
# Five accessible ports of the planar one-in-three clause

The local clause has a common outer face containing the two frame
anchors `(false, reference)` followed by the three Boolean signal
ports. Its third anchor colour is forced by the triangle, so only two
frame colours need to be propagated into a clause disk. A global
insertion also needs certified corridors and same-face corner data.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Source

/-- Distinct false and reference colours determine a full global
three-colour frame; the true colour is the unique third colour. -/
noncomputable def oneInThreeFrameOfPair
    (falseColour referenceColour : Fin 3)
    (hdistinct : falseColour ≠ referenceColour) :
    Equiv.Perm (Fin 3) :=
  Equiv.ofBijective
    (![falseColour, referenceColour,
        thirdColour falseColour referenceColour] : Fin 3 → Fin 3)
    (by
      fin_cases falseColour <;> fin_cases referenceColour <;>
        simp_all [thirdColour, Function.Bijective] <;> decide)

/-- The frame of a pair starts with the false colour. -/
@[simp] theorem oneInThreeFrameOfPair_false
    (falseColour referenceColour : Fin 3)
    (hdistinct : falseColour ≠ referenceColour) :
    oneInThreeFrameOfPair falseColour referenceColour hdistinct 0 =
      falseColour := rfl

/-- The frame of a pair continues with the reference colour. -/
@[simp] theorem oneInThreeFrameOfPair_reference
    (falseColour referenceColour : Fin 3)
    (hdistinct : falseColour ≠ referenceColour) :
    oneInThreeFrameOfPair falseColour referenceColour hdistinct 1 =
      referenceColour := rfl

/-- The frame of a pair ends with the third colour. -/
@[simp] theorem oneInThreeFrameOfPair_true
    (falseColour referenceColour : Fin 3)
    (hdistinct : falseColour ≠ referenceColour) :
    oneInThreeFrameOfPair falseColour referenceColour hdistinct 2 =
      thirdColour falseColour referenceColour := rfl

end SymPlGH.Problem
