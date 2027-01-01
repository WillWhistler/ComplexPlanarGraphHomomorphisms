module

public import SymPlGH.Problem.Two.TwoSorted
public import SymPlGH.Problem.TwoSorted.TwoSortedBlock

/-!
# Moving two-shore quotient gauges into twin amplitudes

The quotient matrix is unchanged as a presented
block when a factor depending only on a left or right class moves into
the corresponding twin amplitude. Each class moment acquires that
factor raised to the degree. These identities do not require the
gauges to be roots of unity; that condition belongs to the construction
of the factors in the cited corollary.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open scoped BigOperators

variable {K : Type*} [CommSemiring K]
variable {leftColours rightColours leftClasses rightClasses : ℕ}

/-- A rectangular quotient matrix expanded by left and right twin
amplitudes. The two shores may have different class counts. -/
def phasedBlock
    (leftClass : Fin leftColours → Fin leftClasses)
    (rightClass : Fin rightColours → Fin rightClasses)
    (core : Fin leftClasses → Fin rightClasses → K)
    (leftAmplitude : Fin leftColours → K)
    (rightAmplitude : Fin rightColours → K)
    (a : Fin leftColours) (b : Fin rightColours) : K :=
  leftAmplitude a * core (leftClass a) (rightClass b) *
    rightAmplitude b

/-- A left and right diagonal gauge on the quotient block. -/
def gaugeCore
    (core : Fin leftClasses → Fin rightClasses → K)
    (leftGauge : Fin leftClasses → K)
    (rightGauge : Fin rightClasses → K)
    (i : Fin leftClasses) (j : Fin rightClasses) : K :=
  leftGauge i * core i j * rightGauge j

/-- Degree moments of all colours in a fixed quotient class. Repeated
amplitudes remain repeated because colours, rather than values, are
summed. -/
noncomputable def classMoment
    {colours classes : ℕ}
    (classOf : Fin colours → Fin classes)
    (amplitude : Fin colours → K)
    (i : Fin classes) (degree : ℕ) : K :=
  ∑ colour : Fin colours,
    if classOf colour = i then amplitude colour ^ degree else 0

/-- A fixed exact two-sorted presentation reconstructed from a
rectangular quotient, fibre amplitudes, and unchanged unary palettes. -/
def phasedPresentation
    (field : PlanarCounting.Statement.ExactFieldPresentation)
    (leftClass : Fin leftColours → Fin leftClasses)
    (rightClass : Fin rightColours → Fin rightClasses)
    (core : Fin leftClasses → Fin rightClasses → field.K)
    (leftAmplitude : Fin leftColours → field.K)
    (rightAmplitude : Fin rightColours → field.K)
    (leftFields : List (Fin leftColours → field.K))
    (rightFields : List (Fin rightColours → field.K)) :
    Presentation leftColours rightColours where
  field := field
  block := phasedBlock leftClass rightClass core
    leftAmplitude rightAmplitude
  leftFields := leftFields
  rightFields := rightFields

end SymPlGH.TwoSorted
