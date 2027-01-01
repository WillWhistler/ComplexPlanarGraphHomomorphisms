module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuTheorem57SparseCrossSignPhysical

/-!
# The exact remaining alternatives of the sparse crossed case

The two crossed coefficients are signs. The physical dressing is
charged at its actual scale, and the transformed top is read from an
actual binary diagonal. The zero-top, unit-top, square-minus-one, and
non-fourth-root outcomes are kept distinct.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu
open SymPlGH.Reduction.Exact
open SymPlGH.GHStatement

variable {K : Type} [Field K] {palette : Palette K 2}

/-- Source data for the nonzero-crossed, zero-other-pairs branch of
Cai–Fu Theorem 5.7. The sign assumption is literal in the original
coefficient field. -/
structure CaiFuSparseCrossSignSource
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false)) : Prop where
  even : FourEvenSupport source.sourceValue
  vacuum : source.sourceValue ![0,0,0,0] = 1
  outerRight : source.sourceValue ![0,0,1,1] = 0
  innerLeft : source.sourceValue ![0,1,1,0] = 0
  innerRight : source.sourceValue ![1,0,0,1] = 0
  outerLeft : source.sourceValue ![1,1,0,0] = 0
  betaSign : source.sourceValue ![0,1,0,1] = 1 ∨
    source.sourceValue ![0,1,0,1] = -1
  gammaSign : source.sourceValue ![1,0,1,0] = 1 ∨
    source.sourceValue ![1,0,1,0] = -1

/-- The scalar accumulated by the two optional sign attachments. -/
noncomputable def caiFuSparseCrossChargedScale
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (signScale : K) : K :=
  signScale ^ (caiFuSparseCrossSignPorts
    (source.sourceValue ![0,1,0,1])
    (source.sourceValue ![1,0,1,0])).length

/-- The normalized crossed top, in its exact cyclic orientation. -/
def caiFuSparseCrossTop
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false)) : K :=
  source.sourceValue ![1,1,1,1] *
    source.sourceValue ![1,0,1,0] *
    source.sourceValue ![0,1,0,1]

/-- The normalized nonmatchgate source has exactly the four
alternatives handled below. In particular, the top `-1` value is
excluded by the original determinant defect. -/
theorem CaiFuSparseCrossSignSource.top_cases
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (shape : CaiFuSparseCrossSignSource source)
    (defect : caiFuFourOuterDet source.sourceValue -
      caiFuFourInnerDet source.sourceValue ≠ 0) :
    caiFuSparseCrossTop source = 0 ∨
    caiFuSparseCrossTop source = 1 ∨
    (caiFuSparseCrossTop source) ^ 2 = -1 ∨
    (caiFuSparseCrossTop source ≠ 0 ∧
      (caiFuSparseCrossTop source) ^ 4 ≠ 1) := by
  have betaSquare : (source.sourceValue ![0,1,0,1]) ^ 2 = 1 := by
    rcases shape.betaSign with h | h <;> rw [h] <;> ring
  have gammaSquare : (source.sourceValue ![1,0,1,0]) ^ 2 = 1 := by
    rcases shape.gammaSign with h | h <;> rw [h] <;> ring
  exact caiFuSparseCrossTop_cases _ (caiFuSparseCrossTop_ne_neg_one
    source.sourceValue shape.vacuum shape.outerRight shape.innerLeft
    shape.innerRight shape.outerLeft betaSquare gammaSquare defect)

/-- Source-facing version: the published outside-matchgate condition
is enough for the top alternative; no determinant premise must be
added by the caller. -/
theorem CaiFuSparseCrossSignSource.top_cases_of_nonmatchgate [CharZero K]
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (shape : CaiFuSparseCrossSignSource source)
    (outside : ¬ CaiFuMatchgateIdentities
      (caiFuActualMatchgateCoefficients source)) :
    caiFuSparseCrossTop source = 0 ∨
    caiFuSparseCrossTop source = 1 ∨
    (caiFuSparseCrossTop source) ^ 2 = -1 ∨
    (caiFuSparseCrossTop source ≠ 0 ∧
      (caiFuSparseCrossTop source) ^ 4 ≠ 1) := by
  have coefficientEven : CaiFuCoefficientEvenParity
      (caiFuActualMatchgateCoefficients source) := by
    intro support odd
    change source.sourceValue (binaryWordOfSupport support) = 0
    apply shape.even
    rw [caiFuHammingWeight_eq_binaryOneCount,
      binaryOneCount_wordOfSupport]
    exact Nat.odd_iff.mp odd
  have defect : caiFuFourOuterDet source.sourceValue -
      caiFuFourInnerDet source.sourceValue ≠ 0 := by
    intro zero
    apply outside
    apply (caiFuActualEvenFour_matchgate_iff_determinants source
      coefficientEven shape.vacuum).mpr
    simpa [caiFuFourOuterDet, caiFuFourInnerDet,
      shape.vacuum] using (sub_eq_zero.mp zero)
  exact shape.top_cases source defect

end SymPlGH.Bridge
