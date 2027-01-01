module

public import SymPlGH.Problem.Cyclic.CyclicClosedQuery
public import SymPlGH.Problem.Cyclic.CyclicNormalizedBoundary

/-!
# Costed comparison with the unitary cyclic palette

The cyclic query writes its tags after the exact coefficient change
and edge scaling. In the reverse direction, tag erasure leaves the
graph and marks to be read through the inverse scalar comparison.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Bridge SymPlGH.Reduction.Exact
open scoped Classical

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {E : ExactFieldPresentation}

abbrev CyclicUnitaryQueries.ValueBits (F : ExactFieldPresentation) :=
  valueBitEncoding F.toValueCodecPresentation
open CyclicUnitaryQueries

/-- Any closed unitary cyclic query reduces to the original legal local words. -/
def ResiduePalette.unitaryCyclicToLocalFiniteQuery (R : ResiduePalette P)
    (embed : P.field.K →ₐ[ℚ] E.K) (root : E.K) (tagPeriod : ℕ)
    (leftDivides : R.leftOrder ∣ tagPeriod) (rightDivides : R.rightOrder ∣ tagPeriod) :
    let normalized := R.unitaryNormalized embed root
    StructuredFiniteQuery (CyclicTaggedInput.bits normalized tagPeriod) (residueInputBits R)
      (ValueBits E) (ValueBits P.field) CyclicTaggedInput.value (residueValue R) :=
  (R.unitaryNormalizedToOriginalFiniteQuery embed root).comp
    (CyclicTaggedInput.toLocalFiniteQuery (R.unitaryNormalized embed root) tagPeriod leftDivides rightDivides)

set_option backward.isDefEq.respectTransparency false in
/-- Retag any local query by using the actual framed units in the fixed overfield. -/
theorem FramedProductData.exists_localToUnitaryCyclicFiniteQuery
    (D : FramedProductData P R) (entryPeriod : ℕ) {tagPeriod : ℕ}
    (positive : 0 < tagPeriod)
    (leftDivides : D.leftFramedOrder ∣ tagPeriod) (rightDivides : D.rightFramedOrder ∣ tagPeriod)
    (embed : D.presentation.field.K →ₐ[ℚ] E.K) (root : E.K) (live : root ≠ 0) :
    let localPalette := D.residuePalette.phaseLoosened entryPeriod
    let normalized := localPalette.unitaryNormalized embed root
    Nonempty (StructuredFiniteQuery (residueInputBits localPalette) (CyclicTaggedInput.bits normalized tagPeriod)
      (ValueBits P.field) (ValueBits E) (residueValue localPalette) CyclicTaggedInput.value) := by
  let localPalette := D.residuePalette.phaseLoosened entryPeriod
  let normalized := localPalette.unitaryNormalized embed root
  obtain ⟨a,b,aGrade,bGrade,aValue,bValue⟩ :=
    D.exists_unitaryNormalized_units entryPeriod embed root
  obtain ⟨scale⟩ := localPalette.exists_originalToUnitaryNormalizedFiniteQuery embed root live
  let left := (Nat.gcd_dvd_left D.leftFramedOrder entryPeriod).trans leftDivides
  let right := (Nat.gcd_dvd_left D.rightFramedOrder entryPeriod).trans rightDivides
  exact ⟨(CyclicTaggedInput.ofLocalFiniteQuery (R := normalized) positive left right
    a b aGrade bGrade aValue bValue).comp scale⟩

end SymPlGH.TwoSorted
