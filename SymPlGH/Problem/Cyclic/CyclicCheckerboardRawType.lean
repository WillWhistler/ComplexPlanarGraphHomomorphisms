module

public import SymPlGH.Problem.FramedAllEvenCheckerboard
public import SymPlGH.Problem.Cyclic.CyclicFieldConditions
public import SymPlGH.Problem.TwoSorted.TwoSortedTerminalRootProducts

/-!
# Square charts from cyclic finite raw type

The cyclic presentation supplies the unit entry phases and
a common period for the marks. Its unmarked finite raw type
therefore gives the marked square returns in the original field.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FramedCyclicPresentation

open SymPlGH.Record SymPlGH.Envelope SymPlGH.TwoSorted.FieldReaderCycle
open SymPlGH.GHStatement (finiteOrderPhase_conjugate_eq_power)
open scoped Classical

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
    {D : FramedProductData P R} {entry : ℕ} (C : FramedCyclicPresentation D entry)

local notation "Local" => localPalette D entry

/-- At any fixed contour the common period admits only finitely
many terminal multipliers. Cyclic finite raw type therefore gives the
marked boundary rays used by record readers in the local palette. -/
theorem finite_markedRays_of_rawType (finite : C.HasFiniteRawType) {n : ℕ}
    (word : Fin n → Bool) : (ResidueBoundaryGadget.rays Local word).Finite :=
  ResidueBoundaryGadget.finite_rays_of_unmarked_of_rootOrder C.tagPeriod C.tag_period_positive
    C.leftRoots C.rightRoots ((ResidueBoundaryGadget.unmarkedRays_finite_iff_all_charges Local word).mpr
      ((C.finiteRawType_iff_local.mp finite) n word))

end SymPlGH.TwoSorted.FramedCyclicPresentation

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.GHStatement
open SymPlGH.Bridge SymPlGH.Reduction.Exact
open scoped Classical

variable {F L : ExactFieldPresentation} {l r q : ℕ} (D : TwinPhaseCompletionData F l r q q)
    (embed : F.K →ₐ[ℚ] L.K)
    (frame : FramedProductData (D.normalizedCompletedPresentation.coefficientExtend embed.toRingHom)
      (D.normalizedCompletedPalette.coefficientExtend embed.toRingHom))
    {entry : ℕ} (C : FramedCyclicPresentation frame entry)

local notation "Local" => FramedCyclicPresentation.localPalette frame entry
local notation "Public" => D.originalPresentation.symmetricBlockPresentation
private abbrev V (E : ExactFieldPresentation) := valueBitEncoding E.toValueCodecPresentation

end SymPlGH.TwoSorted.TwinPhaseCompletionData
