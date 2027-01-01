module

public import SymPlGH.Problem.TwoSorted.TwoSortedCompletedCenterPadding
public import SymPlGH.Problem.TwoSorted.TwoSortedCompletionAnchors
public import SymPlGH.Problem.TwoSorted.TwoSortedNumberedCouponSupport
public import SymPlGH.Problem.TwoSorted.TwoSortedCouponSupportWriter
public import SymPlGH.Problem.TwoSorted.TwoSortedTwinCouponFiniteQuery
public import SymPlGH.Problem.TwoSorted.TwoSortedCouponAmplitudeFiniteQuery
public import SymPlGH.Problem.TwoSorted.TwoSortedCouponMultibaseFiniteQuery
public import SymPlGH.Problem.TwoSorted.TwoSortedCompletedNormalization

/-!
# Exact completion of twin phase residues

For a charge-zero input the component machine chooses one original
anchor per component. The compiler pads the marks with two residue-zero
centers and prints their flagged coupon support. Charge balancing
reduces the general completed problem to this construction.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open SymPlGH SymPlGH.Bridge SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact

/-- The literal component roots certify the numbered two-center support. -/
def PlaneInput.completionCouponAnchors (input : PlaneInput) :
    NumberedCouponAnchors input.val (Classical.choose input.property) where
  rows := input.completionAnchorNumbers
  bounds := by
    intro a ha
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ha
    exact input.completionAnchorNumbers_get_lt i
  covers v := by
    simpa only [GraphCode.numberedAnchorVertex_eq] using
      input.existsUnique_completionAnchorNumbers v

/-- The flagged support of the completion coupon anchors of a plane input. -/
def PlaneInput.completionCouponSupport (input : PlaneInput) : FlaggedPlaneInput :=
  input.completionCouponAnchors.flaggedSupport (Classical.choose_spec input.property)

/-- Print the plane support in original shore numbering together with
the flags needed by the physical coupon compiler. -/
def PlaneInput.completionCouponSupportProgram :
    Program PlaneInput FlaggedPlaneInput publicInputBits flaggedPlaneInputBits := by
  let payload := PlaneInput.publicToNumericProgram.fanout PlaneInput.completionAnchorNumbersProgram
  let numeric := numericCouponSupportProgram.comp payload
  let raw := (GraphCode.numericToPublicProgram.parallel
    (Program.identity (listBitEncoding boolBitEncoding))).comp numeric
  exact Program.ofPolytime _ _ PlaneInput.completionCouponSupport (by
    apply PolytimeComputable.transport_encoding (inputMap := id) (raw := raw.polytime)
    · intro input
      rfl
    · intro input
      have hraw : raw.run input =
          (input.val.numberedCouponSupport input.completionAnchorNumbers,
            input.val.numberedCouponFlags input.completionAnchorNumbers) := by
        change numericCouponSupportProgram.run (input.val, input.completionAnchorNumbers) = _
        exact numericCouponSupportProgram_run _ _
      rw [id_eq, hraw]
      rfl)

/-- Running `PlaneInput.completionCouponSupportProgram` on `input` returns
    `input.completionCouponSupport`. -/
@[simp] theorem PlaneInput.completionCouponSupportProgram_run (input : PlaneInput) :
    PlaneInput.completionCouponSupportProgram.run input = input.completionCouponSupport := rfl

namespace TwinPhaseCompletionData

variable {field : ExactFieldPresentation} {l r c d : ℕ}
    (D : TwinPhaseCompletionData field l r c d)

abbrev CouponValueBits (field : ExactFieldPresentation) :=
  valueBitEncoding field.toValueCodecPresentation

/-- The added centers carry residue zero and only the coupon edges
connect them to the original graph. -/
def prepareCouponSupport (input : D.ChargeZeroInput) : D.CouponSupportInput := by
  let graph := input.val.val.graph
  let A := graph.completionCouponAnchors
  let hplane := Classical.choose_spec graph.property
  refine ⟨((D.padIsolatedCenters input).val, graph.completionCouponSupport),
    (D.padIsolatedCenters input).property, ?_, ?_⟩
  · exact (A.flaggedSupport_projection hplane).trans (D.padIsolatedCenters_graph input).symm
  · exact A.flaggedSupport_connected hplane

/-- The polynomial-time program sending `input` to `D.prepareCouponSupport input`. -/
def prepareCouponSupportProgram :
    Program D.ChargeZeroInput D.CouponSupportInput D.chargeZeroBits D.couponSupportInputBits := by
  let completion := singleResidueBits D.completedPalette
  let erase := Program.eraseSubtype completion (fun input => D.charge input = 0)
  let graph := (fieldedGraphProgram D.completedPresentation).restrictInput
    (predicate := D.completedPalette.SingleLaw)
  let padded := erase.comp D.padIsolatedCentersProgram
  let support := PlaneInput.completionCouponSupportProgram.comp (graph.comp erase)
  exact (padded.fanout support).certifyOutput (fun input => (D.prepareCouponSupport input).property)

/-- Running `D.prepareCouponSupportProgram` on `input` returns `D.prepareCouponSupport input`. -/
@[simp] theorem prepareCouponSupportProgram_run (input : D.ChargeZeroInput) :
    D.prepareCouponSupportProgram.run input = D.prepareCouponSupport input := rfl

/-- The ordinary source queries the normalized degree-residue palette. -/
def degreeNormalizedCompletionFiniteQuery :
    StructuredFiniteQuery publicInputBits (singleResidueBits D.normalizedCompletedPalette)
      (CouponValueBits field) (CouponValueBits field)
      (bareValue D.originalPresentation) (singleResidueValue D.normalizedCompletedPalette) :=
  D.completedToNormalizedFiniteQuery.comp D.degreeCompletionFiniteQuery

end TwinPhaseCompletionData
end SymPlGH.TwoSorted
