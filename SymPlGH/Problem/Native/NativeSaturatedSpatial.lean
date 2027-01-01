module

public import SymPlGH.Problem.Native.NativeCommonCodeSaturation
public import SymPlGH.Core.KrausChannelSpatial
public import SymPlGH.Core.LeftKrausHostTransport

/-!
# The spatial model of the native saturated channel

The saturated channel has the common expectation as its
initial return. Its exact verification Kraus matrices are
therefore the common Kraus matrices left-multiplied by one
unitary.
-/

@[expose] public section

namespace SymPlGH.TwoSorted.NativeUniformCodeModel

open SymPlGH
open SymPlGH.ChannelProjection (entries)
open scoped Matrix Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I] {side : Bool}
  {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  (C : NativeUniformCodeModel R side colour embed)

local notation "hostWord[" s "]" => MarkedRectangularOperator.neutralChannelWord s
local notation "codeFactor" => transportedKrausFactor C.split.unitary
  (splitBlockKrausFactor C.split.size C.split.multiplicity)

/-- The saturated coefficient matrix on the original placement
is unitary postcomposition of the common expectation. -/
theorem exists_commonCodeSaturation_spatial
    (complete : ∀ x, shoreSide x = side → x ∈ Set.range colour)
    (inhabited : Nonempty I)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour hostWord[side] hostWord[side])).Finite)
    {T : Matrix (I×I) (I×I) ℂ}
    (native : NativeAnchoredChannel R hostWord[side] (physicalChannelNumbering colour) embed T)
    (mate : NativeAnchoredChannel R hostWord[side] (physicalChannelNumbering colour) embed Tᴴ) :
    ∃ W : Matrix I I ℂ, Wᴴ*W = 1 ∧ W*Wᴴ = 1 ∧
      T*C.expectation = normalizedGramChannel (leftKrausFactor W codeFactor) 1 := by
  let S := T*C.expectation
  obtain ⟨sat,_,initial,_⟩ := C.common_code_saturation complete inhabited finite native mate
  change Sᴴ*S = C.expectation at initial
  obtain ⟨J,_,U,m,positive,read⟩ := sat.kraus
  change S = normalizedGramChannel U m at read
  have h1 := sat.identity
  have h2 := sat.traceIdentity
  change S *ᵥ entries (1 : Matrix I I ℂ) = entries 1 at h1
  change Sᴴ *ᵥ entries (1 : Matrix I I ℂ) = entries 1 at h2
  have h := initial
  rw [read] at h h1 h2
  have projection : IsIdempotentElem ((normalizedGramChannel U m)ᴴ * normalizedGramChannel U m) :=
    h.symm ▸ C.member.2.2
  obtain ⟨W,iso,coiso,onMatrices⟩ :=
    normalizedGramChannel_exists_spatialFactorization U positive h1 h2 projection
  refine ⟨W,iso,coiso,?_⟩
  change S = _
  rw [read]
  apply Matrix.mulVec_injective
  funext v
  let X : Matrix I I ℂ := Matrix.of fun i j => v (i,j)
  change entries (applyNormalizedGramChannel U m X) =
    entries (applyNormalizedGramChannel (leftKrausFactor W codeFactor) 1 X)
  rw [apply_leftKrausFactor,onMatrices]
  suffices returnAction : (Matrix.of fun i j =>
      (((normalizedGramChannel U m)ᴴ * normalizedGramChannel U m) *ᵥ entries X) (i,j)) =
        applyNormalizedGramChannel codeFactor 1 X by rw [returnAction]
  unfold applyNormalizedGramChannel
  rw [h]
  exact congrArg (fun A => Matrix.of fun i j => (A *ᵥ entries X) (i,j)) C.split.read

end SymPlGH.TwoSorted.NativeUniformCodeModel
