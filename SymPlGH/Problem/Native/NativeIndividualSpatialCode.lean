module

public import SymPlGH.Problem.Native.NativeIndividualCodeInclusion
public import SymPlGH.Problem.NativeField.NativeFieldExpectation
public import SymPlGH.Core.KrausChannelSpatial
public import SymPlGH.Core.LeftKrausHostTransport

/-!
# Spatial code of the individual return

The relative action is derived before composing with the common
expectation, so each original Kraus line stays in its individual
occupied space.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeAnchoredChannel

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.ChannelProjection (entries)
open scoped Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I] {side : Bool}
  (colour : I ↪ (Fin l ⊕ Fin r)) (embed : P.field.K →+* ℂ)

local notation "host" => neutralChannelWord side
local notation "pins" => physicalChannelNumbering colour

/-- Any original channel with a native mate factors through the
uniform split of its individual initial expectation. -/
theorem exists_individualSpatialCode
    (complete : ∀ x, shoreSide x = side → x ∈ Set.range colour)
    (inhabited : Nonempty I)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour host host)).Finite)
    {T : Matrix (I × I) (I × I) ℂ}
    (native : NativeAnchoredChannel R host pins embed T)
    (mate : NativeAnchoredChannel R host pins embed Tᴴ) :
    ∃ D : SplitExpectationModel I (Tᴴ * T),
      (∀ a, D.multiplicity a = 1) ∧ (∀ a b, D.size a = D.size b) ∧
      ∃ W : Matrix I I ℂ, Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧
        T = normalizedGramChannel (leftKrausFactor W (checkerboardCodeAtomFactor D.codeAtom)) 1 := by
  have initial := initial_expectation (physicalChannelNumbering_complete colour complete) inhabited finite native mate
  obtain ⟨D,one,uniform,_⟩ := NativeAnchoredChannel.exists_uniformSplit colour embed complete inhabited finite initial
  obtain ⟨X,_,U,m,positive,channel⟩ := native.kraus
  have identity := native.identity
  have traceIdentity := native.traceIdentity
  have projection := initial.2.2
  rw [channel] at identity traceIdentity projection
  obtain ⟨W,iso,coiso,read⟩ :=
    normalizedGramChannel_exists_spatialFactorization U positive identity traceIdentity projection
  refine ⟨D,one,uniform,W,iso,coiso,?_⟩
  apply Matrix.mulVec_injective
  funext v
  let Y : Matrix I I ℂ := Matrix.of fun i j => v (i,j)
  have action : T *ᵥ v = entries (applyNormalizedGramChannel U m Y) :=
    congrArg (· *ᵥ v) channel
  rw [action]
  change entries (applyNormalizedGramChannel U m Y) =
    entries (applyNormalizedGramChannel (leftKrausFactor W (checkerboardCodeAtomFactor D.codeAtom)) 1 Y)
  rw [read,apply_leftKrausFactor]
  have initialRead := congrArg (fun M => Matrix.of fun i j => (M *ᵥ entries Y) (i,j))
    (D.normalizedGramChannel_codeAtoms one)
  change (Matrix.of fun i j => ((Tᴴ * T) *ᵥ entries Y) (i,j)) =
    applyNormalizedGramChannel (checkerboardCodeAtomFactor D.codeAtom) 1 Y at initialRead
  rw [← channel,initialRead]

end SymPlGH.TwoSorted.NativeAnchoredChannel
