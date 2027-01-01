module

public import SymPlGH.Problem.Ordered.OrderedMomentSplitWeights
public import SymPlGH.Problem.CycleKernelAlgebra
public import SymPlGH.Problem.ProductBoundaryFrame
public import SymPlGH.Problem.Native.NativeMomentTorsion
public import SymPlGH.Problem.Native.NativeOrientedUnaryTorsion
public import SymPlGH.Problem.NormalizedMomentRootResources
public import SymPlGH.Problem.NormalizedMomentBoundary
public import SymPlGH.Problem.TwoSorted.TwoSortedFramingExtension
public import SymPlGH.Problem.Flat.FlatCoreLocalForward
public import SymPlGH.Problem.Flat.FlatCoreProductFiniteQuery
public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedLocalFiniteQuery
public import SymPlGH.Problem.TwoSorted.TwoSortedCoefficientQueries
public import SymPlGH.Problem.FramedCoreHadamard

/-!
# The local problem of a flat core

Construct a single framed Hadamard palette in a fixed exact coefficient
extension. Its local grades use one positive entry period. The public
block and this local problem have exact costed reductions in both
directions, and the local ordered rays are finite at each charge.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.GHStatement SymPlGH.TwoSorted.ResidueBoundaryGadget SymPlGH.Bridge SymPlGH.Reduction.Exact
open scoped Classical BigOperators

variable {F : ExactFieldPresentation} {l r q : ℕ} (D : TwinPhaseCompletionData F l r q q)
  [Nonempty (crossDomains l r 0)] [Nonempty (crossDomains l r 1)]

local notation "PublicBits" => SymPlGH.GHStatement.publicInputBits.toFinEncoding
local notation "PublicValue" => value D.originalPresentation.symmetricBlockPresentation
private abbrev ValueBits (E : ExactFieldPresentation) := valueBitEncoding E.toValueCodecPresentation

end SymPlGH.TwoSorted.TwinPhaseCompletionData
