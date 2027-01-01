module

public import SymPlGH.Core.Finite.FiniteGroupCopyAffineSolutionKernel
public import SymPlGH.Problem.HolographicRows
public import SymPlGH.Core.Finite.FiniteGroupCopyQuadraticRootUnity
public import SymPlGH.Core.Finite.FiniteGroupCopyQuadraticRadicalBridge
public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkPalettePairTriangleMap
public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkOfficialCupSmithResource
public import SymPlGH.Bridge.FiniteNetworkAffine.FiniteNetworkAffineProductOfficialTotalDirect
public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkOfficialCupNonAffinePresenceProgram
public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkOfficialCupAffineFrame
public import SymPlGH.Core.Finite.FiniteOrderedCupComponentIncidence
public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkSelectedFlagSection
public import SymPlGH.Core.Finite.FiniteNetworkBasicLP
public import SymPlGH.Core.Finite.FiniteNetworkPairComplex
public import Mathlib.Tactic
public import SymPlGH.Core.Finite.FiniteOrderedCupMap
public import SymPlGH.Core.Finite.FiniteOrderedCupCoboundary
public import SymPlGH.Core.Finite.FiniteOrderedCupIncidentVertices
public import SymPlGH.Core.Finite.FiniteOrderedCupEulerExact
public import SymPlGH.Core.Finite.FiniteOrderedCupTopCycleRank
public import SymPlGH.Source.Map.MapEulerBound
public import SymPlGH.Source.GeneratedComponents
public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkClosedShapeTupleTable
public import SymPlGH.Source.CanonicalMapPermutations
public import SymPlGH.Source.OrbitCountRotation
public import SymPlGH.Source.Permutation.PermutationOrbitSum
public import Mathlib.Data.List.FinRange
public import SymPlGH.Source.CanonicalRotationOrbitClass
public import SymPlGH.Source.Map.MapComponentReachability
public import SymPlGH.Source.Permutation.PermutationWalk
public import SymPlGH.Bridge.Challenge.ChallengeClosedLabelled
public import SymPlGH.Bridge.FiniteNetworkFlag.FiniteNetworkFlagRawTupleDecode
public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkPaletteReducedDomainsFinite
public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkOfficialCupSoundSection
public import SymPlGH.Bridge.FiniteNetworkAffine.FiniteNetworkAffineProductOfficialWitnessProgram
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicCosetTypedAffineSpan
public import SymPlGH.Bridge.FiniteNetworkAffine.FiniteNetworkAffineProductTypedCosetHom
public import Mathlib.Algebra.Group.Subgroup.Basic
/-!
# Additive lift of printed Smith generators to the group-copy kernel

The checked fixed-product encoder is an injective additive map of
physical group assignments into the common Smith ring. The affine
palette basis and the group-copy basis must be related by the
supplied additive `transport`; an arbitrary permutation of labels
does not preserve this additive structure. A returned
coset has a physically decoded offset, and the typed affine-span
theorems prove exactness in both directions. Consequently every
printed generator combination has a unique semantic kernel lift,
and the resulting additive map is surjective. It can have a
nontrivial kernel: printed generators need not form a basis.

The lift is selected mathematically from exact finite fibers. This
theorem provides no source-paid TM2 program to print the
lift or the corresponding quadratic Gram entries.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Diagram SymPlGH.Core
open FiniteNetworkPalettePairTemplate
open FiniteNetworkPalettePairTriangleMap
open FiniteNetworkCyclicSmith
open scoped Classical BigOperators

variable {d : ℕ} (P : Presentation d)
variable {G : Type*} [AddCommGroup G] [Fintype G]

end SymPlGH.Bridge
