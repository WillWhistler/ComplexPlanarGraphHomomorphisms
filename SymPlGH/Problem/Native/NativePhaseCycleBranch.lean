module

public import SymPlGH.Problem.PhasedCoreNativeData
public import SymPlGH.Problem.AlternatingCycleSignature
public import SymPlGH.Core.ComplexGramEquality
public import Mathlib
public import SymPlGH.Core.ProjectiveFrame
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
public import SymPlGH.Problem.Planar.PlanarCountingExactFieldRoots
public import SymPlGH.Problem.Twin.TwinSplitGramCertificate
public import Mathlib.Data.Matrix.Block
public import SymPlGH.Problem.TwoSorted.TwoSortedBlock
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import SymPlGH.Problem.AlternatingCycleDomainRead
public import SymPlGH.Problem.Source.SourceTypedGadgetAppendBatch
public import SymPlGH.Problem.CycleKernelAlgebra
public import SymPlGH.Problem.NeutralSchurUnary
public import SymPlGH.Problem.NeutralUnaryObstruction
public import SymPlGH.Problem.Source.SourceTypedCapGramBatch
public import SymPlGH.Problem.FreshPrimeIndependence
public import SymPlGH.Problem.Native.NativeQuotientClasses

/-!
# The zero-dimensional phase alternative on a reduced twin block

A full-rank phase quotient is Hadamard or yields a zero-free
native cycle with a non-torsion entry ratio. If the cycle is
aligned on the empty grid, a nonconstant positive cap proves
hardness for the original presentation.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement SymPlGH.GHStatement
open PlanarHom.Complexity.MixedCode PlanarHom.FiniteLanguageAliases
open PlanarHom.HomogeneousSourceOrientation
open scoped Classical Matrix BigOperators

variable {F : ExactFieldPresentation} {l r q period : ℕ}
    (D : TwinPhaseCompletionData F l r q q)

local notation "Dom" => crossDomains l r

end SymPlGH.TwoSorted.TwinPhaseCompletionData
