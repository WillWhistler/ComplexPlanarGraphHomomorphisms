module

public import SymPlGH.Problem.Nonplanar.NonplanarOpenCSPProgram
public import SymPlGH.Problem.Nonplanar.NonplanarCSPCoordinateOutputSize
public import SymPlGH.Problem.CaiChen.CaiChenPoweredPairQueryProgram
public import Mathlib.Algebra.BigOperators.Fin
public import SymPlGH.Bridge.Group.GroupCopyDerivativeGramTuringHardness
public import SymPlGH.Problem.GraphMatrix.GraphMatrixPresentationDomain
public import SymPlGH.Problem.CaiChen.CaiChenBlockRankOneSupport
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import SymPlGH.Problem.GraphMatrix.GraphMatrixSymmetricSupportBGWitness
public import SymPlGH.Statement.FiniteRealPresentationExtension
public import SymPlGH.Problem.GraphMatrix.GraphMatrixVariableRationalVandermonde
public import SymPlGH.Problem.GraphMatrix.GraphMatrixInjectiveFieldRealizationBGWitness
public import SymPlGH.Problem.GraphMatrixBG.GraphMatrixBGAdaptiveHardSource
public import SymPlGH.Problem.Nonplanar.NonplanarCSPOnlyLabelStructured
public import SymPlGH.Problem.Nonplanar.NonplanarCSPFieldPurification
public import SymPlGH.Statement.CoefficientFieldEmbedding
public import SymPlGH.Reduction.StructuredFiniteQueryValueEncoding
public import SymPlGH.Bridge.Challenge.ChallengeValueMachine
public import SymPlGH.Problem.GraphMatrix.GraphMatrixRealQbarSubfield
public import SymPlGH.Statement.FiniteQbarPresentationExtension
public import SymPlGH.Problem.CaiChen.CaiChenPoweredPairStrictMoment
public import SymPlGH.Problem.CaiChen.CaiChenPowerSumNonvanishing
public import SymPlGH.Core.Finite.FiniteRowMinors
public import SymPlGH.Core.ComplexBlockOrthogonality
public import SymPlGH.Problem.CaiChen.CaiChenBlockOrthogonalityScale
public import SymPlGH.Problem.GraphMatrix.GraphMatrixGramSubdivisionExactReduction
public import SymPlGH.Problem.GraphMatrix.GraphMatrixZeroAwareCompanionValue
public import SymPlGH.Problem.GraphMatrix.GraphMatrixPresentedFieldEmbeddingHardness
public import SymPlGH.Reduction.ProgramRecoveryFiniteQuery
public import SymPlGH.Reduction.StructuredAdaptiveGuardedBoundsDerived
public import Mathlib.Algebra.Algebra.Spectrum.Pi
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Order.Module.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Pi
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Topology.Semicontinuity.Hemicontinuity

/-!
# Costed hardness transport through a generated CSP table

A fixed open witness supplies one standard-TM2 query to the original
language. The source and target use checked dimension-witnessed CSP
encodings and the same fixed exact number-field presentation.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

/-- Exact value of a checked one-table CSP source. -/
noncomputable def fixedTableCheckedPartition
    {F : Type*} [Field F] {d arity : ℕ}
    (f : (Fin arity → Fin d) → F)
    (source : CSP.RawInstance.CheckedInstance
      (fixedTableFamily arity)) : F :=
  (source.val.denoteWeighted (fixedTableLanguage f)
    source.property).partitionFunction

/-- One generated table reduces parsimoniously to its original fixed
language through the physical checked-code writer. -/
noncomputable def openCSPSubstitutionParsimonious
    {d arity : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (W : OpenCSPWitness L arity) :
    ProgramParsimonious
      (CSP.RawInstance.checkedComplexityBitEncoding
        (fixedTableFamily arity))
      (CSP.RawInstance.checkedComplexityBitEncoding
        L.toIndexedArityFamily)
      (fixedTableCheckedPartition W.value)
      (checkedRawCSPPartition L) where
  transformProgram := openCSPSubstitutionQueryProgram W
  correct source := by
    exact openCSPSubstitutionCheckedCode_value source W

/-- The same substitution as a costed one-query reduction on exact
number-field answer words. -/
noncomputable def openCSPSubstitutionStructuredFiniteQuery
    {d arity : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (W : OpenCSPWitness L arity) :
    StructuredFiniteQuery
      (CSP.RawInstance.checkedComplexityBitEncoding
        (fixedTableFamily arity))
      (CSP.RawInstance.checkedComplexityBitEncoding
        L.toIndexedArityFamily)
      P.bitEncoding P.bitEncoding
      (fixedTableCheckedPartition W.value)
      (checkedRawCSPPartition L) :=
  ({ transformProgram := openCSPSubstitutionQueryProgram W
     recoverProgram := projectSecond
       (CSP.RawInstance.checkedComplexityBitEncoding
         (fixedTableFamily arity)) P.bitEncoding
     correct := fun source =>
       openCSPSubstitutionCheckedCode_value source W } :
    ProgramRecovery
      (CSP.RawInstance.checkedComplexityBitEncoding
        (fixedTableFamily arity))
      (CSP.RawInstance.checkedComplexityBitEncoding
        L.toIndexedArityFamily)
      P.bitEncoding P.bitEncoding
      (fixedTableCheckedPartition W.value)
      (checkedRawCSPPartition L)).toStructuredFiniteQuery 0

/-- The fixed table family at `n + 1` is the Cai-Chen powered pair table family at `n`. -/
@[simp] theorem fixedTableFamily_eq_poweredPairTableFamily
    (n : ℕ) :
    fixedTableFamily (n + 1) =
      CaiChen.poweredPairTableFamily n := rfl

/-- Adaptive counting hardness of the complete checked original
language under its fixed exact presentation. -/
def CheckedRawCSPStructuredTuringHard
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d) : Prop :=
  ∀ problem : CountingProblem,
    Nonempty (StructuredAdaptiveFiniteQuery
      bitstringEncoding
      (CSP.RawInstance.checkedComplexityBitEncoding
        L.toIndexedArityFamily)
      natBitEncoding P.bitEncoding
      problem.count (checkedRawCSPPartition L))

/-- Any hard fixed one-table CSP reduces to the original finite
language when its table has an actual open witness in that language. -/
theorem checkedRawCSPStructuredTuringHard_of_realizableFixedTable
    {d arity : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (f : (Fin arity → Fin d) → P.K)
    (hf : NonplanarRealizable L arity f)
    (hsource : CheckedRawCSPStructuredTuringHard
      P (fixedTableLanguage f)) :
    CheckedRawCSPStructuredTuringHard P L := by
  obtain ⟨W, hW⟩ := hf.exists_openCSPWitness
  intro problem
  obtain ⟨outer⟩ := hsource problem
  have hvalue : checkedRawCSPPartition (fixedTableLanguage f) =
      fixedTableCheckedPartition f := rfl
  have hquery : StructuredFiniteQuery
      (CSP.RawInstance.checkedComplexityBitEncoding
        (fixedTableFamily arity))
      (CSP.RawInstance.checkedComplexityBitEncoding
        L.toIndexedArityFamily)
      P.bitEncoding P.bitEncoding
      (checkedRawCSPPartition (fixedTableLanguage f))
      (checkedRawCSPPartition L) := by
    simpa only [hW, ← hvalue] using
      openCSPSubstitutionStructuredFiniteQuery P L W
  exact ⟨outer.compOfOracleOutputSize hquery []
    (checkedRawCSP_coordinatePolynomialOutputSize P L)⟩

end SymPlGH.Problem
