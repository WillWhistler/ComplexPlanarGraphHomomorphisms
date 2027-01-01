module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import SymPlGH.Complexity.Structured.RationalEllipsoidCentralStepProgram
public import SymPlGH.Bridge.Rational.RationalMatrixVectorFinite
public import SymPlGH.Complexity.Structured.RationalMatrixRankOneProgram
public import SymPlGH.Complexity.Structured.RationalDyadicFloorProgram
public import Mathlib.Data.Rat.Floor
public import SymPlGH.Complexity.Structured.RationalDyadicMatrixFloorProgram
public import SymPlGH.Complexity.Structured.RationalDyadicSqrtArgumentProgram
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Analysis.Real.Sqrt
public import SymPlGH.Complexity.Structured.RationalDyadicSqrtProgram
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import SymPlGH.Complexity.Structured.RationalEllipsoidGuardedStepProgram
public import SymPlGH.Complexity.Structured.RationalEllipsoidOuterPrecisionProgram
public import SymPlGH.Complexity.Structured.RationalEllipsoidScheduledStepProgram
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import SymPlGH.Core.Rational.RationalNormalizedPhaseI
public import SymPlGH.Core.Rational.RationalNormalizedSupportReduction
public import SymPlGH.Core.IntegerMatrixDeterminantBitBound
public import SymPlGH.Core.Rational.RationalAugmentedGlobalDenominator
public import SymPlGH.Complexity.Structured.RationalDivisionSize
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import SymPlGH.Core.Rational.RationalAugmentedMinorBitBound
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Algebra.Order.Ring.Rat
public import SymPlGH.Core.Rational.RationalNormalizedUnitRow
public import SymPlGH.Complexity.Structured.RationalListSum
public import Mathlib.Topology.Order.Real

public import SymPlGH.Bridge.Rational.RationalEllipsoidAdaptiveOracleSourceCapFinite
public import Mathlib.Tactic
public import Mathlib.Algebra.Algebra.Subalgebra.IsSimpleOrder
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.FieldTheory.Minpoly.Finite
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.RingTheory.Adjoin.Dimension
public import Mathlib.RingTheory.Adjoin.Singleton
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.MvPolynomial.Tower
public import Mathlib.Topology.MetricSpace.CauSeqFilter
public import Mathlib.Topology.Order.ExtendFrom
public import Mathlib.Topology.Order.Rolle
public import Mathlib.Topology.Semicontinuity.Hemicontinuity
public import SymPlGH.Bridge.Rational.RationalEllipsoidFourBallDetStopping

/-!
# Source-paid state cap from the shape-four initial ball

One initial completion marker pays for the larger diagonal entries
under the guarded-step margin, entry, and precision
invariants.
-/

@[expose] public section

namespace SymPlGH.Bridge

set_option maxRecDepth 8192

open SymPlGH
open SymPlGH.Core
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold
open Matrix
open scoped Classical BigOperators

abbrev RationalEllipsoidFourBallSourceCapFinite.QL := listBitEncoding ratBitEncoding
open RationalEllipsoidFourBallSourceCapFinite
abbrev RationalEllipsoidFourBallSourceCapFinite.QLL := listBitEncoding QL
abbrev RationalEllipsoidFourBallSourceCapFinite.UL := listBitEncoding unitBitEncoding
abbrev RationalEllipsoidFourBallSourceCapFinite.ShapeEncoding := prodBitEncoding QL QLL
abbrev RationalEllipsoidFourBallSourceCapFinite.StateEncoding := prodBitEncoding ShapeEncoding UL
abbrev RationalEllipsoidFourBallSourceCapFinite.StatusEncoding :=
  optionBitEncoding (optionBitEncoding unitBitEncoding)

abbrev RationalEllipsoidFourBallSourceCapFinite.SourceEncoding :=
  prodBitEncoding
    (prodBitEncoding QLL QL)
    (prodBitEncoding QLL UL)
abbrev RationalEllipsoidFourBallSourceCapFinite.IterationEncoding :=
  rationalEllipsoidAdaptiveOracleIterationStateEncoding
abbrev RationalEllipsoidFourBallSourceCapFinite.InputEncoding :=
  inputEncoding IterationEncoding unitBitEncoding

/-- Zero center, diagonal shape four, and one precision marker. -/
abbrev rationalEllipsoidAdaptiveFourTypedState (n : ℕ) :
    RationalEllipsoidAdaptiveTypedState n :=
  (some (some ()),
    ((fun _ => 0,
      Matrix.diagonal (fun _ : Fin n => (4 : ℚ))), [()]))
/-- The shape-four canonical matrix fits the state budget
at one initial completed marker. -/
theorem rationalEllipsoidFourState_bitSize_le
    (n : ℕ) :
    ShapeEncoding.size
      (List.ofFn (fun _ : Fin n => (0 : ℚ)),
        List.ofFn fun row : Fin n =>
          List.ofFn
            ((Matrix.diagonal
              (fun _ : Fin n => (4 : ℚ))) row)) ≤
      rationalEllipsoidStateBitBudget n 1 := by
  let D := 64 * (n + 1 + 2) ^ 2
  let R := 2 * (n * (D + 1) + 1)
  have hD : 20 ≤ D := by
    have h : 1 ≤ (n + 1 + 2) ^ 2 :=
      one_le_pow₀ (by omega)
    dsimp [D]
    omega
  have hzero :
      ratBitEncoding.size (0 : ℚ) ≤ D :=
    (by decide :
      ratBitEncoding.size (0 : ℚ) ≤ 20).trans hD
  have hfour :
      ratBitEncoding.size (4 : ℚ) ≤ D :=
    (by decide :
      ratBitEncoding.size (4 : ℚ) ≤ 20).trans hD
  have hcenter :
      QL.size (List.ofFn
        (fun _ : Fin n => (0 : ℚ))) ≤ R := by
    have h := listBitEncoding_size_le
      ratBitEncoding
      (List.ofFn (fun _ : Fin n => (0 : ℚ)))
      D (by
        intro value hvalue
        obtain ⟨index, rfl⟩ :=
          List.mem_ofFn.mp hvalue
        exact hzero)
    simpa only [R, List.length_ofFn] using h
  have hrow (row : Fin n) :
      QL.size
          (List.ofFn
            ((Matrix.diagonal
              (fun _ : Fin n => (4 : ℚ))) row)) ≤
        R := by
    have hentries :
        ∀ value ∈
          List.ofFn
            ((Matrix.diagonal
              (fun _ : Fin n => (4 : ℚ))) row),
          ratBitEncoding.size value ≤ D := by
      intro value hvalue
      obtain ⟨column, rfl⟩ :=
        List.mem_ofFn.mp hvalue
      by_cases h : row = column
      · subst column
        simpa using hfour
      · simpa [h] using hzero
    have h := listBitEncoding_size_le
      ratBitEncoding
      (List.ofFn
        ((Matrix.diagonal
          (fun _ : Fin n => (4 : ℚ))) row))
      D hentries
    simpa only [R, List.length_ofFn] using h
  have hshape :
      QLL.size
          (List.ofFn fun row : Fin n =>
            List.ofFn
              ((Matrix.diagonal
                (fun _ : Fin n => (4 : ℚ))) row)) ≤
        2 * (n * (R + 1) + 1) := by
    have h := listBitEncoding_size_le
      QL
      (List.ofFn fun row : Fin n =>
        List.ofFn
          ((Matrix.diagonal
            (fun _ : Fin n => (4 : ℚ))) row))
      R (by
        intro values hvalue
        obtain ⟨row, rfl⟩ :=
          List.mem_ofFn.mp hvalue
        exact hrow row)
    simpa only [List.length_ofFn] using h
  dsimp [rationalEllipsoidStateBitBudget]
  rw [prodBitEncoding_size]
  change 2 * QL.size
      (List.ofFn (fun _ : Fin n => (0 : ℚ))) + 1 +
      QLL.size
        (List.ofFn fun row : Fin n =>
          List.ofFn
            ((Matrix.diagonal
              (fun _ : Fin n => (4 : ℚ))) row)) ≤
        2 * (2 * (n * (64 * (n + 1 + 2) ^ 2 + 1) + 1)) + 1 +
          2 * (n *
            (2 * (n * (64 * (n + 1 + 2) ^ 2 + 1) + 1) + 1) + 1)
  dsimp only [D, R] at hcenter hshape
  omega

/-- The generic guarded-fold state-size theorem applies from the
shape-four initial ball with one precision marker. -/
theorem rationalEllipsoidGuardedTypedFold_four_state_bitSize_le
    (n : ℕ)
    (normals : List (Fin n → ℚ))
    (hn : 2 ≤ n)
    (hnormals : ∀ normal ∈ normals,
      ∃ index : Fin n, normal index ≠ 0) :
    let initial : RationalEllipsoidTypedState n :=
      (fun _ => 0,
        Matrix.diagonal (fun _ : Fin n => (4 : ℚ)))
    let result :=
      rationalEllipsoidGuardedTypedFold
        initial [()] normals
    ShapeEncoding.size
      (List.ofFn result.1,
        List.ofFn fun row : Fin n =>
          List.ofFn (result.2 row)) ≤
      rationalEllipsoidStateBitBudget
        n (1 + normals.length) := by
  let initial : RationalEllipsoidTypedState n :=
    (fun _ => 0,
      Matrix.diagonal (fun _ : Fin n => (4 : ℚ)))
  have hbase :=
    rationalEllipsoidFourBall_initial_invariants n
  have hshape :
      Matrix.PosDef
        (fun row column : Fin n =>
          (initial.2 row column : ℝ)) := by
    simpa only [initial, rationalEllipsoidFourBall_eq_diagonal]
      using hbase.1
  have hmargin :
      ∀ vector : Fin n → ℝ,
        (1 / (6 : ℝ) ^ ([()] : List Unit).length) *
            (∑ index : Fin n, vector index ^ 2) ≤
          star vector ⬝ᵥ
            ((fun row column : Fin n =>
              (initial.2 row column : ℝ)) *ᵥ vector) := by
    simpa only [initial, rationalEllipsoidFourBall_eq_diagonal]
      using hbase.2.1
  have hentry :
      ∀ row column : Fin n,
        |(initial.2 row column : ℝ)| ≤
          (5 : ℝ) ^ ([()] : List Unit).length := by
    simpa only [initial, rationalEllipsoidFourBall_eq_diagonal]
      using hbase.2.2
  have hcenter :
      ∀ index : Fin n,
        |(initial.1 index : ℝ)| ≤
          (5 : ℝ) ^ ([()] : List Unit).length := by
    intro index
    simp [initial]
  have hinput :=
    rationalEllipsoidFourState_bitSize_le n
  have hfold :=
    rationalEllipsoidGuardedTypedFold_state_bitSize_le
      initial [()] normals hn hshape hmargin
      hentry hcenter hinput hnormals
  simpa only [List.length_singleton] using hfold

/-- The four-ball initial packet pays for its dimension, full source,
and physical clock. -/
theorem rationalEllipsoidAdaptiveFourInput_pays
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (clock : List Unit) :
    let source := rationalEllipsoidAdaptiveIdentitySource A b
    let initial :=
      (source,
        rationalEllipsoidAdaptiveTypedState_print
          (rationalEllipsoidAdaptiveFourTypedState n))
    let bits := InputEncoding.size (initial, clock)
    n ≤ bits ∧ clock.length ≤ bits ∧
      SourceEncoding.size source ≤ bits := by
  dsimp only
  let source := rationalEllipsoidAdaptiveIdentitySource A b
  let payload :=
    rationalEllipsoidAdaptiveTypedState_print
      (rationalEllipsoidAdaptiveFourTypedState n)
  let bits := InputEncoding.size ((source, payload), clock)
  have hn := rationalEllipsoidAdaptiveIdentitySource_pays_dimension A b
  have hclock :=
    length_le_listBitEncodingSize unitBitEncoding clock
  have hsource :
      SourceEncoding.size source ≤ bits := by
    change SourceEncoding.size source ≤
      (inputEncoding
        (prodBitEncoding SourceEncoding
          (prodBitEncoding StatusEncoding StateEncoding))
        unitBitEncoding).size
          ((source, payload), clock)
    simp only [inputEncoding, prodBitEncoding_size]
    omega
  have hclockBits :
      clock.length ≤ bits := by
    change clock.length ≤
      (inputEncoding
        (prodBitEncoding SourceEncoding
          (prodBitEncoding StatusEncoding StateEncoding))
        unitBitEncoding).size
          ((source, payload), clock)
    simp only [inputEncoding, prodBitEncoding_size]
    omega
  exact ⟨hn.trans hsource, hclockBits, hsource⟩

/-- Every prefix of the four-ball adaptive run fits the same fixed
source-paid monomial payload cap. -/
theorem rationalEllipsoidAdaptiveFourPrefix_size_le_cap
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (clock consumed : List Unit)
    (hn : 2 ≤ n)
    (hconsumed : consumed.length ≤ clock.length) :
    let source := rationalEllipsoidAdaptiveIdentitySource A b
    let initial :=
      (source,
        rationalEllipsoidAdaptiveTypedState_print
          (rationalEllipsoidAdaptiveFourTypedState n))
    IterationEncoding.size
        (rationalEllipsoidAdaptiveOracleIterate
          consumed initial) ≤
      1048576 *
        (InputEncoding.size (initial, clock) + 1) ^ 4 := by
  dsimp only
  let source := rationalEllipsoidAdaptiveIdentitySource A b
  let typed := rationalEllipsoidAdaptiveFourTypedState n
  let initial :=
    (source, rationalEllipsoidAdaptiveTypedState_print typed)
  let trace :=
    rationalEllipsoidAdaptiveCutTrace A b consumed typed
  let result :=
    rationalEllipsoidAdaptiveTypedIterate A b consumed typed
  let bits := InputEncoding.size (initial, clock)
  let L := bits + 1
  have hpaid := rationalEllipsoidAdaptiveFourInput_pays A b clock
  change n ≤ bits ∧ clock.length ≤ bits ∧
    SourceEncoding.size source ≤ bits at hpaid
  have hnL : n ≤ L := by
    dsimp only [L]
    omega
  have hkL : 1 + trace.length ≤ L := by
    have htrace :=
      rationalEllipsoidAdaptiveCutTrace_length_le
        A b consumed typed
    change trace.length ≤ consumed.length at htrace
    dsimp only [L]
    omega
  have hsourceL : SourceEncoding.size source ≤ L := by
    dsimp only [L]
    omega
  have hL : 1 ≤ L := by
    dsimp [L]
    omega
  have hL4 : 1 ≤ L ^ 4 := one_le_pow₀ hL
  have hLto4 : L ≤ L ^ 4 := by
    calc
      L = L * 1 := by omega
      _ ≤ L * L ^ 3 :=
        Nat.mul_le_mul_left L (one_le_pow₀ hL)
      _ = L ^ 4 := by ring
  have hnonzero :=
    rationalEllipsoidAdaptiveCutTrace_nonzero
      A b consumed typed
  have hshape :=
    rationalEllipsoidGuardedTypedFold_four_state_bitSize_le
      n trace hn hnonzero
  have htrace :=
    rationalEllipsoidAdaptiveTypedIterate_cutTrace
      A b consumed typed
  have hshape' :
      ShapeEncoding.size
          (List.ofFn result.2.1.1,
            List.ofFn fun row : Fin n =>
              List.ofFn (result.2.1.2 row)) ≤
        rationalEllipsoidStateBitBudget
          n (1 + trace.length) := by
    rw [show result.2.1 =
      rationalEllipsoidGuardedTypedFold
        (fun _ : Fin n => (0 : ℚ),
          Matrix.diagonal
            (fun _ : Fin n => (4 : ℚ)))
        [()] trace by
      exact congrArg Prod.fst htrace]
    simpa only [typed, rationalEllipsoidAdaptiveFourTypedState]
      using hshape
  have hcompleted :
      result.2.2 = [()] ++
        List.replicate trace.length () := by
    simpa only [typed, rationalEllipsoidAdaptiveFourTypedState]
      using congrArg Prod.snd htrace
  have hbudget :=
    rationalEllipsoidStateBitBudget_with_markers_le_monomial
      n (1 + trace.length) L hnL hkL hL
  have hmarkers :
      UL.size result.2.2 =
        2 * (1 + trace.length + 1) := by
    rw [ellipsoid_unit_marker_size, hcompleted]
    simp
    omega
  have hstate :
      StateEncoding.size
        ((List.ofFn result.2.1.1,
          List.ofFn fun row : Fin n =>
            List.ofFn (result.2.1.2 row)),
          result.2.2) ≤
        262144 * L ^ 4 := by
    rw [prodBitEncoding_size]
    change 2 * ShapeEncoding.size
        (List.ofFn result.2.1.1,
          List.ofFn fun row : Fin n =>
            List.ofFn (result.2.1.2 row)) + 1 +
        UL.size result.2.2 ≤ 262144 * L ^ 4
    rw [hmarkers]
    omega
  have hstatus :
      StatusEncoding.size result.1 ≤ 2 :=
    rationalEllipsoidAdaptiveStatus_size_le_two result.1
  have hsize :
      IterationEncoding.size
        (source,
          rationalEllipsoidAdaptiveTypedState_print result) ≤
        1048576 * L ^ 4 := by
    have hformula :
        IterationEncoding.size
          (source,
            rationalEllipsoidAdaptiveTypedState_print result) =
          2 * SourceEncoding.size source + 1 +
            (2 * StatusEncoding.size result.1 + 1 +
              StateEncoding.size
                ((List.ofFn result.2.1.1,
                    List.ofFn fun row : Fin n =>
                      List.ofFn (result.2.1.2 row)),
                  result.2.2)) := by
      simp only [IterationEncoding,
        rationalEllipsoidAdaptiveOracleIterationStateEncoding,
        rationalEllipsoidAdaptiveTypedState_print,
        prodBitEncoding_size]
    rw [hformula]
    omega
  rw [rationalEllipsoidAdaptiveOracleIterate_typed]
  exact hsize


/-- The exact source-paid adaptive run starts from the shape-four
ball with one initial precision marker. -/
theorem rationalEllipsoidAdaptiveOracleSourceFold_four_exact
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (clock : List Unit)
    (hn : 2 ≤ n) :
    let source := rationalEllipsoidAdaptiveIdentitySource A b
    let typed := rationalEllipsoidAdaptiveFourTypedState n
    (rationalEllipsoidAdaptiveOracleSourceFold
      1048576 4).run
        ((source,
          rationalEllipsoidAdaptiveTypedState_print typed), clock) =
      (source,
        rationalEllipsoidAdaptiveTypedState_print
          (rationalEllipsoidAdaptiveTypedIterate
            A b clock typed)) := by
  dsimp only
  have hprefix : ∀ consumed remaining,
      clock = consumed ++ remaining →
      IterationEncoding.size
        (rationalEllipsoidAdaptiveOracleIterate consumed
          (rationalEllipsoidAdaptiveIdentitySource A b,
            rationalEllipsoidAdaptiveTypedState_print
              (rationalEllipsoidAdaptiveFourTypedState n))) ≤
        1048576 *
          (InputEncoding.size
            ((rationalEllipsoidAdaptiveIdentitySource A b,
              rationalEllipsoidAdaptiveTypedState_print
                (rationalEllipsoidAdaptiveFourTypedState n)),
              clock) + 1) ^ 4 := by
    intro consumed remaining hsplit
    exact rationalEllipsoidAdaptiveFourPrefix_size_le_cap
      A b clock consumed hn (by rw [hsplit]; simp)
  have hexact :=
    rationalEllipsoidAdaptiveOracleSourceFold_exact_of_prefixBound
      1048576 4
      (rationalEllipsoidAdaptiveIdentitySource A b,
        rationalEllipsoidAdaptiveTypedState_print
          (rationalEllipsoidAdaptiveFourTypedState n))
      clock hprefix
  exact hexact.trans
    (rationalEllipsoidAdaptiveOracleIterate_typed
      A b clock (rationalEllipsoidAdaptiveFourTypedState n))

end SymPlGH.Bridge
