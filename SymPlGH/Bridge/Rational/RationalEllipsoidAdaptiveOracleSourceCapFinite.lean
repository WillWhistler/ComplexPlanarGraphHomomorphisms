module

public import SymPlGH.Complexity.Structured.RationalEllipsoidAdaptiveOracleSourceFoldProgram
public import SymPlGH.Complexity.Structured.RationalEllipsoidAdaptiveOracleCappedFoldProgram
public import SymPlGH.Complexity.Structured.RationalEllipsoidAdaptiveOracleStepProgram
public import SymPlGH.Complexity.Structured.RationalNormalizedFullInequalityInfinityCentralOracleProgram
public import SymPlGH.Complexity.Structured.RationalPrintedInequalityInfinityProgram
public import SymPlGH.Complexity.Structured.RationalNormalizedFullInequalityOracleProgram
public import SymPlGH.Complexity.Structured.RationalPrintedInequalityOracleProgram
public import SymPlGH.Bridge.Rational.RationalNormalizedFullInequalitySourceFinite
public import SymPlGH.Bridge.Rational.RationalMatrixVectorFinite
public import SymPlGH.Complexity.Structured.RationalCenteredCutProgram
public import SymPlGH.Complexity.Structured.RationalEllipsoidCentralStepProgram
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
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Data.Nat.Size
public import SymPlGH.Complexity.Structured.RationalEllipsoidOuterPrecisionProgram
public import SymPlGH.Complexity.Structured.RationalEllipsoidScheduledStepProgram
public import Mathlib.Data.Nat.Factorial.Basic
public import SymPlGH.Complexity.Structured.RationalEllipsoidGuardedStepProgram
public import SymPlGH.Complexity.Structured.RationalListSum
public import SymPlGH.Statement.RationalHeight
public import SymPlGH.Bridge.Rational.RationalEllipsoidGuardedSourceCap
public import Mathlib.Tactic
public import SymPlGH.Bridge.Rational.RationalEllipsoidAdaptiveOracleCutTraceFinite

/-!
# Source-paid cap for identity-start adaptive ellipsoid runs

The physical clock bounds the number of cuts. The canonical source
pays for the dimension, and the guarded-fold state budget controls
the center, shape, and completion markers after every prefix.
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

abbrev RationalEllipsoidAdaptiveOracleSourceCapFinite.QL := listBitEncoding ratBitEncoding
open RationalEllipsoidAdaptiveOracleSourceCapFinite
abbrev RationalEllipsoidAdaptiveOracleSourceCapFinite.QLL := listBitEncoding QL
abbrev RationalEllipsoidAdaptiveOracleSourceCapFinite.UL := listBitEncoding unitBitEncoding
abbrev RationalEllipsoidAdaptiveOracleSourceCapFinite.SourceEncoding :=
  prodBitEncoding
    (prodBitEncoding QLL QL)
    (prodBitEncoding QLL UL)
abbrev RationalEllipsoidAdaptiveOracleSourceCapFinite.ShapeEncoding := prodBitEncoding QL QLL
abbrev RationalEllipsoidAdaptiveOracleSourceCapFinite.StateEncoding := prodBitEncoding ShapeEncoding UL
abbrev RationalEllipsoidAdaptiveOracleSourceCapFinite.StatusEncoding :=
  optionBitEncoding (optionBitEncoding unitBitEncoding)
abbrev RationalEllipsoidAdaptiveOracleSourceCapFinite.IterationEncoding :=
  rationalEllipsoidAdaptiveOracleIterationStateEncoding
abbrev RationalEllipsoidAdaptiveOracleSourceCapFinite.InputEncoding :=
  inputEncoding IterationEncoding unitBitEncoding

/-- Canonical normalized half-gap source for a finite rational system. -/
abbrev rationalEllipsoidAdaptiveIdentitySource
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) :
    (List (List ℚ) × List ℚ) ×
      (List (List ℚ) × List Unit) :=
  ((List.ofFn fun row : Fin m => List.ofFn (A row),
      List.ofFn b),
    ([], List.replicate n ()))

/-- Initial active status, zero center, identity shape, and no cuts. -/
abbrev rationalEllipsoidAdaptiveIdentityTypedState (n : ℕ) :
    RationalEllipsoidAdaptiveTypedState n :=
  (some (some ()), ((fun _ => 0, 1), []))
/-- The physical source prints at least one marker per coordinate. -/
theorem rationalEllipsoidAdaptiveIdentitySource_pays_dimension
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) :
    n ≤ SourceEncoding.size
      (rationalEllipsoidAdaptiveIdentitySource A b) := by
  have hmarkers :=
    length_le_listBitEncodingSize unitBitEncoding
      (List.replicate n ())
  simp only [List.length_replicate] at hmarkers
  change n ≤ UL.size (List.replicate n ()) at hmarkers
  change n ≤
    (prodBitEncoding (prodBitEncoding QLL QL)
      (prodBitEncoding QLL UL)).size
        (rationalEllipsoidAdaptiveIdentitySource A b)
  simp only [prodBitEncoding_size]
  omega

/-- Both dimension and physical clock length are charged to the
complete encoded input. -/
theorem rationalEllipsoidAdaptiveIdentityInput_pays
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (clock : List Unit) :
    let source := rationalEllipsoidAdaptiveIdentitySource A b
    let initial :=
      (source,
        rationalEllipsoidAdaptiveTypedState_print
          (rationalEllipsoidAdaptiveIdentityTypedState n))
    let bits := InputEncoding.size (initial, clock)
    n ≤ bits ∧ clock.length ≤ bits ∧
      SourceEncoding.size source ≤ bits := by
  dsimp only
  let source := rationalEllipsoidAdaptiveIdentitySource A b
  let payload :=
    rationalEllipsoidAdaptiveTypedState_print
      (rationalEllipsoidAdaptiveIdentityTypedState n)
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

/-- All three encoded adaptive statuses use at most two bits. -/
theorem rationalEllipsoidAdaptiveStatus_size_le_two
    (status : Option (Option Unit)) :
    StatusEncoding.size status ≤ 2 := by
  cases status with
  | none => simp [StatusEncoding]
  | some inner =>
      cases inner with
      | none => simp [StatusEncoding]
      | some marker =>
          cases marker
          simp [StatusEncoding]
/-- Every prefix of an identity-start adaptive run fits one fixed
monomial in the complete framed source and clock size. -/
theorem rationalEllipsoidAdaptiveIdentityPrefix_size_le_cap
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (clock consumed : List Unit)
    (hn : 2 ≤ n)
    (hconsumed : consumed.length ≤ clock.length) :
    let source := rationalEllipsoidAdaptiveIdentitySource A b
    let initial :=
      (source,
        rationalEllipsoidAdaptiveTypedState_print
          (rationalEllipsoidAdaptiveIdentityTypedState n))
    IterationEncoding.size
        (rationalEllipsoidAdaptiveOracleIterate
          consumed initial) ≤
      1048576 *
        (InputEncoding.size (initial, clock) + 1) ^ 4 := by
  dsimp only
  let source := rationalEllipsoidAdaptiveIdentitySource A b
  let typed := rationalEllipsoidAdaptiveIdentityTypedState n
  let initial :=
    (source, rationalEllipsoidAdaptiveTypedState_print typed)
  let trace :=
    rationalEllipsoidAdaptiveCutTrace A b consumed typed
  let result :=
    rationalEllipsoidAdaptiveTypedIterate A b consumed typed
  let bits := InputEncoding.size (initial, clock)
  let L := bits + 1
  have hpaid :=
    rationalEllipsoidAdaptiveIdentityInput_pays A b clock
  change n ≤ bits ∧ clock.length ≤ bits ∧
    SourceEncoding.size source ≤ bits at hpaid
  have hnL : n ≤ L := by
    dsimp only [L]
    omega
  have hkL : trace.length ≤ L := by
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
  have hL4 : 1 ≤ L ^ 4 :=
    one_le_pow₀ hL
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
    rationalEllipsoidGuardedTypedFold_identity_state_bitSize_le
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
          n trace.length := by
    rw [show result.2.1 =
      rationalEllipsoidGuardedTypedFold
        (fun _ : Fin n => (0 : ℚ), 1)
        [] trace by
      exact congrArg Prod.fst htrace]
    simpa only [typed, rationalEllipsoidAdaptiveIdentityTypedState]
      using hshape
  have hcompleted :
      result.2.2 = List.replicate trace.length () := by
    simpa only [typed, rationalEllipsoidAdaptiveIdentityTypedState,
      List.nil_append] using congrArg Prod.snd htrace
  have hbudget :=
    rationalEllipsoidStateBitBudget_with_markers_le_monomial
      n trace.length L hnL hkL hL
  have hmarkers :
      UL.size (List.replicate trace.length ()) =
        2 * (trace.length + 1) := by
    simpa only [List.length_replicate] using
      ellipsoid_unit_marker_size
        (List.replicate trace.length ())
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
    rw [hcompleted, hmarkers]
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


/-- The complete source pays for all physical states of an
identity-start adaptive run at every prefix. -/
theorem rationalEllipsoidAdaptiveIdentitySource_prefixBound
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (clock : List Unit)
    (hn : 2 ≤ n) :
    let source := rationalEllipsoidAdaptiveIdentitySource A b
    let initial :=
      (source,
        rationalEllipsoidAdaptiveTypedState_print
          (rationalEllipsoidAdaptiveIdentityTypedState n))
    ∀ consumed remaining,
      clock = consumed ++ remaining →
      IterationEncoding.size
        (rationalEllipsoidAdaptiveOracleIterate
          consumed initial) ≤
        1048576 *
          (InputEncoding.size (initial, clock) + 1) ^ 4 := by
  dsimp only
  intro consumed remaining hsplit
  exact rationalEllipsoidAdaptiveIdentityPrefix_size_le_cap
    A b clock consumed hn (by rw [hsplit]; simp)


/-- The source-paid physical program runs the exact typed adaptive
recurrence on every finite physical clock from the identity state. -/
theorem rationalEllipsoidAdaptiveOracleSourceFold_identity_exact
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (clock : List Unit)
    (hn : 2 ≤ n) :
    let source := rationalEllipsoidAdaptiveIdentitySource A b
    let typed := rationalEllipsoidAdaptiveIdentityTypedState n
    (rationalEllipsoidAdaptiveOracleSourceFold
      1048576 4).run
        ((source,
          rationalEllipsoidAdaptiveTypedState_print typed), clock) =
      (source,
        rationalEllipsoidAdaptiveTypedState_print
          (rationalEllipsoidAdaptiveTypedIterate
            A b clock typed)) := by
  dsimp only
  have hprefix :=
    rationalEllipsoidAdaptiveIdentitySource_prefixBound
      A b clock hn
  have hexact :=
    rationalEllipsoidAdaptiveOracleSourceFold_exact_of_prefixBound
      1048576 4
      (rationalEllipsoidAdaptiveIdentitySource A b,
        rationalEllipsoidAdaptiveTypedState_print
          (rationalEllipsoidAdaptiveIdentityTypedState n))
      clock hprefix
  exact hexact.trans
    (rationalEllipsoidAdaptiveOracleIterate_typed
      A b clock (rationalEllipsoidAdaptiveIdentityTypedState n))

end SymPlGH.Bridge
