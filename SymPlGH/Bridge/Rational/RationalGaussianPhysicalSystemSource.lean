module

public import SymPlGH.Bridge.Rational.RationalGaussianInactiveRHSProgram
public import SymPlGH.Complexity.Structured.FramedListZipDefault
public import SymPlGH.Complexity.Structured.FramedListCartesian
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.RationalAugmentedRowsProgram
public import SymPlGH.Complexity.Structured.UnaryBoundedConversion
public import SymPlGH.Complexity.Structured.UnaryRange

/-!
# Physical rational-system source for Gaussian feasibility

Coefficient rows, right-hand-side entries and column unit markers
are separate framed input lists. The first two lists produce an
augmented matrix with a zero default for a missing right-hand-side
entry. The marker frames pay for the complete ordered column
schedule. Every malformed framed input still has a defined output.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Core
open SymPlGH.Complexity.Structured

abbrev Q_rationalGaussianPhysicalSystemSource := ratBitEncoding
abbrev QL_rationalGaussianPhysicalSystemSource := listBitEncoding Q_rationalGaussianPhysicalSystemSource
abbrev QLL_rationalGaussianPhysicalSystemSource := listBitEncoding QL_rationalGaussianPhysicalSystemSource
abbrev N_rationalGaussianPhysicalSystemSource := natBitEncoding
abbrev RationalGaussianPhysicalSystemSource.NL := listBitEncoding N_rationalGaussianPhysicalSystemSource
open RationalGaussianPhysicalSystemSource
abbrev RationalGaussianPhysicalSystemSource.U := listBitEncoding unitBitEncoding
abbrev RationalGaussianPhysicalSystemSource.SystemWord := prodBitEncoding QLL_rationalGaussianPhysicalSystemSource QL_rationalGaussianPhysicalSystemSource
abbrev Input_rationalGaussianPhysicalSystemSource := prodBitEncoding SystemWord U
abbrev RationalGaussianPhysicalSystemSource.Gaussian := prodBitEncoding N_rationalGaussianPhysicalSystemSource QLL_rationalGaussianPhysicalSystemSource
abbrev Source_rationalGaussianPhysicalSystemSource := prodBitEncoding Gaussian NL

/-- Compile the three physical source lists into the augmented
Gaussian word and the ordered column schedule. -/
noncomputable def rationalGaussianPhysicalSystemSource :
    Program ((List (List ℚ) × List ℚ) × List Unit)
      ((ℕ × List (List ℚ)) × List ℕ) Input_rationalGaussianPhysicalSystemSource Source_rationalGaussianPhysicalSystemSource := by
  let system := projectFirst SystemWord U
  let markers := projectSecond SystemWord U
  let coefficients := (projectFirst QLL_rationalGaussianPhysicalSystemSource QL_rationalGaussianPhysicalSystemSource).comp system
  let rhs := (projectSecond QLL_rationalGaussianPhysicalSystemSource QL_rationalGaussianPhysicalSystemSource).comp system
  let augmented := rationalAugmentedRowsProgram.comp
    (coefficients.fanout rhs)
  let initial := (constant Input_rationalGaussianPhysicalSystemSource N_rationalGaussianPhysicalSystemSource 0).fanout augmented
  let schedule := unaryRange.comp
    ((framedListLengthUnary unitBitEncoding).comp markers)
  exact initial.fanout schedule

/-- The system source program builds the initial elimination state. -/
@[simp] theorem rationalGaussianPhysicalSystemSource_run
    (coefficients : List (List ℚ))
    (rhs : List ℚ) (markers : List Unit) :
    rationalGaussianPhysicalSystemSource.run
        ((coefficients, rhs), markers) =
      ((0, (coefficients.mapIdx fun i row =>
        (row, rhs[i]?.getD 0)).map fun pair =>
          pair.1 ++ [pair.2]),
       List.range markers.length) := by
  simp [rationalGaussianPhysicalSystemSource]

private theorem rationalAugmentedRow_word
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (row : Fin m) :
    List.ofFn (rationalAugmentedMatrix A b row) =
      List.ofFn (A row) ++ [b row] := by
  rw [List.ofFn_succ']
  simp only [rationalAugmentedMatrix_castSucc,
    rationalAugmentedMatrix_last, List.concat_eq_append]

/-- On typed coefficient and RHS tables, the physical compiler
produces exactly the canonical augmented Gaussian source word. -/
theorem rationalGaussianPhysicalSystemSource_typed
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) :
    rationalGaussianPhysicalSystemSource.run
      ((List.ofFn (fun row : Fin m => List.ofFn (A row)),
        List.ofFn b), List.replicate n ()) =
      ((0, List.ofFn (fun row : Fin m =>
        List.ofFn (rationalAugmentedMatrix A b row))),
       List.range n) := by
  rw [rationalGaussianPhysicalSystemSource_run]
  simp only [List.length_replicate]
  simp only [Prod.mk.injEq, true_and, and_true]
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have him : i < m := by
      simpa only [List.length_map, List.length_mapIdx,
        List.length_ofFn] using hi
    rw [List.getElem_map, List.getElem_mapIdx,
      List.getElem_ofFn]
    simp only [List.getElem?_ofFn]
    rw [dite_eq_left him]
    simp only [Option.getD_some]
    rw [List.getElem_ofFn]
    exact (rationalAugmentedRow_word A b ⟨i, him⟩).symm

/-- A standard-TM2 rational feasibility test on physically framed
coefficient rows, RHS entries and unit column markers. -/
noncomputable def rationalGaussianPhysicalSystemFeasibilityProgram :
    Program ((List (List ℚ) × List ℚ) × List Unit)
      Bool Input_rationalGaussianPhysicalSystemSource boolBitEncoding :=
  rationalGaussianInactiveRHSZeroProgram.comp
    rationalGaussianPhysicalSystemSource

/-- The feasibility program decides whether the system has a solution. -/
@[simp] theorem rationalGaussianPhysicalSystemFeasibilityProgram_run
    (coefficients : List (List ℚ))
    (rhs : List ℚ) (markers : List Unit) :
    rationalGaussianPhysicalSystemFeasibilityProgram.run
      ((coefficients, rhs), markers) =
    rationalGaussianInactiveRHSZeroProgram.run
      (rationalGaussianPhysicalSystemSource.run
        ((coefficients, rhs), markers)) := rfl

/-- On the canonical finite system, the physical standard-TM2
program accepts exactly when a rational solution exists. -/
theorem rationalGaussianPhysicalSystemFeasibilityProgram_feasible_iff
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) :
    rationalGaussianPhysicalSystemFeasibilityProgram.run
        ((List.ofFn (fun row : Fin m => List.ofFn (A row)),
          List.ofFn b), List.replicate n ()) = true ↔
      ∃ x : Fin n → ℚ, RationalSystem A b x := by
  rw [rationalGaussianPhysicalSystemFeasibilityProgram_run,
    rationalGaussianPhysicalSystemSource_typed]
  exact rationalGaussianInactiveRHSZeroProgram_feasible_iff A b

end SymPlGH.Bridge
