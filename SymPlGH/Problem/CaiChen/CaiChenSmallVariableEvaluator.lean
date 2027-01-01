module

public import SymPlGH.Problem.Nonplanar.NonplanarCSPAssignmentWeightProgram
public import SymPlGH.Problem.Finite.FiniteGroupFaceGaugeLanguage
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.ProductRouting
public import SymPlGH.Statement.FieldListSumProgram

/-!
# Fixed-language CSP evaluation with at most one variable

The program for one variable evaluates the fixed language on each domain
element and sums the resulting assignment weights. Ordered scopes are read
by the local-weight program, so repeated variable positions and
nullary constraints use the same rule as the native CSP semantics.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity.Structured

/-- The unique empty assignment is evaluated through the ordinary costed
constraint-product program. Nullary weights, including zero, are retained. -/
noncomputable def zeroVariablePartitionProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d) (fallback : Fin d) :
    Program (CheckedRawCSP L) P.K
      (checkedRawCSPBitEncoding L) P.bitEncoding := by
  let E := checkedRawCSPBitEncoding L
  let A := listBitEncoding (finBitEncoding d)
  let empty : Program (CheckedRawCSP L) (List (Fin d)) E A :=
    constant E A []
  exact (originalAssignmentWeightProgram P L fallback).comp
    (empty.fanout (Program.identity E))

/-- The zero-variable partition program returns the weight of the empty assignment. -/
@[simp] theorem zeroVariablePartitionProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d) (fallback : Fin d)
    (input : CheckedRawCSP L) :
    (zeroVariablePartitionProgram P L fallback).run input =
      (originalAssignmentWeightProgram P L fallback).run ([], input) := by
  simp [zeroVariablePartitionProgram]

/-- A costed fixed-domain sweep of every assignment to one variable.
The domain size and language are fixed by the exact presentation. -/
noncomputable def oneVariablePartitionProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d) (fallback : Fin d) :
    Program (CheckedRawCSP L) P.K
      (checkedRawCSPBitEncoding L) P.bitEncoding := by
  let E := checkedRawCSPBitEncoding L
  let A := listBitEncoding (finBitEncoding d)
  let Words := listBitEncoding A
  let assignments : List (List (Fin d)) :=
    List.ofFn fun colour : Fin d => [colour]
  let source : Program (CheckedRawCSP L)
      (CheckedRawCSP L × List (List (Fin d)))
      E (prodBitEncoding E Words) :=
    (Program.identity E).fanout (constant E Words assignments)
  let weight : Program (CheckedRawCSP L × List (Fin d)) P.K
      (prodBitEncoding E A) P.bitEncoding :=
    (originalAssignmentWeightProgram P L fallback).comp
      (swapProduct E A)
  exact P.fieldListSum.comp ((retainedWordRow weight).comp source)

/-- The one-variable partition program sums over the colours. -/
@[simp] theorem oneVariablePartitionProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d) (fallback : Fin d)
    (input : CheckedRawCSP L) :
    (oneVariablePartitionProgram P L fallback).run input =
      (List.ofFn fun colour : Fin d =>
        (originalAssignmentWeightProgram P L fallback).run
          ([colour], input)).sum := by
  simp [oneVariablePartitionProgram, Function.comp_def]

/-- Exact evaluation of a checked zero-variable instance. Every checked
constraint then has a nullary scope. -/
theorem zeroVariablePartitionProgram_exact
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d) (fallback : Fin d)
    (input : CheckedRawCSP L)
    (hzero : input.val.variableCount = 0) :
    (zeroVariablePartitionProgram P L fallback).run input =
      checkedRawCSPPartition L input := by
  rw [zeroVariablePartitionProgram_run]
  let assignment : Fin input.val.variableCount → Fin d :=
    fun i => (Fin.cast hzero i).elim0
  have hword : List.ofFn assignment = ([] : List (Fin d)) := by
    simp [hzero]
  rw [← hword, originalAssignmentWeightProgram_checked]
  unfold checkedRawCSPPartition WeightedInstance.partitionFunction
  haveI : Subsingleton (Fin input.val.variableCount → Fin d) := by
    rw [hzero]
    infer_instance
  exact (Fintype.sum_subsingleton _ assignment).symm

/-- Exact evaluation of a checked one-variable instance, including
repeated occurrences of that variable in a constraint scope. -/
theorem oneVariablePartitionProgram_exact
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d) (fallback : Fin d)
    (input : CheckedRawCSP L)
    (hone : input.val.variableCount = 1) :
    (oneVariablePartitionProgram P L fallback).run input =
      checkedRawCSPPartition L input := by
  rw [oneVariablePartitionProgram_run, List.sum_ofFn]
  unfold checkedRawCSPPartition WeightedInstance.partitionFunction
  haveI : Unique (Fin input.val.variableCount) := by
    rw [hone]
    infer_instance
  calc
    (∑ colour : Fin d,
        (originalAssignmentWeightProgram P L fallback).run
          ([colour], input)) =
      ∑ colour : Fin d,
        (input.val.denoteWeighted L input.property).assignmentWeight
          (fun _ => colour) := by
      apply Fintype.sum_congr
      intro colour
      have hword :
          List.ofFn (fun _ : Fin input.val.variableCount => colour) =
            [colour] := by
        simp [hone]
      rw [← hword, originalAssignmentWeightProgram_checked]
      rfl
    _ = ∑ assignment : Fin input.val.variableCount → Fin d,
        (input.val.denoteWeighted L input.property).assignmentWeight
          assignment := by
      symm
      apply Fintype.sum_equiv
        (Equiv.funUnique (Fin input.val.variableCount) (Fin d))
      intro assignment
      congr 1
      funext i
      have hi : i = (default : Fin input.val.variableCount) :=
        Subsingleton.elim i default
      subst i
      simp [Equiv.funUnique_apply]

section FaceGauge

variable {G : Type} [Group G]

end FaceGauge

end SymPlGH.Problem.CaiChen
