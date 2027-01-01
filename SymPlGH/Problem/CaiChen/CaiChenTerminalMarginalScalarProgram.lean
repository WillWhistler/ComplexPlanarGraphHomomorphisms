module

public import SymPlGH.Problem.Nonplanar.NonplanarCSPAssignmentWeightProgram
public import SymPlGH.Problem.Nonplanar.NonplanarCSPMarginalCoordinateWriter
public import SymPlGH.Problem.Finite.FiniteGroupFaceGaugeLanguage
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Source-paid scalar coordinates at the terminal marginal level

At suffix zero, a marginal coordinate is the weight of one complete
assignment. The checked CSP code, ordered pre, and last colour are
retained in the machine input. The fixed-language local-weight machine
and exact field product supply the scalar, including zero weights,
repeated variables, and nullary constraints.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity.Structured

private theorem listOfFn_cast
    {n m : ℕ} {α : Type}
    (h : n = m) (f : Fin m → α) :
    List.ofFn (fun index : Fin n => f (Fin.cast h index)) =
      List.ofFn f := by
  cases h
  rfl

/-- Produce one complete assignment word and evaluate its checked
original-language weight with the fixed presentation's field arithmetic. -/
noncomputable def terminalMarginalScalarProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d) (fallback : Fin d) :
    Program (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding := by
  let C := checkedRawCSPBitEncoding L
  let N := natBitEncoding
  let A := listBitEncoding (finBitEncoding d)
  let E := originalMarginalRowContextEncoding P L
  let F := finBitEncoding d
  let In := prodBitEncoding E F
  let context : Program _ (OriginalMarginalRowContext P L)
      In E := projectFirst E F
  let colour : Program _ (Fin d) In F :=
    projectSecond E F
  let base : Program _ (CheckedRawCSP L × ℕ)
      In (prodBitEncoding C N) :=
    (projectFirst (prodBitEncoding C N) A).comp context
  let source : Program _ (CheckedRawCSP L) In C :=
    (projectFirst C N).comp base
  let pre : Program _ (List (Fin d)) In A :=
    (projectSecond (prodBitEncoding C N) A).comp context
  let last : Program _ (List (Fin d)) In A :=
    (singletonFramedList F).comp colour
  let assignment : Program _ (List (Fin d)) In A :=
    (appendFramedList F).comp (pre.fanout last)
  exact (originalAssignmentWeightProgram P L fallback).comp
    (assignment.fanout source)

/-- The terminal marginal scalar program returns the original assignment weight of `pre ++
    [colour]` in `input`. -/
@[simp] theorem terminalMarginalScalarProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d) (fallback : Fin d)
    (input : CheckedRawCSP L)
    (suffix : ℕ) (pre : List (Fin d))
    (colour : Fin d) :
    (terminalMarginalScalarProgram P L fallback).run
        ((((input, suffix), pre), colour)) =
      (originalAssignmentWeightProgram P L fallback).run
        (pre ++ [colour], input) := by
  rfl

/-- The terminal scalar is the exact zero-suffix marginal coordinate
on every valid complete assignment split. -/
theorem terminalMarginalScalarProgram_exact
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d) (fallback : Fin d)
    (input : CheckedRawCSP L)
    (rowArity : ℕ)
    (hcount : (rowArity + 1) + 0 =
      input.val.variableCount)
    (pre : Fin rowArity → Fin d)
    (colour : Fin d) :
    (terminalMarginalScalarProgram P L fallback).run
        ((((input, 0), List.ofFn pre), colour)) =
      suffixMarginal (rawListWeight L input) 0
        (List.ofFn pre ++ [colour]) := by
  rw [terminalMarginalScalarProgram_run]
  have hcount' : rowArity + 1 = input.val.variableCount := by
    omega
  let assignment : Fin input.val.variableCount → Fin d :=
    fun index => (Fin.snoc pre colour :
      Fin (rowArity + 1) → Fin d)
      (Fin.cast hcount'.symm index)
  have hword : List.ofFn assignment =
      List.ofFn pre ++ [colour] := by
    have hcast : List.ofFn assignment =
        List.ofFn (Fin.snoc pre colour) := by
      exact listOfFn_cast hcount'.symm
        (Fin.snoc pre colour)
    rw [hcast, List.ofFn_succ']
    simp
  rw [← hword, originalAssignmentWeightProgram_checked]
  simp only [suffixMarginal, rawListWeight_ofFn]

/-- Print the complete terminal row of `d` exact marginal coordinates
from the checked source code. -/
noncomputable def terminalMarginalCoordinateRowProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d) (fallback : Fin d) :
    Program (OriginalMarginalRowContext P L) (List P.K)
      (originalMarginalRowContextEncoding P L)
      (listBitEncoding P.bitEncoding) :=
  originalMarginalCoordinateRowProgram P L
    (terminalMarginalScalarProgram P L fallback)

section FaceGauge

variable {G : Type} [Group G]

end FaceGauge

end SymPlGH.Problem.CaiChen
