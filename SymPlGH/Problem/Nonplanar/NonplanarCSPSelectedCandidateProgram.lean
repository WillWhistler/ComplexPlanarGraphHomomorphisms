module

public import SymPlGH.Problem.Nonplanar.NonplanarCSPSelectivePower
public import SymPlGH.Problem.Nonplanar.NonplanarCSPProductClasses
public import SymPlGH.Problem.Nonplanar.NonplanarCSPSelectiveMachine
public import SymPlGH.Problem.Nonplanar.NonplanarCSPCandidateQueries
public import SymPlGH.Complexity.Structured.FramedListFilter

/-!
# Source-paid nonzero candidate enumeration and selective queries

The fixed-palette count-vector machine enumerates and
deduplicates exact candidate products. A physical singleton comparison
removes zero, leaving precisely the positive-power interpolation nodes.
Those physical frames pay for the number and size of the selective
query codes.
-/

@[expose] public section

namespace SymPlGH.Problem.CSP

open SymPlGH.Statement
open SymPlGH.Bridge
open SymPlGH.Complexity.Structured

variable {d : ℕ}

/-- Compare an exact encoded field value with zero by a singleton
first-occurrence scan. -/
noncomputable def nonzeroValueProgram
    (P : Presentation d) :
    Program P.K Bool (valueBitEncoding P) boolBitEncoding := by
  classical
  let V := valueBitEncoding P
  let singletonZero : Program P.K (List P.K)
      V (listBitEncoding V) :=
    constant V (listBitEncoding V) [0]
  let index : Program P.K ℕ V natBitEncoding :=
    (firstIndexFramedList V).comp
      ((Program.identity V).fanout singletonZero)
  let zero : Program P.K ℕ V natBitEncoding :=
    constant V natBitEncoding 0
  exact lessThan.comp (zero.fanout index)

/-- Running `nonzeroValueProgram` on `value` returns `decide (value ≠ 0)`. -/
@[simp] theorem nonzeroValueProgram_run
    (P : Presentation d) [DecidableEq P.K] (value : P.K) :
    (nonzeroValueProgram P).run value = decide (value ≠ 0) := by
  classical
  by_cases hzero : value = 0
  · subst value
    simp [nonzeroValueProgram]
  · have hreverse : (0 : P.K) ≠ value := Ne.symm hzero
    simp [nonzeroValueProgram, hzero, hreverse,
      List.idxOf]

/-- Deduplicated fixed-palette products with zero removed by a
source-paid field-value comparison. -/
noncomputable def RawInstance.selectedProductCandidatesProgram
    (P : Presentation d)
    (L : WeightedLanguage P.K d) :
    Program RawInstance (List P.K)
      RawInstance.complexityBitEncoding
      (listBitEncoding (valueBitEncoding P)) :=
  (filterFramedList (nonzeroValueProgram P)).comp
    (RawInstance.exactDistinctCandidateValuesProgram P L id)

/-- The selected candidates program lists the selected product candidates. -/
@[simp] theorem RawInstance.selectedProductCandidatesProgram_run
    (P : Presentation d)
    [DecidableEq P.K]
    (L : WeightedLanguage P.K d)
    (code : RawInstance) :
    (RawInstance.selectedProductCandidatesProgram P L).run code =
      ((RawInstance.exactDistinctCandidateValuesProgram P L id).run
        code).filter (fun value => decide (value ≠ 0)) := by
  simp only [RawInstance.selectedProductCandidatesProgram,
    Program.comp_run, filterFramedList_run]
  apply List.filter_congr
  intro value _
  exact nonzeroValueProgram_run P value

/-- Print one checked selective query per distinct nonzero candidate
node. The number of candidate frames pays for the unary query range. -/
noncomputable def RawInstance.selectedCandidatePowerQueriesProgram
    (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (chosen : ℕ) :
    Program RawInstance (List RawInstance)
      RawInstance.complexityBitEncoding
      (listBitEncoding RawInstance.complexityBitEncoding) :=
  (RawInstance.selectedPowerQueryRangeFromFramesProgram
    (valueBitEncoding P) chosen).comp
      ((Program.identity RawInstance.complexityBitEncoding).fanout
        (RawInstance.selectedProductCandidatesProgram P L))

/-- The selected power queries program returns, for each `k` below the length of the selected
    product candidate list, the code with the constraints carrying the chosen label repeated `k`
    times. -/
@[simp] theorem RawInstance.selectedCandidatePowerQueriesProgram_run
    (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (chosen : ℕ) (code : RawInstance) :
    (RawInstance.selectedCandidatePowerQueriesProgram
      P L chosen).run code =
      (List.range
        ((RawInstance.selectedProductCandidatesProgram P L).run
          code).length).map
        (code.repeatSelectedConstraints chosen ·) := by
  simp [RawInstance.selectedCandidatePowerQueriesProgram]

end SymPlGH.Problem.CSP
