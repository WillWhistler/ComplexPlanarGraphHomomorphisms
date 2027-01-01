module

public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedRawHost
public import SymPlGH.Problem.Nonplanar.NonplanarCSPSelectiveMachine

/-!
# Source-paid exceptional-row count in a mixed Cai–Fu CSP

The selected open-witness value law uses the number of exceptional
rows. This module identifies that subtype cardinal with a literal
filter of the source's framed constraint list, then prints it in unary
with a standard-TM2 program.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open scoped Classical

variable {arity : ℕ}

private theorem list_filter_length_eq_fin_card
    {α : Type} (items : List α) (p : α → Bool) :
    (items.filter p).length =
      ((Finset.univ : Finset (Fin items.length)).filter
        (fun i => p items[i] = true)).card := by
  induction items with
  | nil => simp
  | cons head tail ih =>
      simp only [List.length_cons]
      rw [Fin.card_filter_univ_succ]
      by_cases hp : p head = true <;>
        simp [hp] <;>
        simpa only [Fin.getElem_fin] using ih

/-- The exceptional subtype cardinal is exactly the number of
physical source records carrying the adjoined label. -/
theorem caiFuMixedRawExceptional_card_eq_filter_length
    (P : Presentation 2)
    (table : (Fin arity → Fin 2) → P.K)
    (input : CheckedRawCSP (caiFuMixedSourceLanguage P table)) :
    Fintype.card (CaiFuMixedRawExceptional P table input) =
      (input.val.constraints.filter
        (fun item => item.label = P.palette.right.length)).length := by
  classical
  change Fintype.card
      { c : Fin input.val.constraints.length //
        ¬ (input.val.labelAt input.property c).val <
          P.palette.right.length } = _
  rw [Fintype.card_subtype]
  rw [list_filter_length_eq_fin_card]
  apply congrArg Finset.card
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hbound : (input.val.labelAt input.property c).val <
      P.palette.right.length + 1 := by
    simpa [caiFuCor710NamedAmbientLanguage, languageOfList] using
      (input.val.labelAt input.property c).isLt
  have hlabel : (input.val.labelAt input.property c).val =
      (input.val.constraints[c.val]'c.isLt).label := rfl
  rw [hlabel] at hbound
  rw [hlabel]
  simp only [decide_eq_true_eq]
  simp only [Fin.getElem_fin] at *
  omega

/-- The physical framed source rows pay for filtering the unique
adjoined label and printing its occurrence count in unary. -/
noncomputable def caiFuMixedExceptionalCountRawProgram
    (P : Presentation 2)
    (_table : (Fin arity → Fin 2) → P.K) :
    Program RawInstance ℕ
      RawInstance.complexityBitEncoding unaryNatBitEncoding :=
  (framedListLengthUnary RawConstraint.bitEncoding).comp
    ((rawConstraintLabelBlockProgram P.palette.right.length).comp
      RawInstance.constraintListProgram)

/-- The raw exceptional count program counts the constraints with the exceptional label. -/
@[simp] theorem caiFuMixedExceptionalCountRawProgram_run
    (P : Presentation 2)
    (table : (Fin arity → Fin 2) → P.K)
    (code : RawInstance) :
    (caiFuMixedExceptionalCountRawProgram P table).run code =
      (code.constraints.filter
        (fun item => item.label = P.palette.right.length)).length := by
  simp [caiFuMixedExceptionalCountRawProgram]

/-- The checked fixed mixed-language source has the same paid unary
exceptional-row count as its semantic subtype. -/
noncomputable def caiFuMixedExceptionalCountProgram
    (P : Presentation 2)
    (table : (Fin arity → Fin 2) → P.K) :
    Program (CheckedRawCSP (caiFuMixedSourceLanguage P table)) ℕ
      (checkedRawCSPBitEncoding (caiFuMixedSourceLanguage P table))
      unaryNatBitEncoding :=
  (caiFuMixedExceptionalCountRawProgram P table).restrictInput
    (predicate := fun code =>
      code.WellFormed
        (caiFuMixedSourceLanguage P table).toIndexedArityFamily)

/-- The exceptional count program counts the exceptional constraints. -/
@[simp] theorem caiFuMixedExceptionalCountProgram_run
    (P : Presentation 2)
    (table : (Fin arity → Fin 2) → P.K)
    (input : CheckedRawCSP (caiFuMixedSourceLanguage P table)) :
    (caiFuMixedExceptionalCountProgram P table).run input =
      Fintype.card (CaiFuMixedRawExceptional P table input) := by
  change (caiFuMixedExceptionalCountRawProgram P table).run
      input.val = _
  rw [caiFuMixedExceptionalCountRawProgram_run]
  exact (caiFuMixedRawExceptional_card_eq_filter_length
    P table input).symm

/-- Standard-TM2 recovery multiplies an oracle answer by the inverse
projective scalar once per exceptional source row. -/
noncomputable def caiFuMixedScalarRecoveryProgram
    (P : Presentation 2)
    (table : (Fin arity → Fin 2) → P.K)
    (scalar : P.K) :
    Program
      (CheckedRawCSP (caiFuMixedSourceLanguage P table) × P.K)
      P.K
      (prodBitEncoding
        (checkedRawCSPBitEncoding (caiFuMixedSourceLanguage P table))
        P.bitEncoding)
      P.bitEncoding := by
  let I := checkedRawCSPBitEncoding (caiFuMixedSourceLanguage P table)
  let input := prodBitEncoding I P.bitEncoding
  let source : Program
      (CheckedRawCSP (caiFuMixedSourceLanguage P table) × P.K)
      (CheckedRawCSP (caiFuMixedSourceLanguage P table))
      input I := projectFirst I P.bitEncoding
  let answer : Program
      (CheckedRawCSP (caiFuMixedSourceLanguage P table) × P.K)
      P.K input P.bitEncoding := projectSecond I P.bitEncoding
  let count := (caiFuMixedExceptionalCountProgram P table).comp source
  let markers := unaryMarkers.comp count
  let scalarValue : Program
      (CheckedRawCSP (caiFuMixedSourceLanguage P table) × P.K)
      P.K input P.bitEncoding :=
    constant input P.bitEncoding scalar⁻¹
  let power := P.fieldPowerMarkersProgram.comp
    (scalarValue.fanout markers)
  exact P.multiplicationProgram.comp (power.fanout answer)

/-- The scalar recovery program recovers the value from the scaled answer. -/
@[simp] theorem caiFuMixedScalarRecoveryProgram_run
    (P : Presentation 2)
    (table : (Fin arity → Fin 2) → P.K)
    (scalar : P.K)
    (input : CheckedRawCSP (caiFuMixedSourceLanguage P table))
    (answer : P.K) :
    (caiFuMixedScalarRecoveryProgram P table scalar).run
        (input, answer) =
      (scalar⁻¹) ^
        Fintype.card (CaiFuMixedRawExceptional P table input) *
          answer := by
  simp [caiFuMixedScalarRecoveryProgram, unaryMarkers]

end SymPlGH.Bridge
