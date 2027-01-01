module

public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76OneUnaryPowers
public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76PhysicalRows

/-!
# Physical numeric rows from one original fourth-root unary

The Corollary 7.6 query has a ternary label and four normalized
unary labels. The replacement language has only the ternary and one
original named `[s,sω]` unary. Every old unary row keeps its original
occurrence edge and is relabeled to the original unary; the remaining
copies are appended as new singleton rows in source row order.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Problem
open SymPlGH.Problem.CSP

variable {K : Type} [Field K]

/-- Physical source label zero is the ternary. Other valid source
labels 1..4 use 4, 2, 1, 3 copies of the original unary. -/
def caiFuCor76PowerCountOfLabel : ℕ → ℕ
  | 1 => 4
  | 2 => 2
  | 3 => 1
  | 4 => 3
  | _ => 0

/-- The old constraint row remains at the same physical right-port
position, with a target label from the two original source symbols. -/
def caiFuCor76PowerOldRow (row : RawConstraint) : RawConstraint :=
  { label := if row.label = 0 then 0 else 1,
    scope := row.scope }

/-- Remaining original unary rows after the old row has supplied its
first factor. Ternary rows and the one-copy ω row add no leaves. -/
def caiFuCor76PowerExtraRows (row : RawConstraint) :
    List RawConstraint :=
  List.replicate (caiFuCor76PowerCountOfLabel row.label - 1)
    { label := 1, scope := row.scope }

/-- Append the extra unary leaves after all original right rows,
preserving every original incidence-edge identifier. -/
def caiFuCor76OneUnaryRawRewrite (code : RawInstance) :
    RawInstance where
  variableCount := code.variableCount
  constraints := code.constraints.map caiFuCor76PowerOldRow ++
    code.constraints.flatMap caiFuCor76PowerExtraRows

/-- The source-paid scalar exponent is the total number of actual
right-unary occurrences in the printed target. -/
def caiFuCor76OneUnaryPowerTotal (code : RawInstance) : ℕ :=
  (code.constraints.map
    (fun row => caiFuCor76PowerCountOfLabel row.label)).sum

/-- The one-unary rewrite keeps the number of variables. -/
@[simp] theorem caiFuCor76OneUnaryRawRewrite_variableCount
    (code : RawInstance) :
    (caiFuCor76OneUnaryRawRewrite code).variableCount =
      code.variableCount := rfl

/-- The relabeled old row has exactly the same arity as its valid
Corollary 7.6 source row. -/
theorem caiFuCor76PowerOldRow_arity
    (table : (Fin 3 → Fin 2) → K) (scalar ω : K)
    (label : Fin 5) :
    (caiFuCor76NamedPowerTargetLanguage table scalar ω).arity
      ⟨if label.val = 0 then 0 else 1, by
        change (if label.val = 0 then 0 else 1) < 2
        split_ifs <;> decide⟩ =
      (caiFuCor76TargetLanguage table ω).arity label := by
  fin_cases label <;>
    rfl

private theorem caiFuCor76SourceUnary_arity
    (table : (Fin 3 → Fin 2) → K) (ω : K)
    (label : Fin 5) (hlabel : label ≠ 0) :
    (caiFuCor76TargetLanguage table ω).arity label = 1 := by
  cases label using Fin.cases with
  | zero => exact False.elim (hlabel rfl)
  | succ choice => rfl

/-- A valid nonzero source label denotes a singleton unary row. -/
theorem caiFuCor76PowerUnaryRow_scopeLength
    (table : (Fin 3 → Fin 2) → K) (ω : K)
    (variableCount : ℕ) (row : RawConstraint)
    (hrow : row.WellFormed
      (caiFuCor76TargetLanguage table ω).toIndexedArityFamily
      variableCount)
    (hlabel : row.label ≠ 0) :
    row.scope.length = 1 := by
  let label : Fin 5 := ⟨row.label, hrow.label_lt⟩
  have hnonzero : label ≠ 0 := by
    intro hz
    exact hlabel (congrArg Fin.val hz)
  have hs := hrow.scopeLength
  change row.scope.length =
    (caiFuCor76TargetLanguage table ω).arity label at hs
  rw [caiFuCor76SourceUnary_arity table ω label hnonzero] at hs
  exact hs

/-- The power count of label `choice + 1` is the power count of the choice. -/
@[simp] theorem caiFuCor76PowerCountOfLabel_succ
    (choice : Fin 4) :
    caiFuCor76PowerCountOfLabel (choice.val + 1) =
      caiFuCor76PowerCount choice := by
  fin_cases choice <;> rfl

/-- Rewriting a well-formed old row gives a well-formed row. -/
theorem caiFuCor76PowerOldRow_wellFormed
    (table : (Fin 3 → Fin 2) → K) (scalar ω : K)
    (variableCount : ℕ) (row : RawConstraint)
    (hrow : row.WellFormed
      (caiFuCor76TargetLanguage table ω).toIndexedArityFamily
      variableCount) :
    (caiFuCor76PowerOldRow row).WellFormed
      (caiFuCor76NamedPowerTargetLanguage table scalar ω).toIndexedArityFamily
      variableCount := by
  let label : Fin 5 := ⟨row.label, hrow.label_lt⟩
  refine ⟨?_, ?_, ?_⟩
  · change (if row.label = 0 then 0 else 1) < 2
    split_ifs <;> omega
  · change row.scope.length =
      (caiFuCor76NamedPowerTargetLanguage table scalar ω).arity
        ⟨if row.label = 0 then 0 else 1, by
          change (if row.label = 0 then 0 else 1) < 2
          split_ifs <;> decide⟩
    rw [caiFuCor76PowerOldRow_arity table scalar ω label]
    exact hrow.scopeLength
  · exact hrow.variables_lt

/-- The extra rows of a well-formed row are well formed for the named power target language. -/
theorem caiFuCor76PowerExtraRows_wellFormed
    (table : (Fin 3 → Fin 2) → K) (scalar ω : K)
    (variableCount : ℕ) (row : RawConstraint)
    (hrow : row.WellFormed
      (caiFuCor76TargetLanguage table ω).toIndexedArityFamily
      variableCount) :
    ∀ extra ∈ caiFuCor76PowerExtraRows row,
      extra.WellFormed
        (caiFuCor76NamedPowerTargetLanguage table scalar ω).toIndexedArityFamily
        variableCount := by
  intro extra hmem
  have hlabel : row.label ≠ 0 := by
    intro hzero
    simp [caiFuCor76PowerExtraRows, hzero,
      caiFuCor76PowerCountOfLabel] at hmem
  have hscope := caiFuCor76PowerUnaryRow_scopeLength
    table ω variableCount row hrow hlabel
  have hextra : extra = { label := 1, scope := row.scope } :=
    (List.mem_replicate.mp hmem).2
  subst extra
  refine ⟨?_, ?_, hrow.variables_lt⟩
  · simp [caiFuCor76NamedPowerTargetLanguage]
  · change row.scope.length = 1
    exact hscope

/-- Every printed numeric row is checked against exactly two
original target labels, with no derived unary-power label. -/
theorem caiFuCor76OneUnaryRawRewrite_wellFormed
    (table : (Fin 3 → Fin 2) → K) (scalar ω : K)
    (code : RawInstance)
    (hwell : code.WellFormed
      (caiFuCor76TargetLanguage table ω).toIndexedArityFamily) :
    (caiFuCor76OneUnaryRawRewrite code).WellFormed
      (caiFuCor76NamedPowerTargetLanguage table scalar ω).toIndexedArityFamily := by
  constructor
  intro output hmem
  rcases List.mem_append.mp hmem with hold | hextra
  · obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hold
    exact caiFuCor76PowerOldRow_wellFormed table scalar ω
      code.variableCount row (hwell.constraintWellFormed row hrow)
  · obtain ⟨row, hrow, hout⟩ := List.mem_flatMap.mp hextra
    exact caiFuCor76PowerExtraRows_wellFormed
      table scalar ω code.variableCount row
      (hwell.constraintWellFormed row hrow) output hout

end SymPlGH.Bridge
