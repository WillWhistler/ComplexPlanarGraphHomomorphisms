module

public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76MixedVirtualMenu
public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76OneUnaryRows

/-!
# Numeric rows for selective unary powers in the virtual mixed language

The first `base` labels are the original right language. The next
label is the temporary actual ternary `f`; four subsequent labels are
normalized projective unary rows. Only those four labels are changed.
Each source unary row retains its old scope occurrence as the first
named original unary copy and appends at most three extra singleton
rows on the same source variable.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Problem.CSP

/-- Number of copies of the one original projective unary attached
to a temporary virtual menu row. Every original `F` row and `f` row
has count zero. -/
def caiFuCor76MixedPowerCount (base label : ℕ) : ℕ :=
  if base < label then
    caiFuCor76PowerCountOfLabel (label - base)
  else 0

/-- Truncated subtraction already sends every original label to zero,
so the branch can be erased in the costed label printer. -/
theorem caiFuCor76MixedPowerCount_eq_sub
    (base label : ℕ) :
    caiFuCor76MixedPowerCount base label =
      caiFuCor76PowerCountOfLabel (label - base) := by
  by_cases h : base < label
  · simp [caiFuCor76MixedPowerCount, h]
  · have hsub : label - base = 0 := Nat.sub_eq_zero_of_le (Nat.not_lt.mp h)
    simp [caiFuCor76MixedPowerCount, h, hsub,
      caiFuCor76PowerCountOfLabel]

/-- Original right labels receive no unary power copies. -/
@[simp] theorem caiFuCor76MixedPowerCount_original
    (base label : ℕ) (hlabel : label ≤ base) :
    caiFuCor76MixedPowerCount base label = 0 := by
  simp [caiFuCor76MixedPowerCount, Nat.not_lt.mpr hlabel]

/-- The mixed power count of a menu label is the power count of the menu choice. -/
@[simp] theorem caiFuCor76MixedPowerCount_menu
    (base : ℕ) (choice : Fin 4) :
    caiFuCor76MixedPowerCount base (base + choice.val + 1) =
      caiFuCor76PowerCount choice := by
  have hlt : base < base + choice.val + 1 := by omega
  have hsub : base + choice.val + 1 - base = choice.val + 1 := by omega
  simp [caiFuCor76MixedPowerCount, hlt, hsub,
    caiFuCor76PowerCountOfLabel_succ]

/-- An old virtual unary scope occurrence becomes the first copy
of the original named unary. All ordinary and `f` rows keep their
literal numeric labels and scopes. -/
def caiFuCor76MixedPowerOldRow
    (base namedUnaryLabel : ℕ) (row : RawConstraint) : RawConstraint :=
  if base < row.label then
    { row with label := namedUnaryLabel }
  else row

/-- Extra physical copies after the old unary occurrence supplies
the first named factor. Invalid or non-menu source labels contribute
no new row. -/
def caiFuCor76MixedPowerExtraRows
    (base namedUnaryLabel : ℕ) (row : RawConstraint) :
    List RawConstraint :=
  List.replicate
    (caiFuCor76MixedPowerCount base row.label - 1)
    { label := namedUnaryLabel, scope := row.scope }

/-- Source-paid scalar exponent of all named-unary occurrences
created from virtual normalized menu rows. -/
def caiFuCor76MixedPowerTotal
    (base : ℕ) (code : RawInstance) : ℕ :=
  (code.constraints.map fun row =>
    caiFuCor76MixedPowerCount base row.label).sum

/-- Preserve original rows and append only the additional fixed
named-unary leaves in the original virtual row order. -/
def caiFuCor76MixedVirtualPowerRewrite
    (base namedUnaryLabel : ℕ) (code : RawInstance) : RawInstance where
  variableCount := code.variableCount
  constraints :=
    code.constraints.map
      (caiFuCor76MixedPowerOldRow base namedUnaryLabel) ++
    code.constraints.flatMap
      (caiFuCor76MixedPowerExtraRows base namedUnaryLabel)

/-- The mixed virtual power rewrite keeps the number of variables. -/
@[simp] theorem caiFuCor76MixedVirtualPowerRewrite_variableCount
    (base namedUnaryLabel : ℕ) (code : RawInstance) :
    (caiFuCor76MixedVirtualPowerRewrite base namedUnaryLabel code
      ).variableCount = code.variableCount := rfl

/-- Rewriting an old row keeps its scope. -/
@[simp] theorem caiFuCor76MixedPowerOldRow_scope
    (base namedUnaryLabel : ℕ) (row : RawConstraint) :
    (caiFuCor76MixedPowerOldRow base namedUnaryLabel row).scope =
      row.scope := by
  unfold caiFuCor76MixedPowerOldRow
  split_ifs <;> rfl

/-- A row with label at most the base count produces no extra rows. -/
@[simp] theorem caiFuCor76MixedPowerExtraRows_nil_of_le
    (base namedUnaryLabel : ℕ) (row : RawConstraint)
    (hrow : row.label ≤ base) :
    caiFuCor76MixedPowerExtraRows base namedUnaryLabel row = [] := by
  simp [caiFuCor76MixedPowerExtraRows,
    caiFuCor76MixedPowerCount_original base row.label hrow]

/-- Even malformed numeric inputs append no more than three extra
rows per original row. Valid inputs use only the four menu labels. -/
theorem caiFuCor76MixedPowerExtraRows_length_le_three
    (base namedUnaryLabel : ℕ) (row : RawConstraint) :
    (caiFuCor76MixedPowerExtraRows base namedUnaryLabel row).length ≤
      3 := by
  simp [caiFuCor76MixedPowerExtraRows,
    caiFuCor76MixedPowerCount]
  split_ifs
  · unfold caiFuCor76PowerCountOfLabel
    split <;> omega
  · omega

end SymPlGH.Bridge
