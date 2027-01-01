module

public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedSelectedPhysicalNumeric
public import SymPlGH.Complexity.Structured.FramedListFilter

/-!
# Source-paid selective exceptional numeric rows

The machine scans the original framed constraint list twice: once to
retain positions and relabel exceptional rows, and once to filter the
exceptional rows and append their three singleton unary scopes.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_booleanCSPCaiFuMixedSelectedRawRowsProgram := natBitEncoding
abbrev LN_booleanCSPCaiFuMixedSelectedRawRowsProgram := listBitEncoding N_booleanCSPCaiFuMixedSelectedRawRowsProgram
abbrev C_booleanCSPCaiFuMixedSelectedRawRowsProgram := RawConstraint.bitEncoding
abbrev BooleanCSPCaiFuMixedSelectedRawRowsProgram.LC := listBitEncoding C_booleanCSPCaiFuMixedSelectedRawRowsProgram
open BooleanCSPCaiFuMixedSelectedRawRowsProgram
abbrev BooleanCSPCaiFuMixedSelectedRawRowsProgram.Raw := RawInstance.complexityBitEncoding

noncomputable def caiFuMixedSelectedRowFromFieldsProgram :
    Program (ℕ × List ℕ) RawConstraint
      (prodBitEncoding N_booleanCSPCaiFuMixedSelectedRawRowsProgram LN_booleanCSPCaiFuMixedSelectedRawRowsProgram) C_booleanCSPCaiFuMixedSelectedRawRowsProgram := by
  have hpoly : PolytimeComputable (prodBitEncoding N_booleanCSPCaiFuMixedSelectedRawRowsProgram LN_booleanCSPCaiFuMixedSelectedRawRowsProgram) C_booleanCSPCaiFuMixedSelectedRawRowsProgram
      RawConstraint.deserialise := by
    apply PolytimeComputable.transport_encoding
      (inputMap := id)
      (function := RawConstraint.deserialise)
      (raw := (Program.identity (prodBitEncoding N_booleanCSPCaiFuMixedSelectedRawRowsProgram LN_booleanCSPCaiFuMixedSelectedRawRowsProgram)).polytime)
    · intro _; rfl
    · intro _; rfl
  exact Program.ofPolytime _ _ RawConstraint.deserialise hpoly

noncomputable def caiFuMixedSelectedLabelledRowProgram
    (label : ℕ) (scope : Program RawConstraint (List ℕ) C_booleanCSPCaiFuMixedSelectedRawRowsProgram LN_booleanCSPCaiFuMixedSelectedRawRowsProgram) :
    Program RawConstraint RawConstraint C_booleanCSPCaiFuMixedSelectedRawRowsProgram C_booleanCSPCaiFuMixedSelectedRawRowsProgram :=
  caiFuMixedSelectedRowFromFieldsProgram.comp
    ((constant C_booleanCSPCaiFuMixedSelectedRawRowsProgram N_booleanCSPCaiFuMixedSelectedRawRowsProgram label).fanout scope)

noncomputable def caiFuMixedSelectedPortScopeProgram
    (port : Fin 3) : Program RawConstraint (List ℕ) C_booleanCSPCaiFuMixedSelectedRawRowsProgram LN_booleanCSPCaiFuMixedSelectedRawRowsProgram := by
  let suffix := (dropVariableFramedList N_booleanCSPCaiFuMixedSelectedRawRowsProgram).comp
    ((constant C_booleanCSPCaiFuMixedSelectedRawRowsProgram N_booleanCSPCaiFuMixedSelectedRawRowsProgram port.val).fanout RawConstraint.scopeProgram)
  exact (takeFramedList N_booleanCSPCaiFuMixedSelectedRawRowsProgram).comp
    ((constant C_booleanCSPCaiFuMixedSelectedRawRowsProgram N_booleanCSPCaiFuMixedSelectedRawRowsProgram 1).fanout suffix)

@[simp] theorem caiFuMixedSelectedPortScopeProgram_run
    (port : Fin 3) (item : RawConstraint) :
    (caiFuMixedSelectedPortScopeProgram port).run item =
      (item.scope.drop port.val).take 1 := by
  simp [caiFuMixedSelectedPortScopeProgram]

/-- Costed three-row singleton block at one selected ternary. -/
noncomputable def caiFuMixedSelectedUnaryBlockProgram
    (unaryLabels : Fin 3 → ℕ) :
    Program RawConstraint (List RawConstraint) C_booleanCSPCaiFuMixedSelectedRawRowsProgram LC := by
  let row0 := caiFuMixedSelectedLabelledRowProgram
    (unaryLabels 0) (caiFuMixedSelectedPortScopeProgram 0)
  let row1 := caiFuMixedSelectedLabelledRowProgram
    (unaryLabels 1) (caiFuMixedSelectedPortScopeProgram 1)
  let row2 := caiFuMixedSelectedLabelledRowProgram
    (unaryLabels 2) (caiFuMixedSelectedPortScopeProgram 2)
  let single0 := (singletonFramedList C_booleanCSPCaiFuMixedSelectedRawRowsProgram).comp row0
  let single1 := (singletonFramedList C_booleanCSPCaiFuMixedSelectedRawRowsProgram).comp row1
  let single2 := (singletonFramedList C_booleanCSPCaiFuMixedSelectedRawRowsProgram).comp row2
  let pair01 := (appendFramedList C_booleanCSPCaiFuMixedSelectedRawRowsProgram).comp (single0.fanout single1)
  exact ((appendFramedList C_booleanCSPCaiFuMixedSelectedRawRowsProgram).comp (pair01.fanout single2)).transport
    (caiFuMixedSelectedUnaryBlock unaryLabels) (by
      intro item
      simp [pair01, single0, single1, single2,
        row0, row1, row2,
        caiFuMixedSelectedUnaryBlock,
        caiFuMixedSelectedLabelledRowProgram,
        caiFuMixedSelectedRowFromFieldsProgram,
        RawConstraint.deserialise,
        caiFuMixedSelectedPortScopeProgram_run])

/-- The unary block program computes the selected unary block of a constraint. -/
@[simp] theorem caiFuMixedSelectedUnaryBlockProgram_run
    (unaryLabels : Fin 3 → ℕ) (item : RawConstraint) :
    (caiFuMixedSelectedUnaryBlockProgram unaryLabels).run item =
      caiFuMixedSelectedUnaryBlock unaryLabels item := rfl

/-- Retain the original row position and scope while changing only
the exceptional label. -/
noncomputable def caiFuMixedSelectedOldRowProgram
    (exceptionalLabel replacementLabel : ℕ) :
    Program RawConstraint RawConstraint C_booleanCSPCaiFuMixedSelectedRawRowsProgram C_booleanCSPCaiFuMixedSelectedRawRowsProgram := by
  let selected := equal.comp
    (RawConstraint.labelProgram.fanout
      (constant C_booleanCSPCaiFuMixedSelectedRawRowsProgram N_booleanCSPCaiFuMixedSelectedRawRowsProgram exceptionalLabel))
  let newLabel := (selectByBool N_booleanCSPCaiFuMixedSelectedRawRowsProgram).comp
    (selected.fanout
      ((constant C_booleanCSPCaiFuMixedSelectedRawRowsProgram N_booleanCSPCaiFuMixedSelectedRawRowsProgram replacementLabel).fanout
        RawConstraint.labelProgram))
  exact caiFuMixedSelectedRowFromFieldsProgram.comp
    (newLabel.fanout RawConstraint.scopeProgram)

/-- The old row program relabels an exceptional constraint by the replacement label and keeps the
    others. -/
@[simp] theorem caiFuMixedSelectedOldRowProgram_run
    (exceptionalLabel replacementLabel : ℕ)
    (item : RawConstraint) :
    (caiFuMixedSelectedOldRowProgram exceptionalLabel
      replacementLabel).run item =
      if item.label = exceptionalLabel then
        { item with label := replacementLabel }
      else item := by
  simp [caiFuMixedSelectedOldRowProgram,
    caiFuMixedSelectedRowFromFieldsProgram,
    RawConstraint.deserialise]
  split_ifs <;> rfl

/-- The complete fixed-label numeric rewrite is one standard TM2. -/
noncomputable def caiFuMixedSelectedRawRewriteProgram
    (exceptionalLabel replacementLabel : ℕ)
    (unaryLabels : Fin 3 → ℕ) :
    Program RawInstance RawInstance Raw Raw := by
  let sourceRows := RawInstance.constraintsFrameProgram
  let selected := equal.comp
    (RawConstraint.labelProgram.fanout
      (constant C_booleanCSPCaiFuMixedSelectedRawRowsProgram N_booleanCSPCaiFuMixedSelectedRawRowsProgram exceptionalLabel))
  let oldRows := (mapFramedList
    (caiFuMixedSelectedOldRowProgram
      exceptionalLabel replacementLabel)).comp sourceRows
  let selectedRows := (filterFramedList selected).comp sourceRows
  let newRows := (flattenFramedList C_booleanCSPCaiFuMixedSelectedRawRowsProgram).comp
    ((mapFramedList
      (caiFuMixedSelectedUnaryBlockProgram unaryLabels)).comp
        selectedRows)
  let rows := (appendFramedList C_booleanCSPCaiFuMixedSelectedRawRowsProgram).comp
    (oldRows.fanout newRows)
  let fields := RawInstance.variableCountUnaryProgram.fanout rows
  have hpoly : PolytimeComputable
      (prodBitEncoding unaryNatBitEncoding LC) Raw
      RawInstance.deserialise := by
    apply PolytimeComputable.transport_encoding
      (inputMap := id)
      (function := RawInstance.deserialise)
      (raw := (Program.identity
        (prodBitEncoding unaryNatBitEncoding LC)).polytime)
    · intro _; rfl
    · intro _; rfl
  exact (Program.ofPolytime _ _ RawInstance.deserialise hpoly).comp
    fields

/-- The selected raw rewrite program computes the selected raw rewrite. -/
@[simp] theorem caiFuMixedSelectedRawRewriteProgram_run
    (exceptionalLabel replacementLabel : ℕ)
    (unaryLabels : Fin 3 → ℕ) (code : RawInstance) :
    (caiFuMixedSelectedRawRewriteProgram exceptionalLabel
      replacementLabel unaryLabels).run code =
      caiFuMixedSelectedRawRewrite exceptionalLabel
        replacementLabel unaryLabels code := by
  apply RawInstance.ext
  · simp [caiFuMixedSelectedRawRewriteProgram,
      caiFuMixedSelectedRawRewrite, RawInstance.deserialise]
  · simp [caiFuMixedSelectedRawRewriteProgram,
      caiFuMixedSelectedRawRewrite,
      RawInstance.deserialise]
    have hpred :
        (equal.comp (RawConstraint.labelProgram.fanout
          (constant C_booleanCSPCaiFuMixedSelectedRawRowsProgram N_booleanCSPCaiFuMixedSelectedRawRowsProgram exceptionalLabel))).run =
        fun item : RawConstraint => decide (item.label = exceptionalLabel) := by
      funext item
      simp
    rw [hpred]
    have hold : code.constraints.map
        (caiFuMixedSelectedOldRowProgram exceptionalLabel
          replacementLabel).run =
        code.constraints.map (fun item =>
          if item.label = exceptionalLabel then
            { item with label := replacementLabel }
          else item) := by
      apply List.map_congr_left
      intro item _
      exact caiFuMixedSelectedOldRowProgram_run
        exceptionalLabel replacementLabel item
    rw [hold]
    have hnew (items : List RawConstraint) :
        (items.map
          (caiFuMixedSelectedUnaryBlockProgram unaryLabels).run).flatten =
        items.flatMap (caiFuMixedSelectedUnaryBlock unaryLabels) := by
      induction items with
      | nil => rfl
      | cons item rest ih =>
          simp [caiFuMixedSelectedUnaryBlockProgram_run, ih]
    exact congrArg _ (hnew _)

end SymPlGH.Bridge
