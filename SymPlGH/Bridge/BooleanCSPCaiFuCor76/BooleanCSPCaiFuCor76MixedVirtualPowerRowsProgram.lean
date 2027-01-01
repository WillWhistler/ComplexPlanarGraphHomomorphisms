module

public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76MixedVirtualPowerRows
public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76OneUnaryRowsProgram

/-!
# Costed selective virtual-unary power printer

The original right language and temporary ternary are copied at their
old row positions. Four temporary unary labels are replaced by one
named original unary and at most three further copies. All arithmetic
on labels is binary TM2 arithmetic, including the fixed base offset.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_booleanCSPCaiFuCor76MixedVirtualPowerRowsProgram := natBitEncoding
abbrev LN_booleanCSPCaiFuCor76MixedVirtualPowerRowsProgram := listBitEncoding N_booleanCSPCaiFuCor76MixedVirtualPowerRowsProgram
abbrev C_booleanCSPCaiFuCor76MixedVirtualPowerRowsProgram := RawConstraint.bitEncoding
abbrev BooleanCSPCaiFuCor76MixedVirtualPowerRowsProgram.LC := listBitEncoding C_booleanCSPCaiFuCor76MixedVirtualPowerRowsProgram
open BooleanCSPCaiFuCor76MixedVirtualPowerRowsProgram
abbrev BooleanCSPCaiFuCor76MixedVirtualPowerRowsProgram.Raw := RawInstance.complexityBitEncoding

noncomputable def caiFuCor76MixedPowerRowFromFieldsProgram :
    Program (ℕ × List ℕ) RawConstraint
      (prodBitEncoding N_booleanCSPCaiFuCor76MixedVirtualPowerRowsProgram LN_booleanCSPCaiFuCor76MixedVirtualPowerRowsProgram) C_booleanCSPCaiFuCor76MixedVirtualPowerRowsProgram := by
  have hpoly : PolytimeComputable (prodBitEncoding N_booleanCSPCaiFuCor76MixedVirtualPowerRowsProgram LN_booleanCSPCaiFuCor76MixedVirtualPowerRowsProgram) C_booleanCSPCaiFuCor76MixedVirtualPowerRowsProgram
      RawConstraint.deserialise := by
    apply PolytimeComputable.transport_encoding
      (inputMap := id)
      (function := RawConstraint.deserialise)
      (raw := (Program.identity (prodBitEncoding N_booleanCSPCaiFuCor76MixedVirtualPowerRowsProgram LN_booleanCSPCaiFuCor76MixedVirtualPowerRowsProgram)).polytime)
    · intro _; rfl
    · intro _; rfl
  exact Program.ofPolytime _ _ RawConstraint.deserialise hpoly

/-- A fixed-base subtraction followed by the four-entry power table. -/
noncomputable def caiFuCor76MixedPowerCountProgram (base : ℕ) :
    Program ℕ ℕ N_booleanCSPCaiFuCor76MixedVirtualPowerRowsProgram N_booleanCSPCaiFuCor76MixedVirtualPowerRowsProgram :=
  caiFuCor76PowerCountProgram.comp
    (subtract.comp
      ((Program.identity N_booleanCSPCaiFuCor76MixedVirtualPowerRowsProgram).fanout (constant N_booleanCSPCaiFuCor76MixedVirtualPowerRowsProgram N_booleanCSPCaiFuCor76MixedVirtualPowerRowsProgram base)))

/-- The power count program computes the power count of a label. -/
@[simp] theorem caiFuCor76MixedPowerCountProgram_run
    (base label : ℕ) :
    (caiFuCor76MixedPowerCountProgram base).run label =
      caiFuCor76MixedPowerCount base label := by
  simp [caiFuCor76MixedPowerCountProgram,
    caiFuCor76MixedPowerCount_eq_sub]

/-- The polynomial-time program sending `label` to `caiFuCor76MixedPowerCount base label - 1`. -/
noncomputable def caiFuCor76MixedPowerExtraCountProgram (base : ℕ) :
    Program ℕ ℕ N_booleanCSPCaiFuCor76MixedVirtualPowerRowsProgram N_booleanCSPCaiFuCor76MixedVirtualPowerRowsProgram :=
  caiFuCor76PowerExtraCountProgram.comp
    (subtract.comp
      ((Program.identity N_booleanCSPCaiFuCor76MixedVirtualPowerRowsProgram).fanout (constant N_booleanCSPCaiFuCor76MixedVirtualPowerRowsProgram N_booleanCSPCaiFuCor76MixedVirtualPowerRowsProgram base)))

/-- The extra count program computes the power count of a label minus one. -/
@[simp] theorem caiFuCor76MixedPowerExtraCountProgram_run
    (base label : ℕ) :
    (caiFuCor76MixedPowerExtraCountProgram base).run label =
      caiFuCor76MixedPowerCount base label - 1 := by
  simp [caiFuCor76MixedPowerExtraCountProgram,
    caiFuCor76MixedPowerCount_eq_sub]

/-- Relabel a virtual unary exactly when its label exceeds the
fixed offset. The old scope and old row position are preserved. -/
noncomputable def caiFuCor76MixedPowerOldRowProgram
    (base namedUnaryLabel : ℕ) :
    Program RawConstraint RawConstraint C_booleanCSPCaiFuCor76MixedVirtualPowerRowsProgram C_booleanCSPCaiFuCor76MixedVirtualPowerRowsProgram := by
  let isVirtual := lessThan.comp
    ((constant C_booleanCSPCaiFuCor76MixedVirtualPowerRowsProgram N_booleanCSPCaiFuCor76MixedVirtualPowerRowsProgram base).fanout RawConstraint.labelProgram)
  let newLabel := (selectByBool N_booleanCSPCaiFuCor76MixedVirtualPowerRowsProgram).comp
    (isVirtual.fanout
      ((constant C_booleanCSPCaiFuCor76MixedVirtualPowerRowsProgram N_booleanCSPCaiFuCor76MixedVirtualPowerRowsProgram namedUnaryLabel).fanout
        RawConstraint.labelProgram))
  exact caiFuCor76MixedPowerRowFromFieldsProgram.comp
    (newLabel.fanout RawConstraint.scopeProgram)

/-- The old row program computes the rewritten old row. -/
@[simp] theorem caiFuCor76MixedPowerOldRowProgram_run
    (base namedUnaryLabel : ℕ) (row : RawConstraint) :
    (caiFuCor76MixedPowerOldRowProgram base namedUnaryLabel).run row =
      caiFuCor76MixedPowerOldRow base namedUnaryLabel row := by
  simp [caiFuCor76MixedPowerOldRowProgram,
    caiFuCor76MixedPowerOldRow,
    caiFuCor76MixedPowerRowFromFieldsProgram,
    RawConstraint.deserialise]
  split_ifs <;> rfl

/-- Print at most three further named-unary rows on the same scope. -/
noncomputable def caiFuCor76MixedPowerExtraRowsProgram
    (base namedUnaryLabel : ℕ) :
    Program RawConstraint (List RawConstraint) C_booleanCSPCaiFuCor76MixedVirtualPowerRowsProgram LC := by
  let extraCount := (caiFuCor76MixedPowerExtraCountProgram base).comp
    RawConstraint.labelProgram
  let unary := caiFuCor76MixedPowerRowFromFieldsProgram.comp
    ((constant C_booleanCSPCaiFuCor76MixedVirtualPowerRowsProgram N_booleanCSPCaiFuCor76MixedVirtualPowerRowsProgram namedUnaryLabel).fanout RawConstraint.scopeProgram)
  exact (boundedReplicateValue C_booleanCSPCaiFuCor76MixedVirtualPowerRowsProgram).comp
    (unary.fanout (extraCount.fanout (constant C_booleanCSPCaiFuCor76MixedVirtualPowerRowsProgram unaryNatBitEncoding 3)))

/-- The extra rows program computes the extra rows of a row. -/
@[simp] theorem caiFuCor76MixedPowerExtraRowsProgram_run
    (base namedUnaryLabel : ℕ) (row : RawConstraint) :
    (caiFuCor76MixedPowerExtraRowsProgram base namedUnaryLabel).run row =
      caiFuCor76MixedPowerExtraRows base namedUnaryLabel row := by
  simp only [caiFuCor76MixedPowerExtraRowsProgram,
    Program.comp_run, Program.fanout_run,
    RawConstraint.labelProgram_run, RawConstraint.scopeProgram_run,
    constant_run, boundedReplicateValue_run,
    caiFuCor76MixedPowerExtraCountProgram_run]
  change List.replicate
    (min (caiFuCor76MixedPowerCount base row.label - 1) 3)
      { label := namedUnaryLabel, scope := row.scope } =
        caiFuCor76MixedPowerExtraRows base namedUnaryLabel row
  rw [min_eq_left (by
    simpa only [caiFuCor76MixedPowerExtraRows,
      List.length_replicate] using
        caiFuCor76MixedPowerExtraRows_length_le_three
          base namedUnaryLabel row)]
  rfl

/-- A single standard-TM2 scan rewrites old rows and appends the
bounded repeated unary leaves. -/
noncomputable def caiFuCor76MixedVirtualPowerRewriteProgram
    (base namedUnaryLabel : ℕ) :
    Program RawInstance RawInstance Raw Raw := by
  let sourceRows := RawInstance.constraintsFrameProgram
  let oldRows := (mapFramedList
    (caiFuCor76MixedPowerOldRowProgram base namedUnaryLabel)).comp
      sourceRows
  let newRows := (flattenFramedList C_booleanCSPCaiFuCor76MixedVirtualPowerRowsProgram).comp
    ((mapFramedList
      (caiFuCor76MixedPowerExtraRowsProgram base namedUnaryLabel)).comp
        sourceRows)
  let rows := (appendFramedList C_booleanCSPCaiFuCor76MixedVirtualPowerRowsProgram).comp (oldRows.fanout newRows)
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

/-- The mixed virtual power rewrite program computes the mixed virtual power rewrite. -/
@[simp] theorem caiFuCor76MixedVirtualPowerRewriteProgram_run
    (base namedUnaryLabel : ℕ) (code : RawInstance) :
    (caiFuCor76MixedVirtualPowerRewriteProgram base
      namedUnaryLabel).run code =
      caiFuCor76MixedVirtualPowerRewrite base namedUnaryLabel code := by
  apply RawInstance.ext
  · simp [caiFuCor76MixedVirtualPowerRewriteProgram,
      caiFuCor76MixedVirtualPowerRewrite, RawInstance.deserialise]
  · simp [caiFuCor76MixedVirtualPowerRewriteProgram,
      caiFuCor76MixedVirtualPowerRewrite]
    change
      code.constraints.map
          (caiFuCor76MixedPowerOldRowProgram base namedUnaryLabel).run ++
        (code.constraints.map
          (caiFuCor76MixedPowerExtraRowsProgram base namedUnaryLabel).run).flatten =
      code.constraints.map
          (caiFuCor76MixedPowerOldRow base namedUnaryLabel) ++
        code.constraints.flatMap
          (caiFuCor76MixedPowerExtraRows base namedUnaryLabel)
    congr 1
    · apply List.map_congr_left
      intro row _
      exact caiFuCor76MixedPowerOldRowProgram_run
        base namedUnaryLabel row
    · congr 1
      apply List.map_congr_left
      intro row _
      exact caiFuCor76MixedPowerExtraRowsProgram_run
        base namedUnaryLabel row

/-- The answer-correction exponent is computed from only the public
source label row, with no oracle work. -/
noncomputable def caiFuCor76MixedPowerTotalProgram (base : ℕ) :
    Program RawInstance ℕ Raw N_booleanCSPCaiFuCor76MixedVirtualPowerRowsProgram :=
  naturalListSum.comp
    ((mapFramedList (caiFuCor76MixedPowerCountProgram base)).comp
      RawInstance.constraintLabelRowProgram)

/-- The total program computes the total power of a code. -/
@[simp] theorem caiFuCor76MixedPowerTotalProgram_run
    (base : ℕ) (code : RawInstance) :
    (caiFuCor76MixedPowerTotalProgram base).run code =
      caiFuCor76MixedPowerTotal base code := by
  simp [caiFuCor76MixedPowerTotalProgram,
    caiFuCor76MixedPowerTotal, List.map_map, Function.comp_def]

end SymPlGH.Bridge
