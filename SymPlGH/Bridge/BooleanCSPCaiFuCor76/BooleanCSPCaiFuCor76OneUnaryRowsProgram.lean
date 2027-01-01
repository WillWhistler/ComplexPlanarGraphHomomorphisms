module

public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76OneUnaryRows
public import SymPlGH.Problem.Nonplanar.NonplanarCSPPowerEncoding
public import SymPlGH.Complexity.Structured.FramedListRepeat
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.NaturalListSum
public import SymPlGH.Problem.Nonplanar.NonplanarCSPTablewiseScaleProgram

/-!
# Source-paid printer for one named fourth-root unary

The four normalized unary labels are rewritten with the original unary
label. A fixed finite label dispatch supplies at most three new copies
per source row, so the ordinary bounded framed-list machine prints all
new rows in polynomial time.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_booleanCSPCaiFuCor76OneUnaryRowsProgram := natBitEncoding
abbrev BooleanCSPCaiFuCor76OneUnaryRowsProgram.LN := listBitEncoding N_booleanCSPCaiFuCor76OneUnaryRowsProgram
open BooleanCSPCaiFuCor76OneUnaryRowsProgram
abbrev C_booleanCSPCaiFuCor76OneUnaryRowsProgram := RawConstraint.bitEncoding
abbrev BooleanCSPCaiFuCor76OneUnaryRowsProgram.LC := listBitEncoding C_booleanCSPCaiFuCor76OneUnaryRowsProgram
abbrev BooleanCSPCaiFuCor76OneUnaryRowsProgram.Raw := RawInstance.complexityBitEncoding

/-- Fixed binary-label lookup, implemented by a finite chain of
standard-TM2 equality tests. -/
noncomputable def caiFuCor76NatLabelLookupProgram
    (pairs : List (ℕ × ℕ)) (default : ℕ) :
    Program ℕ ℕ N_booleanCSPCaiFuCor76OneUnaryRowsProgram N_booleanCSPCaiFuCor76OneUnaryRowsProgram :=
  match pairs with
  | [] => constant N_booleanCSPCaiFuCor76OneUnaryRowsProgram N_booleanCSPCaiFuCor76OneUnaryRowsProgram default
  | (key, value) :: tail =>
      (selectByBool N_booleanCSPCaiFuCor76OneUnaryRowsProgram).comp
        ((equal.comp
          ((Program.identity N_booleanCSPCaiFuCor76OneUnaryRowsProgram).fanout (constant N_booleanCSPCaiFuCor76OneUnaryRowsProgram N_booleanCSPCaiFuCor76OneUnaryRowsProgram key))).fanout
          ((constant N_booleanCSPCaiFuCor76OneUnaryRowsProgram N_booleanCSPCaiFuCor76OneUnaryRowsProgram value).fanout
            (caiFuCor76NatLabelLookupProgram tail default)))

/-- The label lookup program looks the label up in the list of pairs, with a default. -/
@[simp] theorem caiFuCor76NatLabelLookupProgram_run
    (pairs : List (ℕ × ℕ)) (default label : ℕ) :
    (caiFuCor76NatLabelLookupProgram pairs default).run label =
      lookupPairs pairs default label := by
  induction pairs with
  | nil => simp [caiFuCor76NatLabelLookupProgram, lookupPairs]
  | cons pair tail ih =>
      rcases pair with ⟨key, value⟩
      simp [caiFuCor76NatLabelLookupProgram, lookupPairs, ih]

/-- Number of extra copies, with zero for malformed labels. -/
noncomputable def caiFuCor76PowerExtraCountProgram :
    Program ℕ ℕ N_booleanCSPCaiFuCor76OneUnaryRowsProgram N_booleanCSPCaiFuCor76OneUnaryRowsProgram :=
  caiFuCor76NatLabelLookupProgram
    [(1, 3), (2, 1), (3, 0), (4, 2)] 0

/-- The extra count program computes the power count of a label minus one. -/
@[simp] theorem caiFuCor76PowerExtraCountProgram_run
    (label : ℕ) :
    caiFuCor76PowerExtraCountProgram.run label =
      caiFuCor76PowerCountOfLabel label - 1 := by
  by_cases h1 : label = 1 <;>
    by_cases h2 : label = 2 <;>
    by_cases h3 : label = 3 <;>
    by_cases h4 : label = 4 <;>
    simp [h1, h2, h3, h4, caiFuCor76PowerCountOfLabel,
      caiFuCor76PowerExtraCountProgram,
      caiFuCor76NatLabelLookupProgram_run, lookupPairs]

private theorem caiFuCor76PowerExtraCount_le_three (label : ℕ) :
    caiFuCor76PowerCountOfLabel label - 1 ≤ 3 := by
  unfold caiFuCor76PowerCountOfLabel
  split <;> omega

/-- Reinterpret the pair of numeric label and scope fields as a raw
constraint. This preserves their physical byte encoding. -/
noncomputable def caiFuCor76PowerRowFromFieldsProgram :
    Program (ℕ × List ℕ) RawConstraint
      (prodBitEncoding N_booleanCSPCaiFuCor76OneUnaryRowsProgram LN) C_booleanCSPCaiFuCor76OneUnaryRowsProgram := by
  have hpoly : PolytimeComputable (prodBitEncoding N_booleanCSPCaiFuCor76OneUnaryRowsProgram LN) C_booleanCSPCaiFuCor76OneUnaryRowsProgram
      RawConstraint.deserialise := by
    apply PolytimeComputable.transport_encoding
      (inputMap := id)
      (function := RawConstraint.deserialise)
      (raw := (Program.identity (prodBitEncoding N_booleanCSPCaiFuCor76OneUnaryRowsProgram LN)).polytime)
    · intro _; rfl
    · intro _; rfl
  exact Program.ofPolytime _ _ RawConstraint.deserialise hpoly

/-- Preserve the old source row position while switching a unary
label to the sole original named unary label. -/
noncomputable def caiFuCor76PowerOldRowProgram :
    Program RawConstraint RawConstraint C_booleanCSPCaiFuCor76OneUnaryRowsProgram C_booleanCSPCaiFuCor76OneUnaryRowsProgram := by
  let isTernary := equal.comp
    (RawConstraint.labelProgram.fanout (constant C_booleanCSPCaiFuCor76OneUnaryRowsProgram N_booleanCSPCaiFuCor76OneUnaryRowsProgram 0))
  let newLabel := (selectByBool N_booleanCSPCaiFuCor76OneUnaryRowsProgram).comp
    (isTernary.fanout ((constant C_booleanCSPCaiFuCor76OneUnaryRowsProgram N_booleanCSPCaiFuCor76OneUnaryRowsProgram 0).fanout (constant C_booleanCSPCaiFuCor76OneUnaryRowsProgram N_booleanCSPCaiFuCor76OneUnaryRowsProgram 1)))
  exact caiFuCor76PowerRowFromFieldsProgram.comp
    (newLabel.fanout RawConstraint.scopeProgram)

/-- The old row program computes the rewritten old row. -/
@[simp] theorem caiFuCor76PowerOldRowProgram_run
    (row : RawConstraint) :
    caiFuCor76PowerOldRowProgram.run row =
      caiFuCor76PowerOldRow row := by
  simp [caiFuCor76PowerOldRowProgram,
    caiFuCor76PowerOldRow,
    caiFuCor76PowerRowFromFieldsProgram,
    RawConstraint.deserialise]

/-- Print the bounded list of appended original-unary rows on the
same numeric variable as the old source unary occurrence. -/
noncomputable def caiFuCor76PowerExtraRowsProgram :
    Program RawConstraint (List RawConstraint) C_booleanCSPCaiFuCor76OneUnaryRowsProgram LC := by
  let extraCount := caiFuCor76PowerExtraCountProgram.comp
    RawConstraint.labelProgram
  let unary := caiFuCor76PowerRowFromFieldsProgram.comp
    ((constant C_booleanCSPCaiFuCor76OneUnaryRowsProgram N_booleanCSPCaiFuCor76OneUnaryRowsProgram 1).fanout RawConstraint.scopeProgram)
  exact (boundedReplicateValue C_booleanCSPCaiFuCor76OneUnaryRowsProgram).comp
    (unary.fanout (extraCount.fanout (constant C_booleanCSPCaiFuCor76OneUnaryRowsProgram unaryNatBitEncoding 3)))

/-- The extra rows program computes the extra rows of a row. -/
@[simp] theorem caiFuCor76PowerExtraRowsProgram_run
    (row : RawConstraint) :
    caiFuCor76PowerExtraRowsProgram.run row =
      caiFuCor76PowerExtraRows row := by
  simp only [caiFuCor76PowerExtraRowsProgram,
    Program.comp_run, Program.fanout_run,
    RawConstraint.labelProgram_run, RawConstraint.scopeProgram_run,
    constant_run, boundedReplicateValue_run,
    caiFuCor76PowerExtraCountProgram_run]
  change List.replicate
    (min (caiFuCor76PowerCountOfLabel row.label - 1) 3)
      { label := 1, scope := row.scope } =
    caiFuCor76PowerExtraRows row
  rw [min_eq_left (caiFuCor76PowerExtraCount_le_three row.label)]
  rfl

/-- The complete numeric source rewrite is a standard-TM2 program:
old rows retain their order, and bounded new unary rows follow. -/
noncomputable def caiFuCor76OneUnaryRawRewriteProgram :
    Program RawInstance RawInstance Raw Raw := by
  let sourceRows := RawInstance.constraintsFrameProgram
  let oldRows := (mapFramedList caiFuCor76PowerOldRowProgram).comp
    sourceRows
  let newRows := (flattenFramedList C_booleanCSPCaiFuCor76OneUnaryRowsProgram).comp
    ((mapFramedList caiFuCor76PowerExtraRowsProgram).comp sourceRows)
  let rows := (appendFramedList C_booleanCSPCaiFuCor76OneUnaryRowsProgram).comp (oldRows.fanout newRows)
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

/-- The one-unary raw rewrite program computes the one-unary raw rewrite. -/
@[simp] theorem caiFuCor76OneUnaryRawRewriteProgram_run
    (code : RawInstance) :
    caiFuCor76OneUnaryRawRewriteProgram.run code =
      caiFuCor76OneUnaryRawRewrite code := by
  apply RawInstance.ext
  · simp [caiFuCor76OneUnaryRawRewriteProgram,
      caiFuCor76OneUnaryRawRewrite, RawInstance.deserialise]
  · simp [caiFuCor76OneUnaryRawRewriteProgram,
      caiFuCor76OneUnaryRawRewrite]
    change
      code.constraints.map caiFuCor76PowerOldRowProgram.run ++
          (code.constraints.map
            caiFuCor76PowerExtraRowsProgram.run).flatten =
        code.constraints.map caiFuCor76PowerOldRow ++
          code.constraints.flatMap caiFuCor76PowerExtraRows
    congr 1
    · apply List.map_congr_left
      intro row _
      exact caiFuCor76PowerOldRowProgram_run row
    · congr 1
      apply List.map_congr_left
      intro row _
      exact caiFuCor76PowerExtraRowsProgram_run row

/-- The projective-scalar exponent is also computed from the public
source label row by a costed framed-list map and natural sum. -/
noncomputable def caiFuCor76PowerCountProgram :
    Program ℕ ℕ N_booleanCSPCaiFuCor76OneUnaryRowsProgram N_booleanCSPCaiFuCor76OneUnaryRowsProgram :=
  caiFuCor76NatLabelLookupProgram
    [(1, 4), (2, 2), (3, 1), (4, 3)] 0

/-- The power count program computes the power count of a label. -/
@[simp] theorem caiFuCor76PowerCountProgram_run (label : ℕ) :
    caiFuCor76PowerCountProgram.run label =
      caiFuCor76PowerCountOfLabel label := by
  by_cases h1 : label = 1 <;>
    by_cases h2 : label = 2 <;>
    by_cases h3 : label = 3 <;>
    by_cases h4 : label = 4 <;>
    simp [h1, h2, h3, h4, caiFuCor76PowerCountOfLabel,
      caiFuCor76PowerCountProgram,
      caiFuCor76NatLabelLookupProgram_run, lookupPairs]

/-- The polynomial-time program sending `code` to `caiFuCor76OneUnaryPowerTotal code`. -/
noncomputable def caiFuCor76OneUnaryPowerTotalProgram :
    Program RawInstance ℕ Raw N_booleanCSPCaiFuCor76OneUnaryRowsProgram :=
  naturalListSum.comp
    ((mapFramedList caiFuCor76PowerCountProgram).comp
      RawInstance.constraintLabelRowProgram)

/-- The total program computes the total power of a code. -/
@[simp] theorem caiFuCor76OneUnaryPowerTotalProgram_run
    (code : RawInstance) :
    caiFuCor76OneUnaryPowerTotalProgram.run code =
      caiFuCor76OneUnaryPowerTotal code := by
  simp [caiFuCor76OneUnaryPowerTotalProgram,
    caiFuCor76OneUnaryPowerTotal, List.map_map,
    Function.comp_def]

end SymPlGH.Bridge
