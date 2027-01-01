module

public import SymPlGH.Statement.DisjointUnionMachine
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.TM2.NatShift

/-!
# Costed official row label and first port lookup

Given a supplied shore and row index in a proof-free numeric code,
the machine extracts that row's palette label and first edge port.
Missing rows and empty port lists receive fixed zero defaults.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Statement
open SymPlGH.Complexity.Structured

abbrev NumericCodeRowLabelFirstPortProgram.N := natBitEncoding
open NumericCodeRowLabelFirstPortProgram
abbrev NumericCodeRowLabelFirstPortProgram.LN := listBitEncoding N
abbrev NumericCodeRowLabelFirstPortProgram.InputEncoding :=
  prodBitEncoding numericCodeBitEncoding N

/-- Total numeric label and first-edge lookup for a fixed shore. -/
noncomputable def numericCodeRowLabelFirstPortProgram
    (shore : Bool) :
    Program (NumericCode × ℕ) (ℕ × ℕ) InputEncoding
      (prodBitEncoding N N) := by
  let code : Program _ _ InputEncoding numericCodeBitEncoding :=
    projectFirst numericCodeBitEncoding N
  let index : Program _ _ InputEncoding N :=
    projectSecond numericCodeBitEncoding N
  let rows : Program _ _ InputEncoding
      (listBitEncoding numericRowBitEncoding) :=
    (numericSideProgram shore).comp code
  let row : Program _ _ InputEncoding numericRowBitEncoding :=
    (selectFramedListGetD numericRowBitEncoding (0, [])).comp
      (index.fanout rows)
  let label : Program _ _ InputEncoding N :=
    (projectFirst N LN).comp row
  let ports : Program _ _ InputEncoding LN :=
    (projectSecond N LN).comp row
  let zero : Program _ _ InputEncoding N :=
    constant InputEncoding N 0
  let first : Program _ _ InputEncoding N :=
    (selectFramedListGetD N 0).comp (zero.fanout ports)
  exact label.fanout first

/-- The program reads the label and first port of a row on the given shore. -/
@[simp] theorem numericCodeRowLabelFirstPortProgram_run
    (shore : Bool) (code : NumericCode) (index : ℕ) :
    (numericCodeRowLabelFirstPortProgram shore).run
        (code, index) =
      let rows := if shore then code.2.2 else code.2.1
      let row := rows.getD index (0, [])
      (row.1, row.2.getD 0 0) := by
  cases shore <;>
    simp [numericCodeRowLabelFirstPortProgram,
      numericSideProgram]

/-- Print the row label and the first port's numeric dart rank. The
shore is a fixed compiler parameter; left darts have even rank and
right darts have odd rank. -/
noncomputable def numericCodeRowLabelFirstDartProgram
    (shore : Bool) :
    Program (NumericCode × ℕ) (ℕ × ℕ) InputEncoding
      (prodBitEncoding N N) := by
  let row := numericCodeRowLabelFirstPortProgram shore
  let label : Program _ _ InputEncoding N :=
    (projectFirst N N).comp row
  let edge : Program _ _ InputEncoding N :=
    (projectSecond N N).comp row
  let dart : Program _ _ InputEncoding N :=
    if shore then
      twoMulAddOne.comp edge
    else
      SymPlGH.Complexity.TM2NatShift.doubleProgram.comp edge
  exact label.fanout dart

/-- The program reads the label and the dart `2p + s` of the first port `p` on shore `s`. -/
@[simp] theorem numericCodeRowLabelFirstDartProgram_run
    (shore : Bool) (code : NumericCode) (index : ℕ) :
    (numericCodeRowLabelFirstDartProgram shore).run
        (code, index) =
      let row := (numericCodeRowLabelFirstPortProgram shore).run
        (code, index)
      (row.1, 2 * row.2 + if shore then 1 else 0) := by
  cases shore <;>
    simp [numericCodeRowLabelFirstDartProgram,
      SymPlGH.Complexity.TM2NatShift.doubleProgram]

end SymPlGH.Source
