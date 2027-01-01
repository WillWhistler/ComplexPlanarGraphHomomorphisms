module

public import SymPlGH.Bridge.Presented.PresentedQuadraticFixedProductScopeMasks
public import SymPlGH.Statement.FieldQuadraticCoefficientWordProgram
public import SymPlGH.Statement.FieldInverseProgram
public import SymPlGH.Complexity.Structured.UnaryRange

/-!
# Costed local quadratic table pullback along a physical scope

The local unary phase of a global basis coordinate is the local
quadratic word evaluated on the 0/1 mask of *all* ports bearing that
coordinate. Thus two distinct local ports with the same global ID
contribute their strict-pair polarization to its unary phase. A
global polar cell is the local value at the sum of two such masks
divided by their individual values. The fixed exponent cap three
covers the coefficient two when the two requested global coordinates
coincide, including at a two-primary modulus.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_presentedQuadraticFixedProductScopePhaseTable := natBitEncoding
abbrev U_presentedQuadraticFixedProductScopePhaseTable := unaryNatBitEncoding
abbrev LN_presentedQuadraticFixedProductScopePhaseTable := listBitEncoding N_presentedQuadraticFixedProductScopePhaseTable
private abbrev NN := prodBitEncoding N_presentedQuadraticFixedProductScopePhaseTable N_presentedQuadraticFixedProductScopePhaseTable
noncomputable abbrev E_presentedQuadraticFixedProductScopePhaseTable {d : ℕ}
    (P : Presentation d) := P.bitEncoding
noncomputable abbrev EL_presentedQuadraticFixedProductScopePhaseTable {d : ℕ}
    (P : Presentation d) := listBitEncoding (E_presentedQuadraticFixedProductScopePhaseTable P)
noncomputable abbrev ELL_presentedQuadraticFixedProductScopePhaseTable {d : ℕ}
    (P : Presentation d) := listBitEncoding (EL_presentedQuadraticFixedProductScopePhaseTable P)
noncomputable abbrev PresentedQuadraticFixedProductScopePhaseTable.Table {d : ℕ}
    (P : Presentation d) := prodBitEncoding (EL_presentedQuadraticFixedProductScopePhaseTable P) (ELL_presentedQuadraticFixedProductScopePhaseTable P)
open PresentedQuadraticFixedProductScopePhaseTable
noncomputable abbrev Data_presentedQuadraticFixedProductScopePhaseTable {d : ℕ}
    (P : Presentation d) := prodBitEncoding LN_presentedQuadraticFixedProductScopePhaseTable (Table P)
noncomputable abbrev Source_presentedQuadraticFixedProductScopePhaseTable {d : ℕ}
    (P : Presentation d) := prodBitEncoding U_presentedQuadraticFixedProductScopePhaseTable (Data_presentedQuadraticFixedProductScopePhaseTable P)

/-- Physical scope, local generator phases and the complete local
polarization square. The source certifies their common local arity
and quadratic meaning; the program is total on malformed tables. -/
abbrev FixedProductScopePhaseData
    {d : ℕ} (P : Presentation d) :=
  List ℕ × (List P.K × List (List P.K))

/-- One pulled-back global unary phase. Every repeated port is
represented in the 0/1 coefficient mask, so its mutual cross phase
is included by the quadratic-word evaluator. -/
noncomputable def _root_.SymPlGH.Statement.Presentation.fixedProductScopeUnaryProgram
    {d : ℕ} (P : Presentation d) :
    Program (FixedProductScopePhaseData P × ℕ) P.K
      (prodBitEncoding (Data_presentedQuadraticFixedProductScopePhaseTable P) N_presentedQuadraticFixedProductScopePhaseTable) (E_presentedQuadraticFixedProductScopePhaseTable P) := by
  let data : Program _ (FixedProductScopePhaseData P) _
      (Data_presentedQuadraticFixedProductScopePhaseTable P) := projectFirst (Data_presentedQuadraticFixedProductScopePhaseTable P) N_presentedQuadraticFixedProductScopePhaseTable
  let target : Program _ ℕ _ N_presentedQuadraticFixedProductScopePhaseTable :=
    projectSecond (Data_presentedQuadraticFixedProductScopePhaseTable P) N_presentedQuadraticFixedProductScopePhaseTable
  let scope : Program _ (List ℕ) _ LN_presentedQuadraticFixedProductScopePhaseTable :=
    (projectFirst LN_presentedQuadraticFixedProductScopePhaseTable (Table P)).comp data
  let table : Program _ (List P.K × List (List P.K)) _
      (Table P) :=
    (projectSecond LN_presentedQuadraticFixedProductScopePhaseTable (Table P)).comp data
  let mask : Program _ (List ℕ) _ LN_presentedQuadraticFixedProductScopePhaseTable :=
    fixedProductScopeOneMaskProgram.comp
      (target.fanout scope)
  exact (P.fieldQuadraticCoefficientWordProgram 3).comp
    (mask.fanout table)

/-- The scope unary program computes the unary phase of a scope. -/
@[simp] theorem _root_.SymPlGH.Statement.Presentation.fixedProductScopeUnaryProgram_run
    {d : ℕ} (P : Presentation d)
    (data : FixedProductScopePhaseData P)
    (target : ℕ) :
    P.fixedProductScopeUnaryProgram.run (data, target) =
      (P.fieldQuadraticCoefficientWordProgram 3).run
        (fixedProductScopeOneMask target data.1, data.2) := by
  rfl

/-- One ordered global polar cell. Its quotient is exact whenever the
local packet denotes a nonzero quadratic phase; the field inverse
program is total even on malformed zero-valued source tables. -/
noncomputable def _root_.SymPlGH.Statement.Presentation.fixedProductScopePolarCellProgram
    {d : ℕ} (P : Presentation d) :
    Program ((FixedProductScopePhaseData P × ℕ) × ℕ) P.K
      (prodBitEncoding (prodBitEncoding (Data_presentedQuadraticFixedProductScopePhaseTable P) N_presentedQuadraticFixedProductScopePhaseTable) N_presentedQuadraticFixedProductScopePhaseTable)
      (E_presentedQuadraticFixedProductScopePhaseTable P) := by
  let left : Program _ (FixedProductScopePhaseData P × ℕ) _
      (prodBitEncoding (Data_presentedQuadraticFixedProductScopePhaseTable P) N_presentedQuadraticFixedProductScopePhaseTable) :=
    projectFirst (prodBitEncoding (Data_presentedQuadraticFixedProductScopePhaseTable P) N_presentedQuadraticFixedProductScopePhaseTable) N_presentedQuadraticFixedProductScopePhaseTable
  let data : Program _ (FixedProductScopePhaseData P) _
      (Data_presentedQuadraticFixedProductScopePhaseTable P) :=
    (projectFirst (Data_presentedQuadraticFixedProductScopePhaseTable P) N_presentedQuadraticFixedProductScopePhaseTable).comp left
  let first : Program _ ℕ _ N_presentedQuadraticFixedProductScopePhaseTable :=
    (projectSecond (Data_presentedQuadraticFixedProductScopePhaseTable P) N_presentedQuadraticFixedProductScopePhaseTable).comp left
  let second : Program _ ℕ _ N_presentedQuadraticFixedProductScopePhaseTable :=
    projectSecond (prodBitEncoding (Data_presentedQuadraticFixedProductScopePhaseTable P) N_presentedQuadraticFixedProductScopePhaseTable) N_presentedQuadraticFixedProductScopePhaseTable
  let scope : Program _ (List ℕ) _ LN_presentedQuadraticFixedProductScopePhaseTable :=
    (projectFirst LN_presentedQuadraticFixedProductScopePhaseTable (Table P)).comp data
  let table : Program _ (List P.K × List (List P.K)) _
      (Table P) :=
    (projectSecond LN_presentedQuadraticFixedProductScopePhaseTable (Table P)).comp data
  let pairMask : Program _ (List ℕ) _ LN_presentedQuadraticFixedProductScopePhaseTable :=
    fixedProductScopeTwoMaskProgram.comp
      ((first.fanout second).fanout scope)
  let pairValue : Program _ P.K _ (E_presentedQuadraticFixedProductScopePhaseTable P) :=
    (P.fieldQuadraticCoefficientWordProgram 3).comp
      (pairMask.fanout table)
  let firstValue : Program _ P.K _ (E_presentedQuadraticFixedProductScopePhaseTable P) :=
    P.fixedProductScopeUnaryProgram.comp
      (data.fanout first)
  let secondValue : Program _ P.K _ (E_presentedQuadraticFixedProductScopePhaseTable P) :=
    P.fixedProductScopeUnaryProgram.comp
      (data.fanout second)
  let denominator : Program _ P.K _ (E_presentedQuadraticFixedProductScopePhaseTable P) :=
    P.multiplicationProgram.comp
      (firstValue.fanout secondValue)
  exact P.divisionProgram.comp
    (pairValue.fanout denominator)

/-- The scope polar cell program computes one polar entry of a scope. -/
@[simp] theorem _root_.SymPlGH.Statement.Presentation.fixedProductScopePolarCellProgram_run
    {d : ℕ} (P : Presentation d)
    (data : FixedProductScopePhaseData P)
    (first second : ℕ) :
    P.fixedProductScopePolarCellProgram.run
        ((data, first), second) =
      (P.fieldQuadraticCoefficientWordProgram 3).run
          (fixedProductScopeTwoMask first second data.1,
            data.2) /
        (P.fixedProductScopeUnaryProgram.run (data, first) *
          P.fixedProductScopeUnaryProgram.run
            (data, second)) := by
  rfl

/-- Complete global unary row from one local physical signature. -/
noncomputable def _root_.SymPlGH.Statement.Presentation.fixedProductScopeUnaryRowProgram
    {d : ℕ} (P : Presentation d) :
    Program (ℕ × FixedProductScopePhaseData P)
      (List P.K) (Source_presentedQuadraticFixedProductScopePhaseTable P) (EL_presentedQuadraticFixedProductScopePhaseTable P) := by
  let width : Program _ ℕ _ U_presentedQuadraticFixedProductScopePhaseTable :=
    projectFirst U_presentedQuadraticFixedProductScopePhaseTable (Data_presentedQuadraticFixedProductScopePhaseTable P)
  let data : Program _ (FixedProductScopePhaseData P) _
      (Data_presentedQuadraticFixedProductScopePhaseTable P) := projectSecond U_presentedQuadraticFixedProductScopePhaseTable (Data_presentedQuadraticFixedProductScopePhaseTable P)
  let indices : Program _ (List ℕ) _ LN_presentedQuadraticFixedProductScopePhaseTable :=
    unaryRange.comp width
  exact (retainedWordRow
    P.fixedProductScopeUnaryProgram).comp
      (data.fanout indices)

/-- The scope unary row program computes the unary row of a scope. -/
@[simp] theorem _root_.SymPlGH.Statement.Presentation.fixedProductScopeUnaryRowProgram_run
    {d : ℕ} (P : Presentation d)
    (width : ℕ) (data : FixedProductScopePhaseData P) :
    P.fixedProductScopeUnaryRowProgram.run
        (width, data) =
      (List.range width).map fun index =>
        P.fixedProductScopeUnaryProgram.run
          (data, index) := by
  simp only [SymPlGH.Statement.Presentation.fixedProductScopeUnaryRowProgram,
    Program.comp_run, Program.fanout_run, retainedWordRow_run,
    unaryRange_run]
  rfl

/-- One physical global polar row at a selected first coordinate. -/
noncomputable def _root_.SymPlGH.Statement.Presentation.fixedProductScopePolarRowProgram
    {d : ℕ} (P : Presentation d) :
    Program
      (((FixedProductScopePhaseData P × List ℕ) × ℕ))
      (List P.K)
      (prodBitEncoding
        (prodBitEncoding (Data_presentedQuadraticFixedProductScopePhaseTable P) LN_presentedQuadraticFixedProductScopePhaseTable) N_presentedQuadraticFixedProductScopePhaseTable)
      (EL_presentedQuadraticFixedProductScopePhaseTable P) := by
  let context : Program _
      (FixedProductScopePhaseData P × List ℕ) _
      (prodBitEncoding (Data_presentedQuadraticFixedProductScopePhaseTable P) LN_presentedQuadraticFixedProductScopePhaseTable) :=
    projectFirst (prodBitEncoding (Data_presentedQuadraticFixedProductScopePhaseTable P) LN_presentedQuadraticFixedProductScopePhaseTable) N_presentedQuadraticFixedProductScopePhaseTable
  let data : Program _ (FixedProductScopePhaseData P) _
      (Data_presentedQuadraticFixedProductScopePhaseTable P) :=
    (projectFirst (Data_presentedQuadraticFixedProductScopePhaseTable P) LN_presentedQuadraticFixedProductScopePhaseTable).comp context
  let indices : Program _ (List ℕ) _ LN_presentedQuadraticFixedProductScopePhaseTable :=
    (projectSecond (Data_presentedQuadraticFixedProductScopePhaseTable P) LN_presentedQuadraticFixedProductScopePhaseTable).comp context
  let first : Program _ ℕ _ N_presentedQuadraticFixedProductScopePhaseTable :=
    projectSecond (prodBitEncoding (Data_presentedQuadraticFixedProductScopePhaseTable P) LN_presentedQuadraticFixedProductScopePhaseTable) N_presentedQuadraticFixedProductScopePhaseTable
  exact (retainedWordRow
    P.fixedProductScopePolarCellProgram).comp
      ((data.fanout first).fanout indices)

/-- The scope polar row program lists the polar values of `first` with each index. -/
@[simp] theorem _root_.SymPlGH.Statement.Presentation.fixedProductScopePolarRowProgram_run
    {d : ℕ} (P : Presentation d)
    (data : FixedProductScopePhaseData P)
    (indices : List ℕ) (first : ℕ) :
    P.fixedProductScopePolarRowProgram.run
        ((data, indices), first) =
      indices.map fun second =>
        P.fixedProductScopePolarCellProgram.run
          ((data, first), second) := by
  rfl

/-- Complete square polarization table, in source global-coordinate
order. -/
noncomputable def _root_.SymPlGH.Statement.Presentation.fixedProductScopePolarRowsProgram
    {d : ℕ} (P : Presentation d) :
    Program (ℕ × FixedProductScopePhaseData P)
      (List (List P.K))
      (Source_presentedQuadraticFixedProductScopePhaseTable P) (ELL_presentedQuadraticFixedProductScopePhaseTable P) := by
  let width : Program _ ℕ _ U_presentedQuadraticFixedProductScopePhaseTable :=
    projectFirst U_presentedQuadraticFixedProductScopePhaseTable (Data_presentedQuadraticFixedProductScopePhaseTable P)
  let data : Program _ (FixedProductScopePhaseData P) _
      (Data_presentedQuadraticFixedProductScopePhaseTable P) := projectSecond U_presentedQuadraticFixedProductScopePhaseTable (Data_presentedQuadraticFixedProductScopePhaseTable P)
  let indices : Program _ (List ℕ) _ LN_presentedQuadraticFixedProductScopePhaseTable :=
    unaryRange.comp width
  exact (retainedWordRow
    P.fixedProductScopePolarRowProgram).comp
      ((data.fanout indices).fanout indices)

/-- The scope polar rows program computes the polar rows of a scope. -/
@[simp] theorem _root_.SymPlGH.Statement.Presentation.fixedProductScopePolarRowsProgram_run
    {d : ℕ} (P : Presentation d)
    (width : ℕ) (data : FixedProductScopePhaseData P) :
    P.fixedProductScopePolarRowsProgram.run
        (width, data) =
      (List.range width).map fun first =>
        (List.range width).map fun second =>
          P.fixedProductScopePolarCellProgram.run
            ((data, first), second) := by
  simp only [SymPlGH.Statement.Presentation.fixedProductScopePolarRowsProgram,
    Program.comp_run, Program.fanout_run, retainedWordRow_run,
    unaryRange_run, SymPlGH.Statement.Presentation.fixedProductScopePolarRowProgram]
  rfl

/-- The common-modulus local packet table for a complete source
scope. The caller prints and proves the local quadratic gauge and
the physical scope; this machine performs only the paid pullback. -/
noncomputable def _root_.SymPlGH.Statement.Presentation.fixedProductScopePhaseTableProgram
    {d : ℕ} (P : Presentation d) :
    Program (ℕ × FixedProductScopePhaseData P)
      (List P.K × List (List P.K))
      (Source_presentedQuadraticFixedProductScopePhaseTable P) (Table P) :=
  P.fixedProductScopeUnaryRowProgram.fanout
    P.fixedProductScopePolarRowsProgram

/-- The scope phase table program computes the phase table of a scope. -/
@[simp] theorem _root_.SymPlGH.Statement.Presentation.fixedProductScopePhaseTableProgram_run
    {d : ℕ} (P : Presentation d)
    (width : ℕ) (data : FixedProductScopePhaseData P) :
    P.fixedProductScopePhaseTableProgram.run
        (width, data) =
      (P.fixedProductScopeUnaryRowProgram.run (width, data),
       P.fixedProductScopePolarRowsProgram.run
        (width, data)) :=
  rfl

end SymPlGH.Bridge
