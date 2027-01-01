module

public import SymPlGH.Bridge.BooleanCSPCaiFuOrdered.BooleanCSPCaiFuOrderedBinaryPaidValue
public import SymPlGH.Reduction.StructuredFiniteQuery
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.FramedListSelect

/-!
# One paid source query removes the named right binary

The source and target are both unrestricted raw EQc languages. The
query printer physically replaces every occurrence of the one named
right binary by the fixed actual planar gadget. The answer program
multiplies the returned value by the source-paid projective and
free-circle factors. No input-dependent finite EQc palette occurs in
the program type.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

noncomputable abbrev BooleanCSPCaiFuOrderedBinaryOneQuery.SourceBits
    (P : Presentation 2) (table : (Fin 2 → Fin 2) → P.K) :=
  caiFuEQcRawSourceBitEncoding
    (P.palette.right ++ [caiFuBinaryCoreSignature table])
open BooleanCSPCaiFuOrderedBinaryOneQuery

/-- A singleton framed query list containing the complete paid
physical replacement code, certified as an unrestricted raw source. -/
noncomputable def caiFuEQcBinaryQueryListProgram
    (P : Presentation 2) (table : (Fin 2 → Fin 2) → P.K)
    {small : ℕ}
    (actual : PaletteFormalBoundary
      (caiFuBoundedEQcPalette P.palette.right small)
      (fun _ : Fin 2 => false))
    (scalar : P.K) (hscalar : scalar ≠ 0)
    (htable : ∀ ports : Fin 2 → Fin 2,
      actual.sourceValue ports = scalar * table ports) :
    Program
      (CaiFuEQcRawSource
        (P.palette.right ++ [caiFuBinaryCoreSignature table]))
      (List (CaiFuEQcRawSource P.palette.right))
      (SourceBits P table)
      (listBitEncoding (caiFuEQcRawSourceBitEncoding P.palette.right)) :=
  (singletonFramedList (caiFuEQcRawSourceBitEncoding P.palette.right)).comp
    (caiFuEQcBinaryFinalTypedSourceProgram P table actual scalar
      hscalar htable)

/-- The query list program returns the single final source. -/
@[simp] theorem caiFuEQcBinaryQueryListProgram_run
    (P : Presentation 2) (table : (Fin 2 → Fin 2) → P.K)
    {small : ℕ}
    (actual : PaletteFormalBoundary
      (caiFuBoundedEQcPalette P.palette.right small)
      (fun _ : Fin 2 => false))
    (scalar : P.K) (hscalar : scalar ≠ 0)
    (htable : ∀ ports : Fin 2 → Fin 2,
      actual.sourceValue ports = scalar * table ports)
    (input : CaiFuEQcRawSource
      (P.palette.right ++ [caiFuBinaryCoreSignature table])) :
    (caiFuEQcBinaryQueryListProgram P table actual scalar hscalar
      htable).run input =
      [(caiFuEQcBinaryFinalTypedSourceProgram P table actual scalar
        hscalar htable).run input] := rfl

/-- A single exact-value answer is multiplied by the paid physical
correction; malformed or empty oracle transcripts use zero. -/
noncomputable def caiFuEQcBinaryAnswerProgram
    (P : Presentation 2) (table : (Fin 2 → Fin 2) → P.K)
    {small : ℕ}
    (actual : PaletteFormalBoundary
      (caiFuBoundedEQcPalette P.palette.right small)
      (fun _ : Fin 2 => false))
    (scalar : P.K) (hscalar : scalar ≠ 0)
    (htable : ∀ ports : Fin 2 → Fin 2,
      actual.sourceValue ports = scalar * table ports) :
    Program
      (CaiFuEQcRawSource
        (P.palette.right ++ [caiFuBinaryCoreSignature table]) ×
        List P.K)
      P.K
      (prodBitEncoding (SourceBits P table)
        (listBitEncoding P.bitEncoding))
      P.bitEncoding := by
  let source := SourceBits P table
  let values := listBitEncoding P.bitEncoding
  let first := projectFirst source values
  let answers := projectSecond source values
  let index := constant (prodBitEncoding source values)
    natBitEncoding 0
  let answer := (selectFramedListGetD P.bitEncoding 0).comp
    (index.fanout answers)
  let factor := (caiFuEQcBinaryPaidFactorProgram P table actual scalar
    hscalar htable).comp first
  exact P.multiplicationProgram.comp (factor.fanout answer)

/-- The answer program rescales the single answer. -/
@[simp] theorem caiFuEQcBinaryAnswerProgram_run
    (P : Presentation 2) (table : (Fin 2 → Fin 2) → P.K)
    {small : ℕ}
    (actual : PaletteFormalBoundary
      (caiFuBoundedEQcPalette P.palette.right small)
      (fun _ : Fin 2 => false))
    (scalar : P.K) (hscalar : scalar ≠ 0)
    (htable : ∀ ports : Fin 2 → Fin 2,
      actual.sourceValue ports = scalar * table ports)
    (input : CaiFuEQcRawSource
      (P.palette.right ++ [caiFuBinaryCoreSignature table]))
    (answers : List P.K) :
    (caiFuEQcBinaryAnswerProgram P table actual scalar hscalar
      htable).run (input, answers) =
      (caiFuEQcBinaryPaidFactorProgram P table actual scalar hscalar
        htable).run input * answers[0]?.getD 0 := rfl

/-- The unrestricted planar parity source with one named right binary
reduces by one exact paid query to the original right language, given
one fixed actual scaled two-port boundary in a finite parity truncation. -/
noncomputable def caiFuEQcBinaryActualStructuredFiniteQuery
    (P : Presentation 2) (table : (Fin 2 → Fin 2) → P.K)
    {small : ℕ}
    (actual : PaletteFormalBoundary
      (caiFuBoundedEQcPalette P.palette.right small)
      (fun _ : Fin 2 => false))
    (scalar : P.K) (hscalar : scalar ≠ 0)
    (htable : ∀ ports : Fin 2 → Fin 2,
      actual.sourceValue ports = scalar * table ports) :
    StructuredFiniteQuery
      (SourceBits P table)
      (caiFuEQcRawSourceBitEncoding P.palette.right)
      P.bitEncoding P.bitEncoding
      (caiFuEQcRawValue
        (P.palette.right ++ [caiFuBinaryCoreSignature table]))
      (caiFuEQcRawValue P.palette.right) where
  toFiniteQuery := {
    queries := fun input =>
      [(caiFuEQcBinaryFinalTypedSourceProgram P table actual scalar
        hscalar htable).run input]
    recover := fun input answers =>
      (caiFuEQcBinaryAnswerProgram P table actual scalar hscalar
        htable).run (input, answers)
    correct := by
      intro input
      simp only [List.map_cons, List.map_nil,
        caiFuEQcBinaryAnswerProgram_run,
        List.getElem?_cons_zero, Option.getD_some]
      exact (caiFuEQcBinaryPaidSource_value
        P table actual scalar hscalar htable input).symm }
  queryProgram := caiFuEQcBinaryQueryListProgram
    P table actual scalar hscalar htable
  recoveryProgram := caiFuEQcBinaryAnswerProgram
    P table actual scalar hscalar htable
  queryProgram_run _ := rfl
  recoveryProgram_run _ := rfl

end SymPlGH.Bridge
