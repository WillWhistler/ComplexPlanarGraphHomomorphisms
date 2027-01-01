module

public import SymPlGH.Problem.CSPEncoding
public import SymPlGH.Complexity.EncodingTransport
public import SymPlGH.Complexity.Structured.FramedListGather
public import SymPlGH.Complexity.Structured.ProductRouting
public import Mathlib.Tactic

/-!
# Source-paid local colour rows of a raw CSP assignment

A raw constraint stores its ordered variable scope. This program
selects those colours from a physically framed assignment list, with
an explicit default on malformed indices. On a checked constraint and
an exact-length assignment list, the output is precisely the native
local assignment, in port order. It does not evaluate the signature.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- Expose the literal product fields of a raw constraint under their
canonical encoded bytes. -/
noncomputable def rawConstraintFieldsProgram :
    Program RawConstraint (ℕ × List ℕ)
      RawConstraint.bitEncoding
      (prodBitEncoding natBitEncoding
        (listBitEncoding natBitEncoding)) where
  run := RawConstraint.serialise
  outputSize := by
    let E := prodBitEncoding natBitEncoding
      (listBitEncoding natBitEncoding)
    apply PolynomialOutputSize.transport_encoding
      (inputMap := RawConstraint.serialise)
      (function := RawConstraint.serialise)
      (raw := (Program.identity E).outputSize)
    · intro item
      rfl
    · intro item
      rfl
  polytime := by
    let E := prodBitEncoding natBitEncoding
      (listBitEncoding natBitEncoding)
    apply PolytimeComputable.transport_encoding
      (inputMap := RawConstraint.serialise)
      (function := RawConstraint.serialise)
      (raw := (Program.identity E).polytime)
    · intro item
      rfl
    · intro item
      rfl

/-- Read the numeric variable scope of one raw occurrence. -/
noncomputable def rawConstraintScopeProgram :
    Program RawConstraint (List ℕ)
      RawConstraint.bitEncoding
      (listBitEncoding natBitEncoding) :=
  (projectSecond natBitEncoding
    (listBitEncoding natBitEncoding)).comp
      rawConstraintFieldsProgram

/-- Running `rawConstraintScopeProgram` on `item` returns `item.scope`. -/
@[simp] theorem rawConstraintScopeProgram_run
    (item : RawConstraint) :
    rawConstraintScopeProgram.run item = item.scope :=
  rfl

/-- Read the numeric language label of one raw occurrence. -/
noncomputable def rawConstraintLabelProgram :
    Program RawConstraint ℕ
      RawConstraint.bitEncoding natBitEncoding :=
  (projectFirst natBitEncoding
    (listBitEncoding natBitEncoding)).comp
      rawConstraintFieldsProgram

/-- Running `rawConstraintLabelProgram` on `item` returns `item.label`. -/
@[simp] theorem rawConstraintLabelProgram_run
    (item : RawConstraint) :
    rawConstraintLabelProgram.run item = item.label :=
  rfl

/-- Gather a raw constraint's ordered local colours from a physically
framed complete assignment. Invalid variable indices return `default`.
The checked-code theorem below never uses that default. -/
noncomputable def rawConstraintLocalColoursProgram
    (d : ℕ) (default : Fin d) :
    Program (List (Fin d) × RawConstraint) (List (Fin d))
      (prodBitEncoding
        (listBitEncoding (finBitEncoding d))
        RawConstraint.bitEncoding)
      (listBitEncoding (finBitEncoding d)) := by
  let A := listBitEncoding (finBitEncoding d)
  let R := RawConstraint.bitEncoding
  let assignment : Program (List (Fin d) × RawConstraint)
      (List (Fin d)) (prodBitEncoding A R) A :=
    projectFirst A R
  let item : Program (List (Fin d) × RawConstraint)
      RawConstraint (prodBitEncoding A R) R :=
    projectSecond A R
  let scope := rawConstraintScopeProgram.comp item
  exact (gatherFramedList (finBitEncoding d) default).comp
    (assignment.fanout scope)

/-- Running `rawConstraintLocalColoursProgram` on `(values, item)` returns `item.scope.map fun
    index => values[index]?.getD default`. -/
@[simp] theorem rawConstraintLocalColoursProgram_run
    {d : ℕ} (default : Fin d)
    (values : List (Fin d)) (item : RawConstraint) :
    (rawConstraintLocalColoursProgram d default).run
      (values, item) =
        item.scope.map fun index =>
          values[index]?.getD default := by
  simp [rawConstraintLocalColoursProgram]

/-- On a checked occurrence, the source-paid gather returns exactly
the colours of its native ordered ports. Repeated variables and nullary
scopes are included. -/
theorem rawConstraintLocalColoursProgram_checked
    {K : Type*} {d n : ℕ} (L : WeightedLanguage K d)
    (default : Fin d) (item : RawConstraint)
    (hitem : item.WellFormed L.toIndexedArityFamily n)
    (assignment : Fin n → Fin d) :
    (rawConstraintLocalColoursProgram d default).run
      (List.ofFn assignment, item) =
        List.ofFn (fun port :
          Fin (L.arity ⟨item.label, hitem.label_lt⟩) =>
          assignment
            (SymPlGH.Encoding.Table.boundedEntry
              item.scope hitem.scopeLength
                hitem.variables_lt port)) := by
  rw [rawConstraintLocalColoursProgram_run]
  have hscope :=
    SymPlGH.Encoding.Table.map_ofFn_boundedEntry_finVal
      item.scope hitem.scopeLength hitem.variables_lt
  rw [List.map_ofFn] at hscope
  conv_lhs => rw [← hscope]
  rw [List.map_ofFn]
  congr 1
  funext port
  simp [Function.comp_def]

end SymPlGH.Problem.CaiChen
