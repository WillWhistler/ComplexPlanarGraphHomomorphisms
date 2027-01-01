module

public import SymPlGH.Problem.Nonplanar.NonplanarCSPFieldPurification
public import SymPlGH.Complexity.Structured.FixedCountVectorGrid
public import SymPlGH.Complexity.EncodingTransport

/-!
# Input-paid count-vector grid for a fixed CSP palette

The raw CSP code physically contains one framed record per constraint
occurrence. A standard polynomial-time machine counts those frames in
unary and enumerates all positional count rows for the fixed local
factor alphabet. Every mathematical count vector used by the semantic
candidate-value set appears in that output list.

Evaluating each row as a field product and deduplicating equal products
are separate machine obligations.
-/

@[expose] public section

namespace SymPlGH.Problem.CSP

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- Extract the physically framed constraint list from a raw CSP code.
The field count is retained by the public product encoding and can be
discarded by a standard projection. -/
noncomputable def RawInstance.constraintListProgram :
    Program RawInstance (List RawConstraint)
      RawInstance.complexityBitEncoding
      (listBitEncoding RawConstraint.bitEncoding) where
  run code := code.constraints
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := RawInstance.serialise)
      (function := fun code : RawInstance => code.constraints)
      (raw := (projectSecond unaryNatBitEncoding
        (listBitEncoding RawConstraint.bitEncoding)).outputSize)
    · intro code; rfl
    · intro code; rfl
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := RawInstance.serialise)
      (function := fun code : RawInstance => code.constraints)
      (raw := (projectSecond unaryNatBitEncoding
        (listBitEncoding RawConstraint.bitEncoding)).polytime)
    · intro code; rfl
    · intro code; rfl

/-- The constraint list program lists the constraints. -/
@[simp] theorem RawInstance.constraintListProgram_run
    (code : RawInstance) :
    RawInstance.constraintListProgram.run code = code.constraints :=
  rfl

/-- The CSP code's physical constraint frames pay for a unary count. -/
noncomputable def RawInstance.constraintCountUnaryProgram :
    Program RawInstance ℕ
      RawInstance.complexityBitEncoding unaryNatBitEncoding :=
  (framedListLengthUnary RawConstraint.bitEncoding).comp
    RawInstance.constraintListProgram

/-- The constraint count program writes the constraint count in unary. -/
@[simp] theorem RawInstance.constraintCountUnaryProgram_run
    (code : RawInstance) :
    RawInstance.constraintCountUnaryProgram.run code =
      code.constraints.length := by
  simp [RawInstance.constraintCountUnaryProgram]

/-- Enumerate the full fixed-dimensional count grid directly from a
raw CSP code, with all loops paid for by its physical constraint list. -/
noncomputable def RawInstance.countVectorGridProgram
    (dimension : ℕ) :
    Program RawInstance (List (List ℕ))
      RawInstance.complexityBitEncoding
      (listBitEncoding (listBitEncoding natBitEncoding)) :=
  (fixedCountVectorGrid dimension).comp
    RawInstance.constraintCountUnaryProgram

/-- The count vector grid program of a given dimension runs the fixed count vector grid of that
    dimension on the number of constraints of the code. -/
@[simp] theorem RawInstance.countVectorGridProgram_run
    (dimension : ℕ) (code : RawInstance) :
    (RawInstance.countVectorGridProgram dimension).run code =
      (fixedCountVectorGrid dimension).run
        code.constraints.length := by
  simp [RawInstance.countVectorGridProgram]

end SymPlGH.Problem.CSP

namespace SymPlGH.Problem

open SymPlGH.Complexity.Structured

variable {d : ℕ}

/-- Positional row of a candidate occurrence-count vector, using the
fixed finite factor alphabet's canonical enumeration. -/
noncomputable def RawCSP.countVectorRow
    (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d)
    (code : CSP.RawInstance)
    (counts : FamilyFactor d L.arity →
      Fin (code.constraints.length + 1)) : List ℕ :=
  List.ofFn (fun i : Fin (Fintype.card (FamilyFactor d L.arity)) =>
    (counts ((Fintype.equivFin (FamilyFactor d L.arity)).symm i)).val)

/-- A count vector row has one entry per family factor. -/
theorem RawCSP.countVectorRow_length
    (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d)
    (code : CSP.RawInstance)
    (counts : FamilyFactor d L.arity →
      Fin (code.constraints.length + 1)) :
    (RawCSP.countVectorRow P L code counts).length =
      Fintype.card (FamilyFactor d L.arity) := by
  simp [RawCSP.countVectorRow]

/-- Every candidate count vector appears as a row of the standard
machine's output, regardless of whether any assignment attains the
associated product value. -/
theorem RawCSP.countVectorRow_mem_machineGrid
    (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d)
    (code : CSP.RawInstance)
    (counts : FamilyFactor d L.arity →
      Fin (code.constraints.length + 1)) :
    RawCSP.countVectorRow P L code counts ∈
      (CSP.RawInstance.countVectorGridProgram
        (Fintype.card (FamilyFactor d L.arity))).run code := by
  rw [CSP.RawInstance.countVectorGridProgram_run]
  apply fixedCountVectorGrid_mem_of_bounded
  · exact RawCSP.countVectorRow_length P L code counts
  · intro value hmem
    obtain ⟨i, _, rfl⟩ := List.mem_ofFn.mp hmem
    exact Nat.le_of_lt_succ (counts
      ((Fintype.equivFin (FamilyFactor d L.arity)).symm i)).isLt

end SymPlGH.Problem
