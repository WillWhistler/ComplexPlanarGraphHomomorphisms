module

public import SymPlGH.Problem.Binary.BinaryLowDegreePathProgram
public import SymPlGH.Complexity.Structured.SumTwoWay
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Statement.FieldListProductProgram

/-!
# Paid contraction of a framed family of two-colour components

Each entry is either an open path with its two endpoint unary weights
and ordered edge transfers, or a closed cycle with its ordered edge
transfers. The source traversal is responsible for printing these
entries. This module pays the exact-field evaluation of every entry and
their product. The empty component list evaluates to one; a one-edge
cycle covers a loop and a two-edge cycle covers parallel edges.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.GHStatement

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- The ordered transfer packet for an open path. -/
abbrev BinaryTransferPathPacket {d : ℕ}
    (P : SymPlGH.Statement.Presentation d) :=
  ((Fin 2 → P.K) × List (Matrix (Fin 2) (Fin 2) P.K)) ×
    (Fin 2 → P.K)

/-- One connected interaction component, retaining the path/cycle
tag and the exact order of its edge occurrences. -/
abbrev BinaryTransferComponentPacket {d : ℕ}
    (P : SymPlGH.Statement.Presentation d) :=
  BinaryTransferPathPacket P ⊕
    List (Matrix (Fin 2) (Fin 2) P.K)

/-- The bit encoding of `BinaryTransferComponentPacket P`. -/
def binaryTransferComponentBits {d : ℕ}
    (P : SymPlGH.Statement.Presentation d) :
    BitEncoding (BinaryTransferComponentPacket P) :=
  sumBitEncoding
    (prodBitEncoding
      (prodBitEncoding (binaryTransferVectorBits P)
        (listBitEncoding (binaryTransferMatrixBits P)))
      (binaryTransferVectorBits P))
    (listBitEncoding (binaryTransferMatrixBits P))

/-- Evaluate the tagged path or cycle by its paid matrix contraction. -/
def binaryTransferComponentProgram {d : ℕ}
    (P : SymPlGH.Statement.Presentation d) :
    Program (BinaryTransferComponentPacket P) P.K
      (binaryTransferComponentBits P) P.bitEncoding :=
  twoWaySumProgram
    (binaryTransferPathProgram P)
    (binaryTransferCycleProgram P)

/-- A path component contracts to the first vector times the product of the transfer matrices times
    the last vector. -/
@[simp] theorem binaryTransferComponentProgram_path {d : ℕ}
    (P : SymPlGH.Statement.Presentation d)
    (first last : Fin 2 → P.K)
    (matrices : List (Matrix (Fin 2) (Fin 2) P.K)) :
    (binaryTransferComponentProgram P).run
        (.inl ((first, matrices), last)) =
      ∑ i : Fin 2, ∑ j : Fin 2,
        first i * matrices.prod i j * last j := by
  simp [binaryTransferComponentProgram]

/-- A cycle component contracts to the trace of the product of its transfer matrices. -/
@[simp] theorem binaryTransferComponentProgram_cycle {d : ℕ}
    (P : SymPlGH.Statement.Presentation d)
    (matrices : List (Matrix (Fin 2) (Fin 2) P.K)) :
    (binaryTransferComponentProgram P).run (.inr matrices) =
      ∑ i : Fin 2, matrices.prod i i := by
  simp [binaryTransferComponentProgram]

/-- Multiply the exact contractions of an input-length list of
physically framed components. This is a standard-TM2 program. -/
def binaryTransferComponentsProgram {d : ℕ}
    (P : SymPlGH.Statement.Presentation d) :
    Program (List (BinaryTransferComponentPacket P)) P.K
      (listBitEncoding (binaryTransferComponentBits P))
      P.bitEncoding :=
  P.fieldListProduct.comp
    (mapFramedList (binaryTransferComponentProgram P))

/-- The transfer components program returns the product of the contractions of the components. -/
@[simp] theorem binaryTransferComponentsProgram_run {d : ℕ}
    (P : SymPlGH.Statement.Presentation d)
    (components : List (BinaryTransferComponentPacket P)) :
    (binaryTransferComponentsProgram P).run components =
      (components.map (binaryTransferComponentProgram P).run).prod := by
  simp [binaryTransferComponentsProgram]

end SymPlGH.GHStatement
