module

public import SymPlGH.Problem.BlackFace.BlackFaceNumberedStep
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.Natural

/-!
# A total instruction for the addressed face fold

A valid instruction is an in-range dart address. The total step
uses the nonempty map's first dart as a safe internal address for a
malformed instruction and returns the previous diagram in that case.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Diagram SymPlGH.Complexity SymPlGH.Complexity.Structured

private abbrev N := natBitEncoding
private abbrev Layout := closedFaceLayoutBits
private abbrev Address := prodBitEncoding Layout N
private abbrev Raw := RawShapeCode.bitEncoding
private abbrev Words := listBitEncoding bitstringEncoding

variable {K : Type} [Zero K] {d : ℕ}
variable (product : (Fin 3 → Domain d) → K) (trace : (Fin 1 → Domain d) → K)
variable (product_word traceWord : FaceHostWord)

end SymPlGH.Record
