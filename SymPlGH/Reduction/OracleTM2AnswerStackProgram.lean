module

public import SymPlGH.Reduction.OracleTM2ConfigurationEncoding
public import SymPlGH.Complexity.Structured.BitListFrame
public import SymPlGH.Complexity.Structured.FixedFiniteValueTable
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# Physical conversion of an oracle answer to the designated stack

The oracle returns raw Boolean bits. A standard-TM2 framer and a fixed
two-entry alphabet table produce the answer-stack word used by the original
oracle machine semantics.
-/

@[expose] public section

namespace PlanarHom.Complexity.OracleTM2

open SymPlGH
open SymPlGH.Complexity.Structured

/-- Convert a raw oracle answer to the finite alphabet of the answer stack. -/
noncomputable def answerStackWordProgram (m : OracleTM2) :
    Program (List Bool)
      (List (m.core.tm.Γ m.answerStack))
      bitstringEncoding
      (listBitEncoding (symbolBitEncoding m m.answerStack)) := by
  classical
  let lookup :=
    fixedFiniteValueTableProgram
      boolBitEncoding
      (symbolBitEncoding m m.answerStack)
      ([false, true] : List Bool)
      m.answerAlphabet.symm
      (m.answerAlphabet.symm false)
  exact (mapFramedList lookup).comp frameBoolList

/-- Running `m.answerStackWordProgram` on `bits` returns `bits.map m.answerAlphabet.symm`. -/
@[simp] theorem answerStackWordProgram_run (m : OracleTM2)
    (bits : List Bool) :
    (m.answerStackWordProgram).run bits =
      bits.map m.answerAlphabet.symm := by
  classical
  let lookup :=
    fixedFiniteValueTableProgram
      boolBitEncoding
      (symbolBitEncoding m m.answerStack)
      ([false, true] : List Bool)
      m.answerAlphabet.symm
      (m.answerAlphabet.symm false)
  change ((mapFramedList lookup).comp frameBoolList).run bits = _
  simp only [Program.comp_run, frameBoolList_run,
    mapFramedList_run]
  apply List.map_congr_left
  intro bit hmem
  exact fixedFiniteValueTableProgram_mem
    boolBitEncoding
    (symbolBitEncoding m m.answerStack)
    ([false, true] : List Bool)
    m.answerAlphabet.symm
    (m.answerAlphabet.symm false)
    bit (by cases bit <;> simp)

end PlanarHom.Complexity.OracleTM2
