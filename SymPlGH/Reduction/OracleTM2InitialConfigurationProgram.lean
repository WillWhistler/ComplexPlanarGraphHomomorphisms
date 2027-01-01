module

public import SymPlGH.Reduction.OracleTM2ReplayChargedRun
public import SymPlGH.Reduction.OracleTM2StackWriteProgram
public import SymPlGH.Reduction.OracleTM2StatementProgram
public import SymPlGH.Complexity.Structured.BitListFrame
public import SymPlGH.Complexity.Structured.FixedFiniteValueTable
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.Constant
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Physical initialization of a fixed oracle TM2 machine

The raw source word is mapped through the machine's input alphabet and
written to its designated input stack. All other stacks start empty, and
the finite control starts at the machine's declared main label and state.
-/

@[expose] public section

namespace PlanarHom.Complexity.OracleTM2

open SymPlGH
open SymPlGH.Complexity.Structured

/-- Convert raw input bits to the fixed input-stack alphabet. -/
noncomputable def inputStackWordProgram (m : OracleTM2) :
    Program (List Bool)
      (List (m.core.tm.Γ m.core.tm.k₀))
      bitstringEncoding
      (listBitEncoding (symbolBitEncoding m m.core.tm.k₀)) := by
  classical
  let lookup := fixedFiniteValueTableProgram
    boolBitEncoding
    (symbolBitEncoding m m.core.tm.k₀)
    ([false, true] : List Bool)
    m.core.inputAlphabet.symm
    (m.core.inputAlphabet.symm false)
  exact (mapFramedList lookup).comp frameBoolList

/-- Running `m.inputStackWordProgram` on `bits` returns `bits.map m.core.inputAlphabet.symm`. -/
@[simp] theorem inputStackWordProgram_run (m : OracleTM2)
    (bits : List Bool) :
    (m.inputStackWordProgram).run bits =
      bits.map m.core.inputAlphabet.symm := by
  classical
  let lookup := fixedFiniteValueTableProgram
    boolBitEncoding
    (symbolBitEncoding m m.core.tm.k₀)
    ([false, true] : List Bool)
    m.core.inputAlphabet.symm
    (m.core.inputAlphabet.symm false)
  change ((mapFramedList lookup).comp frameBoolList).run bits = _
  simp only [Program.comp_run, frameBoolList_run,
    mapFramedList_run]
  apply List.map_congr_left
  intro bit _
  exact fixedFiniteValueTableProgram_mem
    boolBitEncoding
    (symbolBitEncoding m m.core.tm.k₀)
    ([false, true] : List Bool)
    m.core.inputAlphabet.symm
    (m.core.inputAlphabet.symm false)
    bit (by cases bit <;> simp)

/-- Construct mathlib's exact input configuration on the complete
dependent-stack codec. -/
noncomputable def initialConfigurationProgram (m : OracleTM2) :
    Program (List Bool) m.Cfg
      bitstringEncoding (cfgBitEncoding m) := by
  let B := bitstringEncoding
  let S := stackBitEncoding m
  let L := labelBitEncoding m
  let V := stateBitEncoding m
  let C := prodBitEncoding (optionBitEncoding L) V
  let empty : Program _ _ B S :=
    constant B S (fun _ => [])
  let stackFamily : Program _ _ B S :=
    (m.stackWriteProgram m.core.tm.k₀).comp
      (empty.fanout m.inputStackWordProgram)
  let control : Program _ _ B C :=
    constant B C (some m.core.tm.main, m.core.tm.initialState)
  exact m.fieldsToCfgProgram.comp
    (control.fanout stackFamily)

/-- The program computes the initial configuration on an input. -/
@[simp] theorem initialConfigurationProgram_run
    (m : OracleTM2) (input : List Bool) :
    m.initialConfigurationProgram.run input =
      m.initial input := by
  rw [initialConfigurationProgram]
  dsimp only [Program.comp, Program.fanout,
    Program.transport, Function.comp]
  simp only [constant_run, inputStackWordProgram_run,
    stackWriteProgram_run, fieldsToCfgProgram_run]
  unfold OracleTM2.initial Turing.initList
  congr 1
  funext k
  letI := m.core.tm.kDecidableEq
  by_cases hk : k = m.core.tm.k₀
  · subst k
    simp [Function.update]
  · simp [Function.update, hk]

end PlanarHom.Complexity.OracleTM2
