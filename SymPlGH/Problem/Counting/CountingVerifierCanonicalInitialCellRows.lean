module

public import SymPlGH.Problem.Counting.CountingVerifierCanonicalInitialCellPostfix
public import SymPlGH.Problem.Counting.CountingVerifierCanonicalCellRows
public import SymPlGH.Complexity.Structured.RetainedWordRow

/-!
# Physical canonical initial cell streams across the whole stack width

The public source is retained while the input-paid unary stack width
generates each binary slot. At one slot, a fixed palette-sized family
of actual cell programs prints the initial-bit streams. The resulting
nested list is physically flattened into canonical row-major order.
-/

@[expose] public section

namespace SymPlGH.Problem.VerifierCanonicalInitialCellRows

open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.TM2CanonicalBitIndex
open SymPlGH.Problem.VerifierCanonicalCellRows
open SymPlGH.Problem.VerifierCanonicalInitialCellPostfix

abbrev N_countingVerifierCanonicalInitialCellRows := natBitEncoding
abbrev U_countingVerifierCanonicalInitialCellRows := unaryNatBitEncoding
abbrev T_countingVerifierCanonicalInitialCellRows := prodBitEncoding N_countingVerifierCanonicalInitialCellRows N_countingVerifierCanonicalInitialCellRows
abbrev L_countingVerifierCanonicalInitialCellRows := listBitEncoding T_countingVerifierCanonicalInitialCellRows
abbrev R_countingVerifierCanonicalInitialCellRows := listBitEncoding L_countingVerifierCanonicalInitialCellRows
abbrev CountingVerifierCanonicalInitialCellRows.S := listBitEncoding R_countingVerifierCanonicalInitialCellRows
open CountingVerifierCanonicalInitialCellRows
abbrev B_countingVerifierCanonicalInitialCellRows := bitstringEncoding
abbrev I_countingVerifierCanonicalInitialCellRows := prodBitEncoding B_countingVerifierCanonicalInitialCellRows N_countingVerifierCanonicalInitialCellRows

/-- For one source and binary slot, run every fixed cell-kind initial
formula printer in canonical category order. -/
noncomputable def slotProgram
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm) :
    Program (List Bool × ℕ)
      (List (List (ℕ × ℕ))) I_countingVerifierCanonicalInitialCellRows R_countingVerifierCanonicalInitialCellRows :=
  listFixedPrograms I_countingVerifierCanonicalInitialCellRows L_countingVerifierCanonicalInitialCellRows
    ((cellKinds problem.verifierMachine.tm palette).map
      (VerifierCanonicalInitialCellPostfix.program problem))

/-- The slot program writes the initial cell of a slot. -/
@[simp] theorem slotProgram_run
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (source : List Bool) (slot : ℕ) :
    (slotProgram problem palette).run (source, slot) =
      (cellKinds problem.verifierMachine.tm palette).map
        (fun cell =>
          (VerifierCanonicalInitialCellPostfix.program
            problem cell).run (source, slot)) := by
  simp [slotProgram, List.map_map,
    Function.comp_def]

/-- Source-paid physical printer for every canonical cell-coordinate
initial formula stream. -/
noncomputable def program
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm) :
    Program (List Bool) (List (List (ℕ × ℕ))) B_countingVerifierCanonicalInitialCellRows R_countingVerifierCanonicalInitialCellRows := by
  let width : Program _ _ B_countingVerifierCanonicalInitialCellRows U_countingVerifierCanonicalInitialCellRows :=
    VerifierDimensionsProgram.sourcePolynomial
      problem.verifierStackPolynomial
  let slots : Program _ _ B_countingVerifierCanonicalInitialCellRows (listBitEncoding N_countingVerifierCanonicalInitialCellRows) :=
    unaryRange.comp width
  let source : Program _ _ B_countingVerifierCanonicalInitialCellRows B_countingVerifierCanonicalInitialCellRows := Program.identity B_countingVerifierCanonicalInitialCellRows
  let nested : Program _ _ B_countingVerifierCanonicalInitialCellRows S :=
    (retainedWordRow (slotProgram problem palette)).comp
      (source.fanout slots)
  exact (flattenFramedList L_countingVerifierCanonicalInitialCellRows).comp nested

/-- The program writes the initial cell streams across the whole stack width. -/
@[simp] theorem program_run
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (source : List Bool) :
    (program problem palette).run source =
      ((List.range
        (problem.verifierStackPolynomial.eval source.length)).map
          (fun slot =>
            (cellKinds problem.verifierMachine.tm palette).map
              (fun cell =>
                (VerifierCanonicalInitialCellPostfix.program
                  problem cell).run (source, slot)))).flatten := by
  simp [program, slotProgram_run]

/-- Every physically printed cell stream is the exact typed
initial-bit formula at its canonical row-major coordinate. -/
theorem program_initialCellFormulas
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (source : List Bool) :
    (program problem palette).run source =
      (List.ofFn (fun slot : Fin
        (problem.verifierStackPolynomial.eval source.length) =>
          (cellKinds problem.verifierMachine.tm palette).map
            (fun cell =>
              (TM2InitialRowFormula.initialBitFormula
                problem.verifierMachine.tm
                problem.verifierMachine.inputAlphabet.invFun
                source
                (problem.witnessLength.eval source.length)
                (problem.verifierStackPolynomial.eval source.length)
                (.inr (.inr
                  ⟨cell.1, slot, cell.2⟩))).postfixTokens))).flatten := by
  rw [program_run]
  rw [← List.map_coe_finRange_eq_range,
    List.map_map, ← List.ofFn_eq_map]
  congr 1
  congr 1
  funext slot
  apply List.map_congr_left
  intro cell _
  exact program_initialBitFormula problem cell source slot

end SymPlGH.Problem.VerifierCanonicalInitialCellRows
