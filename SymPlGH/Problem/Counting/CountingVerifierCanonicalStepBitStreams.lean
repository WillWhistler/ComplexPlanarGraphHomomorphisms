module

public import SymPlGH.Problem.Counting.CountingVerifierCanonicalStepFieldPostfix
public import SymPlGH.Problem.Counting.CountingVerifierCanonicalInitialBitStreams
public import SymPlGH.Complexity.Structured.RetainedWordRow

/-!
# Physical streams for the complete canonical predicted next row

Fixed label and state streams precede a source-paid slot-major list
of cell streams. The physical order is the same explicit bit order
used by the initial and final printers. Every stream is exactly the
typed canonical total-step bit formula.
-/

@[expose] public section

namespace SymPlGH.Problem.VerifierCanonicalStepBitStreams

open scoped Classical
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.TM2CanonicalBitIndex
open SymPlGH.Problem.VerifierCanonicalCellRows
open SymPlGH.Problem.VerifierCanonicalInitialBitStreams
open SymPlGH.Problem.VerifierCanonicalStepFieldPostfix

abbrev N_countingVerifierCanonicalStepBitStreams := natBitEncoding
abbrev U_countingVerifierCanonicalStepBitStreams := unaryNatBitEncoding
abbrev T_countingVerifierCanonicalStepBitStreams := prodBitEncoding N_countingVerifierCanonicalStepBitStreams N_countingVerifierCanonicalStepBitStreams
abbrev L_countingVerifierCanonicalStepBitStreams := listBitEncoding T_countingVerifierCanonicalStepBitStreams
abbrev R_countingVerifierCanonicalStepBitStreams := listBitEncoding L_countingVerifierCanonicalStepBitStreams
abbrev CountingVerifierCanonicalStepBitStreams.S := listBitEncoding R_countingVerifierCanonicalStepBitStreams
open CountingVerifierCanonicalStepBitStreams
abbrev B_countingVerifierCanonicalStepBitStreams := bitstringEncoding
abbrev I_countingVerifierCanonicalStepBitStreams := prodBitEncoding B_countingVerifierCanonicalStepBitStreams N_countingVerifierCanonicalStepBitStreams

/-- At one source-paid stack slot, run each fixed cell-category next
bit printer. -/
noncomputable def slotProgram
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm) :
    Program (List Bool × ℕ)
      (List (List (ℕ × ℕ))) I_countingVerifierCanonicalStepBitStreams R_countingVerifierCanonicalStepBitStreams :=
  listFixedPrograms I_countingVerifierCanonicalStepBitStreams L_countingVerifierCanonicalStepBitStreams
    ((cellKinds problem.verifierMachine.tm palette).map
      (VerifierCanonicalStepFieldPostfix.cellProgram
        problem palette))

/-- The slot program writes the step bits of a slot. -/
@[simp] theorem slotProgram_run
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (source : List Bool) (slot : ℕ) :
    (slotProgram problem palette).run (source, slot) =
      (cellKinds problem.verifierMachine.tm palette).map
        (fun cell =>
          (VerifierCanonicalStepFieldPostfix.cellProgram
            problem palette cell).run (source, slot)) := by
  simp [slotProgram, List.map_map,
    Function.comp_def]

/-- Source-paid row-major physical cell streams. -/
noncomputable def cellProgram
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm) :
    Program (List Bool) (List (List (ℕ × ℕ))) B_countingVerifierCanonicalStepBitStreams R_countingVerifierCanonicalStepBitStreams := by
  let width : Program _ _ B_countingVerifierCanonicalStepBitStreams U_countingVerifierCanonicalStepBitStreams :=
    VerifierDimensionsProgram.sourcePolynomial
      problem.verifierStackPolynomial
  let slots : Program _ _ B_countingVerifierCanonicalStepBitStreams (listBitEncoding N_countingVerifierCanonicalStepBitStreams) :=
    unaryRange.comp width
  let source : Program _ _ B_countingVerifierCanonicalStepBitStreams B_countingVerifierCanonicalStepBitStreams := Program.identity B_countingVerifierCanonicalStepBitStreams
  let nested : Program _ _ B_countingVerifierCanonicalStepBitStreams S :=
    (retainedWordRow (slotProgram problem palette)).comp
      (source.fanout slots)
  exact (flattenFramedList L_countingVerifierCanonicalStepBitStreams).comp nested

/-- The cell program writes the streams of the predicted next-row cell bits. -/
@[simp] theorem cellProgram_run
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (source : List Bool) :
    (cellProgram problem palette).run source =
      ((List.range
        (problem.verifierStackPolynomial.eval source.length)).map
          (fun slot =>
            (cellKinds problem.verifierMachine.tm palette).map
              (fun cell =>
                (VerifierCanonicalStepFieldPostfix.cellProgram
                  problem palette cell).run
                    (source, slot)))).flatten := by
  simp [cellProgram, slotProgram_run]

/-- Physical source context with a fixed dummy slot for a label or
state bit printer. -/
noncomputable def sourceZero :
    Program (List Bool) (List Bool × ℕ) B_countingVerifierCanonicalStepBitStreams I_countingVerifierCanonicalStepBitStreams :=
  (Program.identity B_countingVerifierCanonicalStepBitStreams).fanout (constant B_countingVerifierCanonicalStepBitStreams N_countingVerifierCanonicalStepBitStreams 0)

/-- The program printing the head streams of the predicted next row. -/
noncomputable def headProgram
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm) :
    Program (List Bool) (List (List (ℕ × ℕ))) B_countingVerifierCanonicalStepBitStreams R_countingVerifierCanonicalStepBitStreams := by
  let labels : Program _ _ B_countingVerifierCanonicalStepBitStreams R_countingVerifierCanonicalStepBitStreams :=
    listFixedPrograms B_countingVerifierCanonicalStepBitStreams L_countingVerifierCanonicalStepBitStreams
      ((List.ofFn palette.label.symm).map
        (fun value =>
          (VerifierCanonicalStepFieldPostfix.labelProgram
            problem palette value).comp sourceZero))
  let states : Program _ _ B_countingVerifierCanonicalStepBitStreams R_countingVerifierCanonicalStepBitStreams :=
    listFixedPrograms B_countingVerifierCanonicalStepBitStreams L_countingVerifierCanonicalStepBitStreams
      ((List.ofFn palette.state.symm).map
        (fun value =>
          (VerifierCanonicalStepFieldPostfix.stateProgram
            problem palette value).comp sourceZero))
  exact (appendFramedList L_countingVerifierCanonicalStepBitStreams).comp
    (labels.fanout states)

/-- The head program writes the streams of the predicted next-row head bits. -/
@[simp] theorem headProgram_run
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (source : List Bool) :
    (headProgram problem palette).run source =
      (List.ofFn palette.label.symm).map
        (fun value =>
          (VerifierCanonicalStepFieldPostfix.labelProgram
            problem palette value).run (source, 0)) ++
      (List.ofFn palette.state.symm).map
        (fun value =>
          (VerifierCanonicalStepFieldPostfix.stateProgram
            problem palette value).run (source, 0)) := by
  simp [headProgram, sourceZero,
    Function.comp_def]

/-- Physical complete predicted-next-bit stream list. -/
noncomputable def program
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm) :
    Program (List Bool) (List (List (ℕ × ℕ))) B_countingVerifierCanonicalStepBitStreams R_countingVerifierCanonicalStepBitStreams :=
  (appendFramedList L_countingVerifierCanonicalStepBitStreams).comp
    ((headProgram problem palette).fanout
      (cellProgram problem palette))

/-- The program writes the streams of the complete predicted next row. -/
@[simp] theorem program_run
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (source : List Bool) :
    (program problem palette).run source =
      (headProgram problem palette).run source ++
        (cellProgram problem palette).run source := rfl

/-- Every physically generated term is the exact canonical
total-step bit formula in explicit row order. -/
theorem program_stepBitFormulas
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (source : List Bool) :
    (program problem palette).run source =
      (bitList problem.verifierMachine.tm palette
        (problem.verifierStackPolynomial.eval source.length)).map
        (fun bit =>
          (VerifierCanonicalTransitionSemantics.stepBit
            problem.verifierMachine.tm palette
            (problem.verifierStackPolynomial.eval source.length)
            bit).postfixTokens) := by
  let width := problem.verifierStackPolynomial.eval source.length
  rw [program_run, headProgram_run, cellProgram_run]
  change _ =
    (bitList problem.verifierMachine.tm palette width).map
      (fun bit =>
        (VerifierCanonicalTransitionSemantics.stepBit
          problem.verifierMachine.tm palette width
          bit).postfixTokens)
  rw [← List.map_coe_finRange_eq_range,
    List.map_map, ← List.ofFn_eq_map]
  unfold bitList
  unfold SymPlGH.Problem.TM2FiniteBitCoding.BitIndex at *
  rw [List.map_append, List.map_append,
    List.map_flatten]
  simp only [List.map_map, List.map_ofFn,
    Function.comp_def]
  simp_rw [VerifierCanonicalStepFieldPostfix.labelProgram_tokens,
    VerifierCanonicalStepFieldPostfix.stateProgram_tokens]
  congr 1
  congr 1
  congr 1
  funext slot
  apply List.map_congr_left
  intro cell _
  exact VerifierCanonicalStepFieldPostfix.cellProgram_tokens
    problem palette cell source slot

end SymPlGH.Problem.VerifierCanonicalStepBitStreams
