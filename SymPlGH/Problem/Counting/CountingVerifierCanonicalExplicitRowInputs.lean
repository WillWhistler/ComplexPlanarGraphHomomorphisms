module

public import SymPlGH.Problem.Counting.CountingVerifierCanonicalInitialBitStreams
public import SymPlGH.Problem.Counting.CountingVerifierCanonicalCellRows

/-!
# Physical row-input streams in explicit canonical bit order

The label and state wires have fixed numeric offsets. Cell wires are
printed by the checked variable-slot arithmetic client. This program
produces one input-token stream per entry of the explicit canonical
bit list, in exactly that order, from the public source word.
-/

@[expose] public section

namespace SymPlGH.Problem.VerifierCanonicalExplicitRowInputs

open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.TM2CanonicalBitIndex
open SymPlGH.Problem.VerifierCanonicalCellRows
open SymPlGH.Problem.VerifierCanonicalInitialBitStreams

abbrev N_countingVerifierCanonicalExplicitRowInputs := natBitEncoding
abbrev T_countingVerifierCanonicalExplicitRowInputs := prodBitEncoding N_countingVerifierCanonicalExplicitRowInputs N_countingVerifierCanonicalExplicitRowInputs
abbrev L_countingVerifierCanonicalExplicitRowInputs := listBitEncoding T_countingVerifierCanonicalExplicitRowInputs
abbrev R_countingVerifierCanonicalExplicitRowInputs := listBitEncoding L_countingVerifierCanonicalExplicitRowInputs
abbrev B_countingVerifierCanonicalExplicitRowInputs := bitstringEncoding

/-- Fixed label and state input-wire streams. -/
noncomputable def headProgram
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm) :
    Program (List Bool) (List (List (ℕ × ℕ))) B_countingVerifierCanonicalExplicitRowInputs R_countingVerifierCanonicalExplicitRowInputs := by
  let labels : Program _ _ B_countingVerifierCanonicalExplicitRowInputs R_countingVerifierCanonicalExplicitRowInputs :=
    listFixedPrograms B_countingVerifierCanonicalExplicitRowInputs L_countingVerifierCanonicalExplicitRowInputs
      ((List.ofFn palette.label.symm).map
        (fun label => constant B_countingVerifierCanonicalExplicitRowInputs L_countingVerifierCanonicalExplicitRowInputs
          [(2, (palette.label label).val)]))
  let states : Program _ _ B_countingVerifierCanonicalExplicitRowInputs R_countingVerifierCanonicalExplicitRowInputs :=
    listFixedPrograms B_countingVerifierCanonicalExplicitRowInputs L_countingVerifierCanonicalExplicitRowInputs
      ((List.ofFn palette.state.symm).map
        (fun state => constant B_countingVerifierCanonicalExplicitRowInputs L_countingVerifierCanonicalExplicitRowInputs
          [(2, palette.labelCount +
            (palette.state state).val)]))
  exact (appendFramedList L_countingVerifierCanonicalExplicitRowInputs).comp
    (labels.fanout states)

/-- The head program writes the row-input streams of the head fields. -/
@[simp] theorem headProgram_run
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (source : List Bool) :
    (headProgram problem palette).run source =
      (List.ofFn palette.label.symm).map
        (fun label => [(2, (palette.label label).val)]) ++
      (List.ofFn palette.state.symm).map
        (fun state =>
          [(2, palette.labelCount +
            (palette.state state).val)]) := by
  simp [headProgram, Function.comp_def]

/-- Complete direct physical row-input stream list. -/
noncomputable def program
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm) :
    Program (List Bool) (List (List (ℕ × ℕ))) B_countingVerifierCanonicalExplicitRowInputs R_countingVerifierCanonicalExplicitRowInputs :=
  (appendFramedList L_countingVerifierCanonicalExplicitRowInputs).comp
    ((headProgram problem palette).fanout
      (sourceCellInputs problem palette))

/-- The program writes the row-input streams in explicit canonical bit order. -/
@[simp] theorem program_run
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (source : List Bool) :
    (program problem palette).run source =
      (headProgram problem palette).run source ++
        (sourceCellInputs problem palette).run source := rfl

/-- Every physical stream is the typed one-hot input token of the
corresponding explicit canonical bit. -/
theorem program_bitList
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (source : List Bool) :
    (program problem palette).run source =
      (bitList problem.verifierMachine.tm palette
        (problem.verifierStackPolynomial.eval source.length)).map
        (fun bit =>
          [(2, (palette.wire
            (problem.verifierStackPolynomial.eval source.length)
            bit).val)]) := by
  let width := problem.verifierStackPolynomial.eval source.length
  rw [program_run, headProgram_run,
    sourceCellInputs_run]
  change _ =
    (bitList problem.verifierMachine.tm palette width).map
      (fun bit => [(2, (palette.wire width bit).val)])
  rw [← List.map_coe_finRange_eq_range,
    List.map_map, ← List.ofFn_eq_map]
  unfold bitList
  unfold SymPlGH.Problem.TM2FiniteBitCoding.BitIndex at *
  rw [List.map_append, List.map_append,
    List.map_flatten]
  simp only [List.map_map, List.map_ofFn,
    Function.comp_def]
  simp [Palette.wire_label_val,
    Palette.wire_state_val,
    Palette.wire_cell_val]
  dsimp [width]
  simp [CountingProblem.verifierStackPolynomial_eval,
    CountingProblem.verifierInputPolynomial_eval]

end SymPlGH.Problem.VerifierCanonicalExplicitRowInputs
