module

public import SymPlGH.Problem.Counting.CountingVerifierCanonicalInitialCellRows

/-!
# Physical streams for every canonical initial-row bit

The fixed label and state sectors precede the source-paid stack-cell
sector. Their explicit ordered bit list is used as the syntax of a new
canonical initial relation; it avoids asking a finite machine to
compute any width-specific choice of enumeration.
-/

@[expose] public section

namespace SymPlGH.Problem.VerifierCanonicalInitialBitStreams

open scoped Classical
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.TM2FiniteBitCoding
open SymPlGH.Problem.TM2CanonicalBitIndex
open SymPlGH.Problem.VerifierCanonicalCellRows
open SymPlGH.Problem.VerifierCanonicalInitialCellRows
open SymPlGH.Problem.SymbolicCellPostfixProgram

abbrev N_countingVerifierCanonicalInitialBitStreams := natBitEncoding
abbrev T_countingVerifierCanonicalInitialBitStreams := prodBitEncoding N_countingVerifierCanonicalInitialBitStreams N_countingVerifierCanonicalInitialBitStreams
abbrev L_countingVerifierCanonicalInitialBitStreams := listBitEncoding T_countingVerifierCanonicalInitialBitStreams
abbrev R_countingVerifierCanonicalInitialBitStreams := listBitEncoding L_countingVerifierCanonicalInitialBitStreams
abbrev B_countingVerifierCanonicalInitialBitStreams := bitstringEncoding

/-- Explicit fixed-sector then slot-major cell order for all public
one-hot bits of a verifier row. -/
def bitList
    (tm : Turing.FinTM2) (palette : Palette tm)
    (width : ℕ) : List (BitIndex tm width) :=
  ((List.ofFn palette.label.symm).map Sum.inl) ++
    ((List.ofFn palette.state.symm).map
      (fun state => Sum.inr (Sum.inl state))) ++
    (List.ofFn (fun slot : Fin width =>
      (cellKinds tm palette).map
        (fun cell => Sum.inr (Sum.inr
          ⟨cell.1, slot, cell.2⟩)))).flatten

/-- The complete explicit list has the canonical one-row input
dimension. -/
theorem bitList_length
    (tm : Turing.FinTM2) (palette : Palette tm)
    (width : ℕ) :
    (bitList tm palette width).length =
      palette.dimension width := by
  unfold bitList Palette.dimension
  unfold TM2FiniteBitCoding.BitIndex at *
  rw [List.length_append, List.length_append]
  simp only [List.length_ofFn,
    List.length_flatten, List.map_ofFn,
    List.sum_ofFn]
  simp
  omega

/-- Constant stream for one initial program-label bit. -/
noncomputable def labelToken
    (tm : Turing.FinTM2) (label : Option tm.Λ) :
    List (ℕ × ℕ) :=
  boolToken (decide (some tm.main = label))

/-- Constant stream for one initial internal-state bit. -/
noncomputable def stateToken
    (tm : Turing.FinTM2) (state : tm.σ) :
    List (ℕ × ℕ) :=
  boolToken (decide (tm.initialState = state))

/-- Physically print the fixed label/state prefix. -/
noncomputable def headProgram
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm) :
    Program (List Bool) (List (List (ℕ × ℕ))) B_countingVerifierCanonicalInitialBitStreams R_countingVerifierCanonicalInitialBitStreams := by
  let tm := problem.verifierMachine.tm
  let labels : Program _ _ B_countingVerifierCanonicalInitialBitStreams R_countingVerifierCanonicalInitialBitStreams :=
    listFixedPrograms B_countingVerifierCanonicalInitialBitStreams L_countingVerifierCanonicalInitialBitStreams
      ((List.ofFn palette.label.symm).map
        (fun label => constant B_countingVerifierCanonicalInitialBitStreams L_countingVerifierCanonicalInitialBitStreams (labelToken tm label)))
  let states : Program _ _ B_countingVerifierCanonicalInitialBitStreams R_countingVerifierCanonicalInitialBitStreams :=
    listFixedPrograms B_countingVerifierCanonicalInitialBitStreams L_countingVerifierCanonicalInitialBitStreams
      ((List.ofFn palette.state.symm).map
        (fun state => constant B_countingVerifierCanonicalInitialBitStreams L_countingVerifierCanonicalInitialBitStreams (stateToken tm state)))
  exact (appendFramedList L_countingVerifierCanonicalInitialBitStreams).comp
    (labels.fanout states)

/-- The head program writes the initial-row streams of the head fields. -/
@[simp] theorem headProgram_run
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (source : List Bool) :
    (headProgram problem palette).run source =
      (List.ofFn palette.label.symm).map
        (labelToken problem.verifierMachine.tm) ++
      (List.ofFn palette.state.symm).map
        (stateToken problem.verifierMachine.tm) := by
  simp [headProgram, Function.comp_def]

/-- Actual source-to-stream program for every initial row bit. -/
noncomputable def program
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm) :
    Program (List Bool) (List (List (ℕ × ℕ))) B_countingVerifierCanonicalInitialBitStreams R_countingVerifierCanonicalInitialBitStreams :=
  (appendFramedList L_countingVerifierCanonicalInitialBitStreams).comp
    ((headProgram problem palette).fanout
      (VerifierCanonicalInitialCellRows.program
        problem palette))

/-- The program writes the streams of every canonical initial-row bit. -/
@[simp] theorem program_run
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (source : List Bool) :
    (program problem palette).run source =
      (headProgram problem palette).run source ++
        (VerifierCanonicalInitialCellRows.program
          problem palette).run source := rfl

/-- The label token is the initial bit formula of the label. -/
theorem labelToken_initialBit
    (tm : Turing.FinTM2)
    (alphabet : Alphabet → tm.Γ tm.k₀)
    (source : List Bool) (witnessLength width : ℕ)
    (label : Option tm.Λ) :
    labelToken tm label =
      (TM2InitialRowFormula.initialBitFormula
        tm alphabet source witnessLength width
        (.inl label)).postfixTokens := by
  change boolToken (decide (some tm.main = label)) =
    (SymPlGH.Problem.TM2InitialRowFormula.initialBitFormula
      tm alphabet source witnessLength width
      (.inl label)).postfixTokens
  cases h : decide (some tm.main = label) <;>
    simp [boolToken,
      TM2InitialRowFormula.initialBitFormula, h]
  all_goals rfl

/-- The state token is the initial bit formula of the state. -/
theorem stateToken_initialBit
    (tm : Turing.FinTM2)
    (alphabet : Alphabet → tm.Γ tm.k₀)
    (source : List Bool) (witnessLength width : ℕ)
    (state : tm.σ) :
    stateToken tm state =
      (TM2InitialRowFormula.initialBitFormula
        tm alphabet source witnessLength width
        (.inr (.inl state))).postfixTokens := by
  cases h : decide (tm.initialState = state) <;>
    simp [stateToken, boolToken,
      TM2InitialRowFormula.initialBitFormula, h]
  all_goals rfl

/-- The physical source printer matches the typed initial-bit
formula streams in the explicit canonical order. -/
theorem program_initialBitFormulas
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (source : List Bool) :
    (program problem palette).run source =
      (bitList problem.verifierMachine.tm palette
        (problem.verifierStackPolynomial.eval source.length)).map
        (fun bit =>
          (TM2InitialRowFormula.initialBitFormula
            problem.verifierMachine.tm
            problem.verifierMachine.inputAlphabet.invFun
            source
            (problem.witnessLength.eval source.length)
            (problem.verifierStackPolynomial.eval source.length)
            bit).postfixTokens) := by
  rw [program_run, headProgram_run,
    VerifierCanonicalInitialCellRows.program_initialCellFormulas]
  unfold bitList
  unfold TM2FiniteBitCoding.BitIndex at *
  rw [List.map_append, List.map_append,
    List.map_flatten]
  simp only [List.map_map, List.map_ofFn,
    Function.comp_def]
  simp_rw [labelToken_initialBit
    problem.verifierMachine.tm
    problem.verifierMachine.inputAlphabet.invFun
    source
    (problem.witnessLength.eval source.length)
    (problem.verifierStackPolynomial.eval source.length),
    stateToken_initialBit
      problem.verifierMachine.tm
      problem.verifierMachine.inputAlphabet.invFun
      source
      (problem.witnessLength.eval source.length)
      (problem.verifierStackPolynomial.eval source.length)]

end SymPlGH.Problem.VerifierCanonicalInitialBitStreams
