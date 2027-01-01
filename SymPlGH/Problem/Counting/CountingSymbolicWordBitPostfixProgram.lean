module

public import SymPlGH.Problem.Counting.CountingSymbolicPairedWordStreams
public import SymPlGH.Problem.Counting.CountingVerifierDimensionsProgram
public import SymPlGH.Complexity.Structured.FramedListSelect

/-!
# Physical indexed equality test of the symbolic paired input word

The source and witness-cell tests are first printed as framed streams.
A standard-TM2 indexed selector reads the requested binary position;
outside the word it returns the exact constant for the missing cell.
The verifier-specific client obtains the unary witness length from the
public source polynomial before invoking this selector.
-/

@[expose] public section

namespace SymPlGH.Problem.SymbolicWordBitPostfixProgram

open scoped Classical
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.BooleanExpression
open SymPlGH.Problem.SymbolicInputWord
open SymPlGH.Problem.SymbolicPairedWordStreams
open SymPlGH.Problem.SymbolicCellPostfixProgram

abbrev N_countingSymbolicWordBitPostfixProgram := natBitEncoding
abbrev U_countingSymbolicWordBitPostfixProgram := unaryNatBitEncoding
abbrev T_countingSymbolicWordBitPostfixProgram := prodBitEncoding N_countingSymbolicWordBitPostfixProgram N_countingSymbolicWordBitPostfixProgram
abbrev L_countingSymbolicWordBitPostfixProgram := listBitEncoding T_countingSymbolicWordBitPostfixProgram
abbrev R_countingSymbolicWordBitPostfixProgram := listBitEncoding L_countingSymbolicWordBitPostfixProgram
abbrev B_countingSymbolicWordBitPostfixProgram := bitstringEncoding
abbrev CountingSymbolicWordBitPostfixProgram.C := prodBitEncoding B_countingSymbolicWordBitPostfixProgram U_countingSymbolicWordBitPostfixProgram
open CountingSymbolicWordBitPostfixProgram
abbrev I_countingSymbolicWordBitPostfixProgram := prodBitEncoding C N_countingSymbolicWordBitPostfixProgram
abbrev CountingSymbolicWordBitPostfixProgram.J := prodBitEncoding B_countingSymbolicWordBitPostfixProgram N_countingSymbolicWordBitPostfixProgram

/-- Exact default postfix constant for a missing word cell. -/
def missingToken
    {α : Type} (target : Option α) : List (ℕ × ℕ) :=
  if target.isNone then [(1, 0)] else [(0, 0)]

/-- The missing token is the equality formula of the absent cell. -/
theorem missingToken_optional
    {α : Type} [DecidableEq α]
    (target : Option α) {inputs : ℕ} :
    missingToken target =
      (optionalEqualFormula
        (none : Option (Cell α inputs)) target).postfixTokens := by
  cases target <;> rfl

/-- Input packet: source word, unary witness length, binary cell
index. The selected stream is a literal physical TM2 output. -/
noncomputable def program
    {α : Type} [DecidableEq α]
    (alphabet : Alphabet → α)
    (target : Option α) :
    Program ((List Bool × ℕ) × ℕ)
      (List (ℕ × ℕ)) I_countingSymbolicWordBitPostfixProgram L_countingSymbolicWordBitPostfixProgram := by
  let context : Program _ _ I_countingSymbolicWordBitPostfixProgram C := projectFirst C N_countingSymbolicWordBitPostfixProgram
  let index : Program _ _ I_countingSymbolicWordBitPostfixProgram N_countingSymbolicWordBitPostfixProgram := projectSecond C N_countingSymbolicWordBitPostfixProgram
  let streams : Program _ _ I_countingSymbolicWordBitPostfixProgram R_countingSymbolicWordBitPostfixProgram :=
    (SymbolicPairedWordStreams.program alphabet target).comp
      context
  exact (selectFramedListGetD L_countingSymbolicWordBitPostfixProgram
    (missingToken target)).comp
      (index.fanout streams)

/-- The bit postfix program writes the indexed equality test of the paired input word. -/
@[simp] theorem program_run
    {α : Type} [DecidableEq α]
    (alphabet : Alphabet → α)
    (target : Option α)
    (source : List Bool) (witnessLength index : ℕ) :
    (program alphabet target).run
        ((source, witnessLength), index) =
      ((SymbolicPairedWordStreams.program alphabet target).run
        (source, witnessLength))[index]?.getD
          (missingToken target) := by
  simp [program]

/-- Exact typed `wordBit` postfix stream, including the blank case. -/
theorem program_wordBit
    {α : Type} [DecidableEq α]
    (alphabet : Alphabet → α)
    (target : Option α)
    (source : List Bool) (witnessLength index : ℕ) :
    (program alphabet target).run
        ((source, witnessLength), index) =
      (wordBit
        ((pairedCells source witnessLength).map
          (Cell.map alphabet))
        index target).postfixTokens := by
  rw [program_run,
    SymbolicPairedWordStreams.program_pairedCells]
  simp only [wordBit, List.getElem?_map]
  cases hcell : (pairedCells source witnessLength)[index]? with
  | none =>
      simpa [hcell] using
        (missingToken_optional target
          (inputs := witnessLength))
  | some cell =>
      simp

/-- A verifier-specific source-and-index program. The witness count
is evaluated in unary from the public source's physical length. -/
noncomputable def verifierProgram
    (problem : CountingProblem)
    (target : Option
      (problem.verifierMachine.tm.Γ
        problem.verifierMachine.tm.k₀)) :
    Program (List Bool × ℕ)
      (List (ℕ × ℕ)) J L_countingSymbolicWordBitPostfixProgram := by
  let source : Program _ _ J B_countingSymbolicWordBitPostfixProgram := projectFirst B_countingSymbolicWordBitPostfixProgram N_countingSymbolicWordBitPostfixProgram
  let index : Program _ _ J N_countingSymbolicWordBitPostfixProgram := projectSecond B_countingSymbolicWordBitPostfixProgram N_countingSymbolicWordBitPostfixProgram
  let witnessLength : Program _ _ J U_countingSymbolicWordBitPostfixProgram :=
    (VerifierDimensionsProgram.sourcePolynomial
      problem.witnessLength).comp source
  let context : Program _ _ J C :=
    source.fanout witnessLength
  letI : DecidableEq
      (problem.verifierMachine.tm.Γ
        problem.verifierMachine.tm.k₀) := Classical.decEq _
  exact (program
    problem.verifierMachine.inputAlphabet.invFun
      target).comp (context.fanout index)

/-- The verifier program at `index` returns the postfix tokens of the word bit at `index` of the
    verifier's input cells. -/
theorem verifierProgram_wordBit
    (problem : CountingProblem)
    (target : Option
      (problem.verifierMachine.tm.Γ
        problem.verifierMachine.tm.k₀))
    (source : List Bool) (index : ℕ) :
    (verifierProgram problem target).run
        (source, index) =
      (wordBit
        (machineInputCells problem.verifierMachine.tm
          problem.verifierMachine.inputAlphabet.invFun
          source
          (problem.witnessLength.eval source.length))
        index target).postfixTokens := by
  letI : DecidableEq
      (problem.verifierMachine.tm.Γ
        problem.verifierMachine.tm.k₀) := Classical.decEq _
  simpa [verifierProgram,
    machineInputCells] using
    (program_wordBit
      problem.verifierMachine.inputAlphabet.invFun
      target source
      (problem.witnessLength.eval source.length) index)

end SymPlGH.Problem.SymbolicWordBitPostfixProgram
