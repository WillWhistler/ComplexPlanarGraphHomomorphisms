module

public import SymPlGH.Bridge.Challenge.ChallengeAlphabetDecodeTotal
public import SymPlGH.Complexity.TM2.FiniteDFA

/-!
# Finite-state checks on raw three-bit statement words

A total raw-bit scan is composed with a linear finite-state evaluator. The
result checks any fixed alphabet grammar at standard polynomial bit cost on
all raw Boolean inputs.
-/

@[expose] public section

namespace SymPlGH.Bridge.AlphabetDecodeMachine

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {State : Type} [Fintype State]

/-- Running a finite automaton on the decoded three-bit symbols is computable in polynomial time. -/
noncomputable def rawAlphabetDfaPolytimeWitness
    (transition : State → SymPlGH.Statement.Alphabet → State)
    (start : State) (accept : State → Bool) :
    Turing.TM2ComputableInPolyTime
      bitstringEncoding.encode boolBitEncoding.encode
      (fun bits => accept
        (TM2DFA.evalFrom transition start (decodeRawTriples bits))) := by
  have hfirst : Nonempty (Turing.TM2ComputableInPolyTime
      bitstringEncoding.encode
      (id : List SymPlGH.Statement.Alphabet →
        List SymPlGH.Statement.Alphabet)
      decodeRawTriples) := ⟨decodeRawTriplesPolytimeWitness⟩
  have hsecond : Nonempty (Turing.TM2ComputableInPolyTime
      (id : List SymPlGH.Statement.Alphabet →
        List SymPlGH.Statement.Alphabet)
      boolBitEncoding.encode
      (fun word => accept (TM2DFA.evalFrom transition start word))) :=
    ⟨TM2DFA.polytimeWitness transition start accept⟩
  have combined := TM2OutputSize.comp_polytime_witnesses
    hfirst hsecond
  exact Classical.choice combined

/-- The polynomial-time program sending `bits` to `accept (TM2DFA.evalFrom transition start
    (decodeRawTriples bits))`. -/
noncomputable def rawAlphabetDfaProgram
    (transition : State → SymPlGH.Statement.Alphabet → State)
    (start : State) (accept : State → Bool) :
    Program (List Bool) Bool
      bitstringEncoding boolBitEncoding :=
  Program.ofPolytime bitstringEncoding boolBitEncoding
    (fun bits => accept
      (TM2DFA.evalFrom transition start (decodeRawTriples bits)))
    ⟨rawAlphabetDfaPolytimeWitness transition start accept⟩

/-- The automaton program accepts exactly when the automaton reaches an accepting state. -/
@[simp] theorem rawAlphabetDfaProgram_run
    (transition : State → SymPlGH.Statement.Alphabet → State)
    (start : State) (accept : State → Bool)
    (bits : List Bool) :
    (rawAlphabetDfaProgram transition start accept).run bits =
      accept (TM2DFA.evalFrom transition start
        (decodeRawTriples bits)) := rfl

end SymPlGH.Bridge.AlphabetDecodeMachine
