module

public import SymPlGH.Problem.Counting.CountingBooleanPostfixConjunction
public import SymPlGH.Problem.Counting.CountingTM2WholeTableauFormula

/-!
# Physical assembly of the complete tableau formula's postfix stream

The outer formula joins the initial relation, finite conjunction of
adjacent-row relations, and final target relation. This standard-TM2
assembler takes their framed postfix streams and emits exactly the
token stream of the whole-tableau Boolean expression.

The local streams are inputs.
-/

@[expose] public section

namespace SymPlGH.Problem.WholeTableauPostfixAssembler

open SymPlGH.Statement
open SymPlGH.Problem.BooleanExpression
open SymPlGH.Complexity.Structured

abbrev CountingWholeTableauPostfixAssembler.N := natBitEncoding
open CountingWholeTableauPostfixAssembler
abbrev CountingWholeTableauPostfixAssembler.T := prodBitEncoding N N
abbrev CountingWholeTableauPostfixAssembler.L := listBitEncoding T
abbrev CountingWholeTableauPostfixAssembler.R := listBitEncoding L
abbrev CountingWholeTableauPostfixAssembler.I := prodBitEncoding (prodBitEncoding L R) L

/-- Initial stream, list of transition streams, and final stream. -/
abbrev Packet := (List (ℕ × ℕ) ×
  List (List (ℕ × ℕ))) × List (ℕ × ℕ)

/-- Exact numerical stream assembled by the physical program. -/
def tokens (packet : Packet) : List (ℕ × ℕ) :=
  packet.1.1 ++
    PostfixConjunction.assembledTokens packet.1.2 ++
      packet.2 ++ [(4, 0), (4, 0)]

/-- Standard-TM2 physical assembly from the three supplied pieces. -/
noncomputable def program :
    Program Packet (List (ℕ × ℕ)) I L := by
  let head : Program _ _ I (prodBitEncoding L R) :=
    projectFirst (prodBitEncoding L R) L
  let initial : Program _ _ I L :=
    (projectFirst L R).comp head
  let terms : Program _ _ I R :=
    (projectSecond L R).comp head
  let final : Program _ _ I L :=
    projectSecond (prodBitEncoding L R) L
  let transition : Program _ _ I L :=
    PostfixConjunction.program.comp terms
  let firstJoin : Program _ _ I L :=
    (appendFramedList T).comp
      (initial.fanout transition)
  let secondJoin : Program _ _ I L :=
    (appendFramedList T).comp
      (firstJoin.fanout final)
  let ending : Program _ _ I L :=
    constant I L [(4, 0), (4, 0)]
  exact ((appendFramedList T).comp
    (secondJoin.fanout ending)).transport
      tokens (by
        intro packet
        simp [tokens, secondJoin, firstJoin,
          initial, transition, terms, final,
          head, ending, List.append_assoc])

/-- The assembler writes the postfix tokens of the complete tableau formula. -/
@[simp] theorem program_run (packet : Packet) :
    program.run packet = tokens packet := rfl

/-- The physical assembler agrees with the exact recursive outer
Boolean-expression syntax. -/
theorem program_conjunction
    {inputs : ℕ}
    (initial final : BooleanExpression inputs)
    (terms : List (BooleanExpression inputs)) :
    program.run
        ((initial.postfixTokens,
          terms.map BooleanExpression.postfixTokens),
          final.postfixTokens) =
      (BooleanExpression.conj initial
        (BooleanExpression.conj
          (BooleanExpression.bigAnd terms)
          final)).postfixTokens := by
  rw [program_run]
  simp [tokens, PostfixConjunction.postfixTokens_bigAnd,
    BooleanExpression.postfixTokens,
    List.append_assoc]

/-- Supplied local streams assemble into the exact token stream of
the complete TM2 verifier tableau formula. -/
theorem program_formula
    (tm : Turing.FinTM2)
    (alphabet : Alphabet → tm.Γ tm.k₀)
    (source : List Bool) (witnessLength time width : ℕ)
    (target : tm.Cfg) :
    program.run
      ((((SymPlGH.Problem.TM2InitialRelationCircuit.initialRelationFormula
          tm alphabet source witnessLength width).reindex
            (SymPlGH.Problem.TableauBitIndex.initialMap
              witnessLength time
              (SymPlGH.Problem.TM2TransitionRelationCircuit.rowBits
                tm width))).postfixTokens,
        (SymPlGH.Problem.TM2WholeTableauFormula.transitionTerms
          tm witnessLength time width).map
          BooleanExpression.postfixTokens),
        ((SymPlGH.Problem.TM2TargetRowCircuit.targetFormula
          tm width target).reindex
            (SymPlGH.Problem.TableauBitIndex.finalMap
              witnessLength time
              (SymPlGH.Problem.TM2TransitionRelationCircuit.rowBits
                tm width))).postfixTokens) =
      (SymPlGH.Problem.TM2WholeTableauFormula.formula
        tm alphabet source witnessLength time width
          target).postfixTokens := by
  exact program_conjunction _ _ _

end SymPlGH.Problem.WholeTableauPostfixAssembler
