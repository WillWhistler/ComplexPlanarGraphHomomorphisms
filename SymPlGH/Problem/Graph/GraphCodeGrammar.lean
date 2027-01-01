module

public import SymPlGH.Bridge.Challenge.ChallengeAlphabetDFAProgram
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Encoding.Natural
public import SymPlGH.Complexity.Structured.FramedListAllBool
public import SymPlGH.Complexity.Structured.OfPolytime
public import SymPlGH.Complexity.Structured.OptionSome
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.Constant
public import SymPlGH.Problem.ReplayGuardedAdaptiveReduction

/-!
# Costed public graph-code recognition and decoding

The finite-state grammar tracks the unary vertex count, ordered endpoint
pairs, and canonical little-endian endpoint endings. A separate three-phase
check rejects incomplete trailing symbol codes. Acceptance is proved
exactly equivalent to being a public graph-code encoding. A conditional
copy/tag machine then gives the total standard-TM2 decoder used by the
adaptive hardness bridge.
-/

@[expose] public section

namespace PlanarCounting.Statement

open SymPlGH
open SymPlGH.Bridge
open SymPlGH.Bridge.AlphabetDecodeMachine
open SymPlGH.Complexity.TM2DFA
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- The phases of the graph-code recognizer. -/
inductive GraphCodePhase
  | start
  | vertices
  | listOpen
  | listBody
  | edgeOpen
  | leftEmpty
  | leftFalse
  | leftTrue
  | rightEmpty
  | rightFalse
  | rightTrue
  | outerClose
  | accept
  | reject
  deriving DecidableEq

instance : Fintype GraphCodePhase where
  elems := {.start, .vertices, .listOpen, .listBody, .edgeOpen,
    .leftEmpty, .leftFalse, .leftTrue, .rightEmpty, .rightFalse,
    .rightTrue, .outerClose, .accept, .reject}
  complete phase := by cases phase <;> simp

/-- The transition of the graph-code recognizer. -/
def graphCodePhaseStep : GraphCodePhase → Alphabet → GraphCodePhase
  | .start, .bra => .vertices
  | .vertices, .bit true => .vertices
  | .vertices, .comma => .listOpen
  | .listOpen, .bra => .listBody
  | .listBody, .ket => .outerClose
  | .listBody, .comma => .edgeOpen
  | .edgeOpen, .bra => .leftEmpty
  | .leftEmpty, .comma => .rightEmpty
  | .leftEmpty, .bit false => .leftFalse
  | .leftEmpty, .bit true => .leftTrue
  | .leftFalse, .bit false => .leftFalse
  | .leftFalse, .bit true => .leftTrue
  | .leftTrue, .bit false => .leftFalse
  | .leftTrue, .bit true => .leftTrue
  | .leftTrue, .comma => .rightEmpty
  | .rightEmpty, .ket => .listBody
  | .rightEmpty, .bit false => .rightFalse
  | .rightEmpty, .bit true => .rightTrue
  | .rightFalse, .bit false => .rightFalse
  | .rightFalse, .bit true => .rightTrue
  | .rightTrue, .bit false => .rightFalse
  | .rightTrue, .bit true => .rightTrue
  | .rightTrue, .ket => .listBody
  | .outerClose, .ket => .accept
  | _, _ => .reject

/-- The accepting phase of the recognizer. -/
def graphCodePhaseAccept (phase : GraphCodePhase) : Bool :=
  phase == .accept

/-- The program recognizing public graph-code words. -/
noncomputable def graphCodeGrammarProgram :=
  SymPlGH.Bridge.AlphabetDecodeMachine.rawAlphabetDfaProgram
    graphCodePhaseStep .start graphCodePhaseAccept

/-- In the vertex phase, a one bit keeps the grammar in the vertex phase. -/
@[simp] theorem graphCodePhaseStep_vertices_true :
    graphCodePhaseStep .vertices (.bit true) = .vertices := rfl

private theorem eval_positive_left
    (phase : GraphCodePhase)
    (hphase : phase = .leftEmpty ∨ phase = .leftFalse ∨
      phase = .leftTrue)
    (number : PosNum) :
    evalFrom graphCodePhaseStep phase
      ((Computability.encodePosNum number).map Computability.Γ'.bit) =
      .leftTrue := by
  induction number generalizing phase with
  | one =>
      rcases hphase with rfl | rfl | rfl <;>
        rfl
  | bit0 number ih =>
      have hstep : graphCodePhaseStep phase (.bit false) =
          .leftFalse := by
        rcases hphase with rfl | rfl | rfl <;> rfl
      simpa [Computability.encodePosNum,
        evalFrom, hstep] using ih .leftFalse (Or.inr (Or.inl rfl))
  | bit1 number ih =>
      have hstep : graphCodePhaseStep phase (.bit true) =
          .leftTrue := by
        rcases hphase with rfl | rfl | rfl <;> rfl
      simpa [Computability.encodePosNum,
        evalFrom, hstep] using ih .leftTrue (Or.inr (Or.inr rfl))

private theorem eval_positive_right
    (phase : GraphCodePhase)
    (hphase : phase = .rightEmpty ∨ phase = .rightFalse ∨
      phase = .rightTrue)
    (number : PosNum) :
    evalFrom graphCodePhaseStep phase
      ((Computability.encodePosNum number).map Computability.Γ'.bit) =
      .rightTrue := by
  induction number generalizing phase with
  | one =>
      rcases hphase with rfl | rfl | rfl <;>
        rfl
  | bit0 number ih =>
      have hstep : graphCodePhaseStep phase (.bit false) =
          .rightFalse := by
        rcases hphase with rfl | rfl | rfl <;> rfl
      simpa [Computability.encodePosNum,
        evalFrom, hstep] using ih .rightFalse (Or.inr (Or.inl rfl))
  | bit1 number ih =>
      have hstep : graphCodePhaseStep phase (.bit true) =
          .rightTrue := by
        rcases hphase with rfl | rfl | rfl <;> rfl
      simpa [Computability.encodePosNum,
        evalFrom, hstep] using ih .rightTrue (Or.inr (Or.inr rfl))

private theorem eval_nat_left (number : ℕ) :
    evalFrom graphCodePhaseStep .leftEmpty
      ((Computability.encodeNat number).map Computability.Γ'.bit) =
        .leftEmpty ∨
    evalFrom graphCodePhaseStep .leftEmpty
      ((Computability.encodeNat number).map Computability.Γ'.bit) =
        .leftTrue := by
  unfold Computability.encodeNat
  cases h : (number : Num) with
  | zero =>
      simp [Computability.encodeNum, evalFrom]
  | pos positive =>
      right
      simpa [Computability.encodeNum, h] using
        eval_positive_left .leftEmpty (Or.inl rfl) positive

private theorem eval_nat_right (number : ℕ) :
    evalFrom graphCodePhaseStep .rightEmpty
      ((Computability.encodeNat number).map Computability.Γ'.bit) =
        .rightEmpty ∨
    evalFrom graphCodePhaseStep .rightEmpty
      ((Computability.encodeNat number).map Computability.Γ'.bit) =
        .rightTrue := by
  unfold Computability.encodeNat
  cases h : (number : Num) with
  | zero =>
      simp [Computability.encodeNum, evalFrom]
  | pos positive =>
      right
      simpa [Computability.encodeNum, h] using
        eval_positive_right .rightEmpty (Or.inl rfl) positive

private theorem evalFrom_append
    (phase : GraphCodePhase)
    (first second : List Alphabet) :
    evalFrom graphCodePhaseStep phase (first ++ second) =
      evalFrom graphCodePhaseStep
        (evalFrom graphCodePhaseStep phase first) second := by
  simp [evalFrom, List.foldl_append]

private theorem eval_edge (source target : ℕ) :
    evalFrom graphCodePhaseStep .listBody
      (.comma :: encodePair encodeNat encodeNat (source, target)) =
      .listBody := by
  have hleft :
      graphCodePhaseStep
        (evalFrom graphCodePhaseStep .leftEmpty
          (encodeNat source)) .comma = .rightEmpty := by
    rcases eval_nat_left source with h | h <;>
      change graphCodePhaseStep
        (evalFrom graphCodePhaseStep .leftEmpty
          ((Computability.encodeNat source).map
            Computability.Γ'.bit)) .comma = .rightEmpty <;>
      rw [h] <;> rfl
  have hright :
      graphCodePhaseStep
        (evalFrom graphCodePhaseStep .rightEmpty
          (encodeNat target)) .ket = .listBody := by
    rcases eval_nat_right target with h | h <;>
      simp only [encodeNat, h, graphCodePhaseStep]
  calc
    evalFrom graphCodePhaseStep .listBody
        (.comma :: encodePair encodeNat encodeNat (source, target)) =
      evalFrom graphCodePhaseStep .leftEmpty
        (encodeNat source ++ .comma ::
          (encodeNat target ++ [.ket])) := by
            simp [encodePair, evalFrom, graphCodePhaseStep,
              List.foldl_append, List.append_assoc]
    _ = evalFrom graphCodePhaseStep
        (evalFrom graphCodePhaseStep .leftEmpty (encodeNat source))
        (.comma :: (encodeNat target ++ [.ket])) :=
      evalFrom_append _ _ _
    _ = evalFrom graphCodePhaseStep .rightEmpty
        (encodeNat target ++ [.ket]) := by
      change evalFrom graphCodePhaseStep
        (graphCodePhaseStep
          (evalFrom graphCodePhaseStep .leftEmpty
            (encodeNat source)) .comma)
        (encodeNat target ++ [.ket]) = _
      rw [hleft]
    _ = evalFrom graphCodePhaseStep
        (evalFrom graphCodePhaseStep .rightEmpty (encodeNat target))
        [.ket] := evalFrom_append _ _ _
    _ = .listBody := by
      change graphCodePhaseStep
        (evalFrom graphCodePhaseStep .rightEmpty
          (encodeNat target)) .ket = .listBody
      exact hright

private theorem eval_edgeListBody (edges : List (ℕ × ℕ)) :
    evalFrom graphCodePhaseStep .listBody
      (edgeListBody edges) = .listBody := by
  induction edges with
  | nil => rfl
  | cons edge edges ih =>
      rcases edge with ⟨source, target⟩
      change evalFrom graphCodePhaseStep .listBody
        ((.comma :: encodePair encodeNat encodeNat
          (source, target)) ++ edgeListBody edges) = .listBody
      rw [evalFrom_append, eval_edge, ih]

private theorem eval_unary (vertices : ℕ) :
    evalFrom graphCodePhaseStep .vertices
      (encodeUnaryNat vertices) = .vertices := by
  induction vertices with
  | zero => rfl
  | succ vertices ih =>
      change evalFrom graphCodePhaseStep .vertices
        (.bit true :: encodeUnaryNat vertices) = .vertices
      simpa [evalFrom, graphCodePhaseStep] using ih

private theorem eval_graph_code (graph : GraphCode) :
    evalFrom graphCodePhaseStep .start
      (encodeGraphCode graph) = .accept := by
  rcases graph with ⟨vertices, edges⟩
  have hcode :
      encodeGraphCode (⟨vertices, edges⟩ : GraphCode) =
        .bra :: (encodeUnaryNat vertices ++
          .comma :: (.bra ::
            (edgeListBody edges ++
              [.ket, .ket]))) := by
    simp [encodeGraphCode, encodePair, encodeList,
      edgeListBody, List.append_assoc]
  rw [hcode]
  simp only [evalFrom, List.foldl_cons,
    graphCodePhaseStep]
  change evalFrom graphCodePhaseStep .vertices
    (encodeUnaryNat vertices ++ .comma ::
      (.bra :: (edgeListBody edges ++ [.ket, .ket]))) = .accept
  rw [evalFrom_append, eval_unary]
  simp only [evalFrom, List.foldl_cons,
    graphCodePhaseStep]
  change evalFrom graphCodePhaseStep .listBody
    (edgeListBody edges ++ [.ket, .ket]) = .accept
  rw [evalFrom_append, eval_edgeListBody]
  rfl

/-- The grammar program accepts the bit encoding of every graph code. -/
theorem graphCodeGrammarProgram_canonical (graph : GraphCode) :
    graphCodeGrammarProgram.run (graphCodeBits.encode graph) =
      true := by
  change graphCodePhaseAccept
    (evalFrom graphCodePhaseStep .start
      (SymPlGH.Bridge.AlphabetDecodeMachine.decodeRawTriples
        (SymPlGH.Bridge.encodeAlphabetWord
          (encodeGraphCode graph)))) = true
  rw [SymPlGH.Bridge.AlphabetDecodeMachine.decodeRawTriples_encodeAlphabetWord]
  rw [eval_graph_code]
  rfl

/-- The transition counting bits modulo three. -/
def triplePhaseStep (phase : Fin 3) (_ : Bool) : Fin 3 :=
  ⟨(phase.val + 1) % 3, Nat.mod_lt _ (by decide)⟩

/-- The bit count is a multiple of three. -/
def triplePhaseAccept (phase : Fin 3) : Bool :=
  phase == 0

/-- The program testing whether a bit word has length a multiple of three. -/
noncomputable def tripleLengthProgram :
    Program (List Bool) Bool
      bitstringEncoding boolBitEncoding := by
  have hphysical : PolytimeComputable
      bitstringEncoding boolBitEncoding
      (fun bits => triplePhaseAccept
        (evalFrom triplePhaseStep 0 bits)) := by
    change Nonempty (Turing.TM2ComputableInPolyTime
      (id : List Bool → List Bool)
      (fun value : Bool => [value])
      (fun bits => triplePhaseAccept
        (evalFrom triplePhaseStep 0 bits)))
    exact ⟨TM2DFA.polytimeWitness
      triplePhaseStep 0 triplePhaseAccept⟩
  exact Program.ofPolytime bitstringEncoding boolBitEncoding
    (fun bits => triplePhaseAccept
      (evalFrom triplePhaseStep 0 bits)) hphysical

private theorem triplePhaseStep_three (phase : Fin 3)
    (first second third : Bool) :
    evalFrom triplePhaseStep phase [first, second, third] =
      phase := by
  fin_cases phase <;> simp [evalFrom, triplePhaseStep]

private theorem eval_tripleLength_encodeAlphabetWord
    (word : List Alphabet) :
    evalFrom triplePhaseStep 0
      (encodeAlphabetWord word) = 0 := by
  induction word with
  | nil => rfl
  | cons symbol word ih =>
      change evalFrom triplePhaseStep 0
        (encodeAlphabetSymbol symbol ++
          encodeAlphabetWord word) = 0
      rw [show evalFrom triplePhaseStep 0
        (encodeAlphabetSymbol symbol ++
          encodeAlphabetWord word) =
        evalFrom triplePhaseStep
          (evalFrom triplePhaseStep 0
            (encodeAlphabetSymbol symbol))
          (encodeAlphabetWord word) by
        simp [evalFrom]]
      have hsymbol : evalFrom triplePhaseStep 0
          (encodeAlphabetSymbol symbol) = 0 := by
        cases symbol with
        | bra => exact triplePhaseStep_three 0 false false false
        | ket => exact triplePhaseStep_three 0 false false true
        | comma => exact triplePhaseStep_three 0 false true false
        | bit value =>
            cases value with
            | false => exact triplePhaseStep_three 0 false true true
            | true => exact triplePhaseStep_three 0 true false false
        | blank => exact triplePhaseStep_three 0 true false true
      rw [hsymbol]
      exact ih

/-- The polynomial-time program sending `bits` to `(graphCodeGrammarProgram.run bits &&
    tripleLengthProgram.run bits)`. -/
noncomputable def graphCodeCanonicalGrammarProgram :
    Program (List Bool) Bool
      bitstringEncoding boolBitEncoding :=
  andBoolProgram.comp
    (graphCodeGrammarProgram.fanout tripleLengthProgram)

/-- Running `graphCodeCanonicalGrammarProgram` on `bits` returns `(graphCodeGrammarProgram.run bits
    && tripleLengthProgram.run bits)`. -/
@[simp] theorem graphCodeCanonicalGrammarProgram_run
    (bits : List Bool) :
    graphCodeCanonicalGrammarProgram.run bits =
      (graphCodeGrammarProgram.run bits &&
        tripleLengthProgram.run bits) := rfl

/-- The canonical grammar program accepts the bit encoding of every graph code. -/
theorem graphCodeCanonicalGrammarProgram_encode
    (graph : GraphCode) :
    graphCodeCanonicalGrammarProgram.run
      (graphCodeBits.encode graph) = true := by
  rw [graphCodeCanonicalGrammarProgram_run]
  have hgraph := graphCodeGrammarProgram_canonical graph
  have htriple : tripleLengthProgram.run
      (graphCodeBits.encode graph) = true := by
    change triplePhaseAccept
      (evalFrom triplePhaseStep 0
        (encodeAlphabetWord (encodeGraphCode graph))) = true
    rw [eval_tripleLength_encodeAlphabetWord]
    rfl
  simp [hgraph, htriple]

private theorem evalFrom_cons (phase : GraphCodePhase)
    (symbol : Alphabet) (rest : List Alphabet) :
    evalFrom graphCodePhaseStep phase (symbol :: rest) =
      evalFrom graphCodePhaseStep
        (graphCodePhaseStep phase symbol) rest := rfl

private theorem eval_reject (word : List Alphabet) :
    evalFrom graphCodePhaseStep .reject word = .reject := by
  induction word with
  | nil => rfl
  | cons symbol word ih =>
      rw [evalFrom_cons]
      simpa [graphCodePhaseStep] using ih

private theorem eval_accept_iff (word : List Alphabet) :
    evalFrom graphCodePhaseStep .accept word = .accept ↔
      word = [] := by
  cases word with
  | nil => simp [evalFrom]
  | cons symbol rest =>
      rw [evalFrom_cons]
      simp [graphCodePhaseStep, eval_reject]

private theorem eval_outerClose_iff (word : List Alphabet) :
    evalFrom graphCodePhaseStep .outerClose word = .accept ↔
      word = [.ket] := by
  cases word with
  | nil => simp [evalFrom]
  | cons symbol rest =>
      rw [evalFrom_cons]
      cases symbol with
      | ket =>
          simpa [graphCodePhaseStep] using eval_accept_iff rest
      | bra => simp [graphCodePhaseStep, eval_reject]
      | comma => simp [graphCodePhaseStep, eval_reject]
      | bit bit =>
          cases bit <;>
            simp [graphCodePhaseStep, eval_reject]
      | blank => simp [graphCodePhaseStep, eval_reject]

private def LeftPhase (phase : GraphCodePhase) : Prop :=
  phase = .leftEmpty ∨ phase = .leftFalse ∨ phase = .leftTrue

private theorem eval_left_bit_states
    (phase : GraphCodePhase) (hphase : LeftPhase phase)
    (bits : List Bool) :
    LeftPhase
      (evalFrom graphCodePhaseStep phase
        (bits.map Computability.Γ'.bit)) := by
  induction bits generalizing phase with
  | nil => simpa [evalFrom] using hphase
  | cons bit bits ih =>
      rw [List.map_cons, evalFrom_cons]
      have hnext : LeftPhase
          (graphCodePhaseStep phase (.bit bit)) := by
        rcases hphase with h | h | h <;>
          subst phase <;>
          cases bit <;>
          simp [LeftPhase, graphCodePhaseStep]
      exact ih _ hnext

private theorem eval_left_append_last
    (phase : GraphCodePhase) (hphase : LeftPhase phase)
    (bit : Bool) :
    evalFrom graphCodePhaseStep phase [.bit bit] =
      if bit then .leftTrue else .leftFalse := by
  rcases hphase with h | h | h <;>
    subst phase <;>
    cases bit <;>
    rfl

private theorem left_boundary_canonical
    (bits : List Bool) (rest : List Alphabet)
    (h : evalFrom graphCodePhaseStep .leftEmpty
      (bits.map Computability.Γ'.bit ++ .comma :: rest) =
        .accept) :
    SymPlGH.canonicalLittleEndian bits = bits := by
  induction bits using List.reverseRecOn with
  | nil => rfl
  | append_singleton before bit ih =>
      have hphase := eval_left_bit_states .leftEmpty
        (Or.inl rfl) before
      rw [List.map_append, evalFrom_append] at h
      simp only [List.map_singleton] at h
      have hlast := eval_left_append_last _ hphase bit
      rw [evalFrom_append, hlast] at h
      cases bit with
      | false =>
          simp [evalFrom_cons, graphCodePhaseStep,
            eval_reject] at h
      | true =>
          exact SymPlGH.canonicalLittleEndian_append_true before

private def RightPhase (phase : GraphCodePhase) : Prop :=
  phase = .rightEmpty ∨ phase = .rightFalse ∨ phase = .rightTrue

private theorem eval_right_bit_states
    (phase : GraphCodePhase) (hphase : RightPhase phase)
    (bits : List Bool) :
    RightPhase
      (evalFrom graphCodePhaseStep phase
        (bits.map Computability.Γ'.bit)) := by
  induction bits generalizing phase with
  | nil => simpa [evalFrom] using hphase
  | cons bit bits ih =>
      rw [List.map_cons, evalFrom_cons]
      have hnext : RightPhase
          (graphCodePhaseStep phase (.bit bit)) := by
        rcases hphase with h | h | h <;>
          subst phase <;>
          cases bit <;>
          simp [RightPhase, graphCodePhaseStep]
      exact ih _ hnext

private theorem eval_right_append_last
    (phase : GraphCodePhase) (hphase : RightPhase phase)
    (bit : Bool) :
    evalFrom graphCodePhaseStep phase [.bit bit] =
      if bit then .rightTrue else .rightFalse := by
  rcases hphase with h | h | h <;>
    subst phase <;>
    cases bit <;>
    rfl

private theorem right_boundary_canonical
    (bits : List Bool) (rest : List Alphabet)
    (h : evalFrom graphCodePhaseStep .rightEmpty
      (bits.map Computability.Γ'.bit ++ .ket :: rest) =
        .accept) :
    SymPlGH.canonicalLittleEndian bits = bits := by
  induction bits using List.reverseRecOn with
  | nil => rfl
  | append_singleton before bit ih =>
      have hphase := eval_right_bit_states .rightEmpty
        (Or.inl rfl) before
      rw [List.map_append, evalFrom_append] at h
      simp only [List.map_singleton] at h
      have hlast := eval_right_append_last _ hphase bit
      rw [evalFrom_append, hlast] at h
      cases bit with
      | false =>
          simp [evalFrom_cons, graphCodePhaseStep,
            eval_reject] at h
      | true =>
          exact SymPlGH.canonicalLittleEndian_append_true before

private theorem takeBitSymbols_decompose
    (word : List Alphabet) :
    (takeBitSymbols word).1.map Computability.Γ'.bit ++
      (takeBitSymbols word).2 = word := by
  induction word with
  | nil => rfl
  | cons symbol rest ih =>
      cases symbol with
      | bit value =>
          simp [takeBitSymbols, ih]
      | bra => rfl
      | ket => rfl
      | comma => rfl
      | blank => rfl

private theorem takeTrueSymbols_decompose
    (word : List Alphabet) :
    encodeUnaryNat (takeTrueSymbols word).1 ++
      (takeTrueSymbols word).2 = word := by
  induction word with
  | nil => rfl
  | cons symbol rest ih =>
      cases symbol with
      | bit value =>
          cases value with
          | false => rfl
          | true =>
              simpa [takeTrueSymbols, encodeUnaryNat,
                List.replicate_succ, List.cons_append] using
                congrArg (List.cons (.bit true)) ih
      | bra => rfl
      | ket => rfl
      | comma => rfl
      | blank => rfl

private theorem takeBitSymbols_tail_not_bit
    (word : List Alphabet) (value : Bool)
    (rest : List Alphabet) :
    (takeBitSymbols word).2 ≠ .bit value :: rest := by
  induction word with
  | nil => simp [takeBitSymbols]
  | cons symbol word ih =>
      cases symbol with
      | bit other =>
          simpa [takeBitSymbols] using ih
      | bra => simp [takeBitSymbols]
      | ket => simp [takeBitSymbols]
      | comma => simp [takeBitSymbols]
      | blank => simp [takeBitSymbols]

private theorem left_prefix_of_accept
    (word : List Alphabet)
    (h : evalFrom graphCodePhaseStep .leftEmpty word =
      .accept) :
    ∃ bits : List Bool, ∃ rest : List Alphabet,
      word = bits.map Computability.Γ'.bit ++ .comma :: rest ∧
      SymPlGH.canonicalLittleEndian bits = bits ∧
      evalFrom graphCodePhaseStep .rightEmpty rest =
        .accept := by
  let bits := (takeBitSymbols word).1
  let tail := (takeBitSymbols word).2
  have hdecomp : bits.map Computability.Γ'.bit ++ tail =
      word := by
    simpa only [bits, tail] using takeBitSymbols_decompose word
  have hsplit : evalFrom graphCodePhaseStep .leftEmpty
      (bits.map Computability.Γ'.bit ++ tail) = .accept := by
    rw [hdecomp]
    exact h
  have hphase := eval_left_bit_states .leftEmpty
    (Or.inl rfl) bits
  rw [evalFrom_append] at hsplit
  cases htail : tail with
  | nil =>
      rcases hphase with hp | hp | hp <;>
        rw [htail, hp] at hsplit <;>
        cases hsplit
  | cons symbol rest =>
      cases symbol with
      | bit value =>
          exact False.elim
            ((takeBitSymbols_tail_not_bit word value rest)
              (by simpa [tail] using htail))
      | bra =>
          rcases hphase with hp | hp | hp <;>
            rw [htail, hp, evalFrom_cons] at hsplit <;>
            simp [graphCodePhaseStep, eval_reject] at hsplit
      | ket =>
          rcases hphase with hp | hp | hp <;>
            rw [htail, hp, evalFrom_cons] at hsplit <;>
            simp [graphCodePhaseStep, eval_reject] at hsplit
      | blank =>
          rcases hphase with hp | hp | hp <;>
            rw [htail, hp, evalFrom_cons] at hsplit <;>
            simp [graphCodePhaseStep, eval_reject] at hsplit
      | comma =>
          have hcanonical :
              SymPlGH.canonicalLittleEndian bits =
                bits :=
            left_boundary_canonical bits rest
              (by simpa only [htail] using
                (show evalFrom graphCodePhaseStep .leftEmpty
                  (bits.map Computability.Γ'.bit ++
                    .comma :: rest) = .accept from by
                    rw [← htail]; exact (by
                      rw [evalFrom_append]; exact hsplit)))
          refine ⟨bits, rest, ?_, hcanonical, ?_⟩
          · simpa only [htail] using hdecomp.symm
          · rcases hphase with hp | hp | hp
            · simpa only [htail, hp, evalFrom_cons,
                graphCodePhaseStep] using hsplit
            · rw [htail, hp, evalFrom_cons] at hsplit
              simp [graphCodePhaseStep, eval_reject] at hsplit
            · simpa only [htail, hp, evalFrom_cons,
                graphCodePhaseStep] using hsplit

private theorem right_prefix_of_accept
    (word : List Alphabet)
    (h : evalFrom graphCodePhaseStep .rightEmpty word =
      .accept) :
    ∃ bits : List Bool, ∃ rest : List Alphabet,
      word = bits.map Computability.Γ'.bit ++ .ket :: rest ∧
      SymPlGH.canonicalLittleEndian bits = bits ∧
      evalFrom graphCodePhaseStep .listBody rest =
        .accept := by
  let bits := (takeBitSymbols word).1
  let tail := (takeBitSymbols word).2
  have hdecomp : bits.map Computability.Γ'.bit ++ tail =
      word := by
    simpa only [bits, tail] using takeBitSymbols_decompose word
  have hsplit : evalFrom graphCodePhaseStep .rightEmpty
      (bits.map Computability.Γ'.bit ++ tail) = .accept := by
    rw [hdecomp]
    exact h
  have hphase := eval_right_bit_states .rightEmpty
    (Or.inl rfl) bits
  rw [evalFrom_append] at hsplit
  cases htail : tail with
  | nil =>
      rcases hphase with hp | hp | hp <;>
        rw [htail, hp] at hsplit <;>
        cases hsplit
  | cons symbol rest =>
      cases symbol with
      | bit value =>
          exact False.elim
            ((takeBitSymbols_tail_not_bit word value rest)
              (by simpa [tail] using htail))
      | bra =>
          rcases hphase with hp | hp | hp <;>
            rw [htail, hp, evalFrom_cons] at hsplit <;>
            simp [graphCodePhaseStep, eval_reject] at hsplit
      | comma =>
          rcases hphase with hp | hp | hp <;>
            rw [htail, hp, evalFrom_cons] at hsplit <;>
            simp [graphCodePhaseStep, eval_reject] at hsplit
      | blank =>
          rcases hphase with hp | hp | hp <;>
            rw [htail, hp, evalFrom_cons] at hsplit <;>
            simp [graphCodePhaseStep, eval_reject] at hsplit
      | ket =>
          have hcanonical :
              SymPlGH.canonicalLittleEndian bits =
                bits :=
            right_boundary_canonical bits rest
              (by simpa only [htail] using
                (show evalFrom graphCodePhaseStep .rightEmpty
                  (bits.map Computability.Γ'.bit ++
                    .ket :: rest) = .accept from by
                    rw [← htail]; exact (by
                      rw [evalFrom_append]; exact hsplit)))
          refine ⟨bits, rest, ?_, hcanonical, ?_⟩
          · simpa only [htail] using hdecomp.symm
          · rcases hphase with hp | hp | hp
            · simpa only [htail, hp, evalFrom_cons,
                graphCodePhaseStep] using hsplit
            · rw [htail, hp, evalFrom_cons] at hsplit
              simp [graphCodePhaseStep, eval_reject] at hsplit
            · simpa only [htail, hp, evalFrom_cons,
                graphCodePhaseStep] using hsplit

private theorem encodeNat_canonical_bits
    (bits : List Bool)
    (h : SymPlGH.canonicalLittleEndian bits = bits) :
    encodeNat (SymPlGH.littleEndianValue bits) =
      bits.map Computability.Γ'.bit := by
  have hencode :=
    SymPlGH.canonicalLittleEndian_eq_encode bits
  rw [h] at hencode
  have hbits : Computability.encodeNat
      (SymPlGH.littleEndianValue bits) = bits := by
    simpa using hencode.symm
  simp [encodeNat, hbits]

private theorem edge_prefix_of_accept
    (word : List Alphabet)
    (h : evalFrom graphCodePhaseStep .edgeOpen word =
      .accept) :
    ∃ edge : ℕ × ℕ, ∃ tail : List Alphabet,
      word = encodePair encodeNat encodeNat edge ++ tail ∧
      evalFrom graphCodePhaseStep .listBody tail =
        .accept := by
  cases word with
  | nil => simp [evalFrom] at h
  | cons symbol rest =>
      rw [evalFrom_cons] at h
      cases symbol with
      | bra =>
          change evalFrom graphCodePhaseStep .leftEmpty rest =
            .accept at h
          obtain ⟨leftBits, middle, hrest, hleft, hmiddle⟩ :=
            left_prefix_of_accept rest h
          obtain ⟨rightBits, tail, hmiddleCode, hright,
            htail⟩ := right_prefix_of_accept middle hmiddle
          let source := SymPlGH.littleEndianValue leftBits
          let target := SymPlGH.littleEndianValue rightBits
          have hsource := encodeNat_canonical_bits leftBits hleft
          have htarget := encodeNat_canonical_bits rightBits hright
          refine ⟨(source, target), tail, ?_, htail⟩
          calc
            .bra :: rest =
                .bra :: (leftBits.map Computability.Γ'.bit ++
                  .comma :: middle) := by rw [hrest]
            _ = .bra ::
                (leftBits.map Computability.Γ'.bit ++
                  .comma ::
                    (rightBits.map Computability.Γ'.bit ++
                      .ket :: tail)) := by rw [hmiddleCode]
            _ = encodePair encodeNat encodeNat
                (source, target) ++ tail := by
              simp [encodePair, source, target,
                hsource, htarget, List.append_assoc]
      | ket =>
          simp [graphCodePhaseStep, eval_reject] at h
      | comma =>
          simp [graphCodePhaseStep, eval_reject] at h
      | bit bit =>
          cases bit <;>
            simp [graphCodePhaseStep, eval_reject] at h
      | blank =>
          simp [graphCodePhaseStep, eval_reject] at h

private theorem list_body_of_accept :
    ∀ word : List Alphabet,
      evalFrom graphCodePhaseStep .listBody word = .accept →
        ∃ edges : List (ℕ × ℕ),
          word = edgeListBody edges ++ [.ket, .ket] := by
  intro word
  apply (measure (fun w : List Alphabet => w.length)).wf.induction
    word
  intro word ih h
  cases word with
  | nil => simp [evalFrom] at h
  | cons symbol rest =>
      rw [evalFrom_cons] at h
      cases symbol with
      | ket =>
          have htail : rest = [.ket] :=
            (eval_outerClose_iff rest).mp
              (by simpa only [graphCodePhaseStep] using h)
          refine ⟨[], ?_⟩
          simp [htail, edgeListBody]
      | comma =>
          have hnext :
              evalFrom graphCodePhaseStep .edgeOpen rest =
                .accept := by
            simpa only [graphCodePhaseStep] using h
          obtain ⟨edge, tail, hrest, htail⟩ :=
            edge_prefix_of_accept rest hnext
          have hpos : 0 <
              (encodePair encodeNat encodeNat edge).length := by
            rcases edge with ⟨source, target⟩
            simp [encodePair]
          have hlt : tail.length < (.comma :: rest).length := by
            rw [hrest]
            simp only [List.length_cons, List.length_append]
            omega
          obtain ⟨edges, hedges⟩ := ih tail hlt htail
          refine ⟨edge :: edges, ?_⟩
          rw [hrest, hedges]
          simp [edgeListBody, List.append_assoc]
      | bra => simp [graphCodePhaseStep, eval_reject] at h
      | bit bit =>
          cases bit <;>
            simp [graphCodePhaseStep, eval_reject] at h
      | blank => simp [graphCodePhaseStep, eval_reject] at h

private theorem takeTrueSymbols_tail_not_true
    (word : List Alphabet) (rest : List Alphabet) :
    (takeTrueSymbols word).2 ≠ .bit true :: rest := by
  induction word with
  | nil => simp [takeTrueSymbols]
  | cons symbol word ih =>
      cases symbol with
      | bit bit =>
          cases bit with
          | false => simp [takeTrueSymbols]
          | true => simpa [takeTrueSymbols] using ih
      | bra => simp [takeTrueSymbols]
      | ket => simp [takeTrueSymbols]
      | comma => simp [takeTrueSymbols]
      | blank => simp [takeTrueSymbols]

private theorem vertices_prefix_of_accept
    (word : List Alphabet)
    (h : evalFrom graphCodePhaseStep .vertices word =
      .accept) :
    ∃ vertices : ℕ, ∃ edges : List (ℕ × ℕ),
      word = encodeUnaryNat vertices ++
        .comma :: (.bra ::
          (edgeListBody edges ++ [.ket, .ket])) := by
  let vertices := (takeTrueSymbols word).1
  let tail := (takeTrueSymbols word).2
  have hdecomp : encodeUnaryNat vertices ++ tail =
      word := by
    simpa only [vertices, tail] using
      takeTrueSymbols_decompose word
  have hsplit : evalFrom graphCodePhaseStep .vertices
      (encodeUnaryNat vertices ++ tail) = .accept := by
    rw [hdecomp]
    exact h
  rw [evalFrom_append, eval_unary] at hsplit
  cases htail : tail with
  | nil => simp [htail, evalFrom] at hsplit
  | cons symbol rest =>
      cases symbol with
      | bit value =>
          cases value with
          | false =>
              rw [htail, evalFrom_cons] at hsplit
              simp [graphCodePhaseStep, eval_reject] at hsplit
          | true =>
              exact False.elim
                ((takeTrueSymbols_tail_not_true word rest)
                  (by simpa [tail] using htail))
      | bra =>
          rw [htail, evalFrom_cons] at hsplit
          simp [graphCodePhaseStep, eval_reject] at hsplit
      | ket =>
          rw [htail, evalFrom_cons] at hsplit
          simp [graphCodePhaseStep, eval_reject] at hsplit
      | blank =>
          rw [htail, evalFrom_cons] at hsplit
          simp [graphCodePhaseStep, eval_reject] at hsplit
      | comma =>
          rw [htail, evalFrom_cons] at hsplit
          change evalFrom graphCodePhaseStep .listOpen rest =
            .accept at hsplit
          cases rest with
          | nil => simp [evalFrom] at hsplit
          | cons next body =>
              rw [evalFrom_cons] at hsplit
              cases next with
              | bra =>
                  change evalFrom graphCodePhaseStep .listBody
                    body = .accept at hsplit
                  obtain ⟨edges, hbody⟩ :=
                    list_body_of_accept body hsplit
                  refine ⟨vertices, edges, ?_⟩
                  calc
                    word = encodeUnaryNat vertices ++ tail :=
                      hdecomp.symm
                    _ = encodeUnaryNat vertices ++
                        .comma :: (.bra :: body) := by
                      rw [htail]
                    _ = encodeUnaryNat vertices ++
                        .comma :: (.bra ::
                          (edgeListBody edges ++ [.ket, .ket])) := by
                      rw [hbody]
              | ket =>
                  simp [graphCodePhaseStep,
                    eval_reject] at hsplit
              | comma =>
                  simp [graphCodePhaseStep,
                    eval_reject] at hsplit
              | bit bit =>
                  cases bit <;>
                    simp [graphCodePhaseStep,
                      eval_reject] at hsplit
              | blank =>
                  simp [graphCodePhaseStep,
                    eval_reject] at hsplit

private theorem graph_word_of_phase_accept
    (word : List Alphabet)
    (h : evalFrom graphCodePhaseStep .start word =
      .accept) :
    ∃ graph : GraphCode, encodeGraphCode graph = word := by
  cases word with
  | nil => simp [evalFrom] at h
  | cons symbol rest =>
      rw [evalFrom_cons] at h
      cases symbol with
      | bra =>
          change evalFrom graphCodePhaseStep .vertices rest =
            .accept at h
          obtain ⟨vertices, edges, hrest⟩ :=
            vertices_prefix_of_accept rest h
          refine ⟨⟨vertices, edges⟩, ?_⟩
          rw [hrest]
          simp [encodeGraphCode, encodePair, encodeList,
            edgeListBody, List.append_assoc]
      | ket => simp [graphCodePhaseStep, eval_reject] at h
      | comma => simp [graphCodePhaseStep, eval_reject] at h
      | bit bit =>
          cases bit <;>
            simp [graphCodePhaseStep, eval_reject] at h
      | blank => simp [graphCodePhaseStep, eval_reject] at h

private theorem encodeGraphCode_no_blank (graph : GraphCode) :
    .blank ∉ encodeGraphCode graph := by
  rcases graph with ⟨vertices, edges⟩
  simp [encodeGraphCode, encodePair, encodeList,
    encodeNat, encodeUnaryNat]

private theorem encodeThree_of_nonblank
    (first second third : Bool)
    (h : decodeThreeBits first second third ≠ .blank) :
    encodeAlphabetSymbol
      (decodeThreeBits first second third) =
      [first, second, third] := by
  cases first <;> cases second <;> cases third <;>
    simp [decodeThreeBits, encodeAlphabetSymbol] at *

private theorem eval_triplePhase_cons3
    (first second third : Bool) (rest : List Bool) :
    evalFrom triplePhaseStep 0
      (first :: second :: third :: rest) =
      evalFrom triplePhaseStep 0 rest := by
  simp [evalFrom, triplePhaseStep]

private theorem rawScanner_reencode
    (bits : List Bool)
    (hphase : evalFrom triplePhaseStep 0 bits = 0)
    (hblank : .blank ∉ decodeRawTriples bits) :
    encodeAlphabetWord (decodeRawTriples bits) = bits := by
  revert hphase hblank
  fun_induction decodeRawTriples bits with
  | case1 =>
      intros
      rfl
  | case2 first =>
      intro hphase
      simp [evalFrom, triplePhaseStep] at hphase
  | case3 first second =>
      intro hphase
      simp [evalFrom, triplePhaseStep] at hphase
  | case4 first second third rest ih =>
      intro hphase hblank
      have hsymbol :
          decodeThreeBits first second third ≠ .blank := by
        intro h
        apply hblank
        simp [h]
      have htail : .blank ∉ decodeRawTriples rest := by
        intro hmem
        exact hblank (by simp [hmem])
      have hrest : evalFrom triplePhaseStep 0 rest = 0 := by
        simpa only [eval_triplePhase_cons3] using hphase
      have hrec := ih hrest htail
      change encodeAlphabetSymbol
          (decodeThreeBits first second third) ++
            encodeAlphabetWord (decodeRawTriples rest) =
        first :: second :: third :: rest
      rw [encodeThree_of_nonblank first second third hsymbol,
        hrec]
      rfl

/-- Every word accepted by the canonical grammar program encodes a graph code. -/
theorem graphCodeCanonicalGrammarProgram_sound
    (bits : List Bool)
    (h : graphCodeCanonicalGrammarProgram.run bits = true) :
    ∃ graph : GraphCode, graphCodeBits.encode graph =
      bits := by
  rw [graphCodeCanonicalGrammarProgram_run] at h
  have hparts : graphCodeGrammarProgram.run bits = true ∧
      tripleLengthProgram.run bits = true := by
    simpa only [Bool.and_eq_true] using h
  have hgraph : evalFrom graphCodePhaseStep .start
      (decodeRawTriples bits) = .accept := by
    have hfirst := hparts.1
    change graphCodePhaseAccept
      (evalFrom graphCodePhaseStep .start
        (decodeRawTriples bits)) = true at hfirst
    simpa [graphCodePhaseAccept] using hfirst
  have htriple : evalFrom triplePhaseStep 0 bits = 0 := by
    have hsecond := hparts.2
    change triplePhaseAccept
      (evalFrom triplePhaseStep 0 bits) = true at hsecond
    simpa [triplePhaseAccept] using hsecond
  obtain ⟨graph, hword⟩ :=
    graph_word_of_phase_accept (decodeRawTriples bits) hgraph
  have hblank : .blank ∉ decodeRawTriples bits := by
    rw [← hword]
    exact encodeGraphCode_no_blank graph
  have hraw := rawScanner_reencode bits htriple hblank
  refine ⟨graph, ?_⟩
  change encodeAlphabetWord (encodeGraphCode graph) = bits
  rw [hword, hraw]

noncomputable def graphCodeCandidateOptionWords :
    Program (List Bool) (Option (List Bool))
      bitstringEncoding
      (optionBitEncoding bitstringEncoding) := by
  let yes := optionSome bitstringEncoding
  let no := constant bitstringEncoding
    (optionBitEncoding bitstringEncoding)
    (none : Option (List Bool))
  exact (selectByBool
    (optionBitEncoding bitstringEncoding)).comp
      (graphCodeCanonicalGrammarProgram.fanout
        (yes.fanout no))

@[simp] theorem graphCodeCandidateOptionWords_run
    (bits : List Bool) :
    graphCodeCandidateOptionWords.run bits =
      if graphCodeCanonicalGrammarProgram.run bits then
        some bits else none := by
  simp [graphCodeCandidateOptionWords,
    Program.comp_run, Program.fanout_run,
    selectByBool_run, optionSome_run, constant_run]

noncomputable def decodedGraphCodeOnAcceptedBits
    (bits : List Bool) : Option GraphCode :=
  if graphCodeCanonicalGrammarProgram.run bits then
    graphCodeBits.decode bits
  else none

theorem decodedGraphCodeOnAcceptedBits_encode
    (bits : List Bool) :
    (optionBitEncoding graphCodeBits.toFinEncoding).encode
      (decodedGraphCodeOnAcceptedBits bits) =
    (optionBitEncoding bitstringEncoding).encode
      (graphCodeCandidateOptionWords.run bits) := by
  cases hcheck : graphCodeCanonicalGrammarProgram.run bits with
  | false =>
      rw [graphCodeCandidateOptionWords_run]
      simp only [decodedGraphCodeOnAcceptedBits, hcheck,
        Bool.false_eq_true, ↓reduceIte]
      rfl
  | true =>
      obtain ⟨graph, hgraph⟩ :=
        graphCodeCanonicalGrammarProgram_sound bits hcheck
      have hdecode : graphCodeBits.decode bits =
          some graph := by
        rw [← hgraph]
        exact graphCodeBits.decode_encode graph
      rw [graphCodeCandidateOptionWords_run]
      simp only [decodedGraphCodeOnAcceptedBits, hcheck,
        ↓reduceIte, hdecode]
      change true :: graphCodeBits.encode graph =
        true :: bits
      rw [hgraph]

/-- The polynomial-time program sending `bits` to `decodedGraphCodeOnAcceptedBits bits`. -/
noncomputable def publicGraphCodeDecoderProgram :
    Program (List Bool) (Option GraphCode)
      bitstringEncoding
      (optionBitEncoding graphCodeBits.toFinEncoding) := by
  have hphysical : PolytimeComputable
      bitstringEncoding
      (optionBitEncoding graphCodeBits.toFinEncoding)
      decodedGraphCodeOnAcceptedBits :=
    PolytimeComputable.transport_encoding
      (rawInputEncoding := bitstringEncoding)
      (rawOutputEncoding :=
        optionBitEncoding bitstringEncoding)
      (inputEncoding := bitstringEncoding)
      (outputEncoding :=
        optionBitEncoding graphCodeBits.toFinEncoding)
      (id : List Bool → List Bool)
      decodedGraphCodeOnAcceptedBits
      (by intro _; rfl)
      (fun bits =>
        (decodedGraphCodeOnAcceptedBits_encode bits).symm)
      graphCodeCandidateOptionWords.polytime
  exact Program.ofPolytime bitstringEncoding
    (optionBitEncoding graphCodeBits.toFinEncoding)
    decodedGraphCodeOnAcceptedBits hphysical

/-- Running `publicGraphCodeDecoderProgram` on `bits` returns `decodedGraphCodeOnAcceptedBits
    bits`. -/
@[simp] theorem publicGraphCodeDecoderProgram_run
    (bits : List Bool) :
    publicGraphCodeDecoderProgram.run bits =
      decodedGraphCodeOnAcceptedBits bits := rfl

/-- The polynomial-time decoder of public graph codes. -/
noncomputable def publicGraphCodeDecoder :
    SymPlGH.GHStatement.PublicGraphCodeDecoder where
  program := publicGraphCodeDecoderProgram
  correct graph := by
    rw [publicGraphCodeDecoderProgram_run]
    unfold decodedGraphCodeOnAcceptedBits
    rw [graphCodeCanonicalGrammarProgram_encode]
    simpa using graphCodeBits.decode_encode graph

end PlanarCounting.Statement

namespace SymPlGH.GHStatement

open PlanarHom.Complexity

/-- The published promise-Turing hardness of the public graph oracle yields
the challenge's adaptive hardness branch through the costed raw decoder. -/
theorem isTuringHard_of_promisedSharpPHard
    {q : ℕ} (P : Presentation q)
    (hard : PromisedSharpPHard (publicBitProblem P)) :
    IsTuringHard P :=
  isTuringHard_of_promisedSharpPHard_and_decoder P hard
    PlanarCounting.Statement.publicGraphCodeDecoder

end SymPlGH.GHStatement
