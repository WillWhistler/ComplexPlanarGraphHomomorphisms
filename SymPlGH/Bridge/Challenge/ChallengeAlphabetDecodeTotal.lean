module

public import SymPlGH.Bridge.Challenge.ChallengeAlphabetDecodeMachine
public import SymPlGH.Bridge.Challenge.ChallengeAlphabetMachine
public import SymPlGH.Complexity.TM2.OutputSize
public import SymPlGH.Complexity.Structured.OfPolytime
public import SymPlGH.Complexity.EncodingTransport

/-!
# Total raw three-bit symbol scanner

The finite alphabet transcoder is evaluated on every Boolean word. A final
one- or two-bit fragment is padded with false bits, matching the physical
machine's two empty pops. Canonical three-bit words round-trip exactly.
-/

@[expose] public section

namespace SymPlGH.Bridge.AlphabetDecodeMachine

open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2Run
open Turing

/-- Decode a bit word into symbols three bits at a time, padding the last group. -/
def decodeRawTriples : List Bool → List Alphabet
  | [] => []
  | [first] => [decodeThreeBits first false false]
  | [first, second] => [decodeThreeBits first second false]
  | first :: second :: third :: rest =>
      decodeThreeBits first second third :: decodeRawTriples rest

/-- Decoding the bit encoding of an alphabet word recovers the word. -/
theorem decodeRawTriples_encodeAlphabetWord
    (word : List Alphabet) :
    decodeRawTriples (encodeAlphabetWord word) = word := by
  induction word with
  | nil => rfl
  | cons symbol word ih =>
      change decodeRawTriples
          (encodeAlphabetSymbol symbol ++ encodeAlphabetWord word) =
        symbol :: word
      cases symbol with
      | bra => simp [encodeAlphabetSymbol, decodeRawTriples,
          decodeThreeBits, ih]
      | ket => simp [encodeAlphabetSymbol, decodeRawTriples,
          decodeThreeBits, ih]
      | comma => simp [encodeAlphabetSymbol, decodeRawTriples,
          decodeThreeBits, ih]
      | bit value =>
          cases value <;>
            simp [encodeAlphabetSymbol, decodeRawTriples,
              decodeThreeBits, ih]
      | blank => simp [encodeAlphabetSymbol, decodeRawTriples,
          decodeThreeBits, ih]

/-- Decoding triples does not lengthen the word. -/
theorem decodeRawTriples_length_le (bits : List Bool) :
    (decodeRawTriples bits).length ≤ bits.length := by
  fun_induction decodeRawTriples bits with
  | case1 => simp
  | case2 first => simp
  | case3 first second => simp
  | case4 first second third rest ih =>
      simp
      omega

/-- In the scan state with at least three remaining bits, one step consumes three bits, records
    them in the scan state, and pushes their decoded symbol onto the scratch list. -/
theorem step_scan_raw_triple (state : State)
    (first second third : Bool) (rest : List Bool)
    (scratch output : List Alphabet) :
    machine.step
        (cfg .scan state (first :: second :: third :: rest)
          scratch output) =
      some (cfg .scan
        (scanState (some first) (some second) (some third))
        rest (decodeThreeBits first second third :: scratch) output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg, scanState]
  rfl

/-- On one remaining bit, the scanning step decodes that bit padded with two `false` bits onto the
    scratch and resets the scan state. -/
theorem step_scan_raw_one (state : State) (first : Bool)
    (scratch output : List Alphabet) :
    machine.step (cfg .scan state [first] scratch output) =
      some (cfg .scan
        (scanState (some first) none none) []
        (decodeThreeBits first false false :: scratch) output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg, scanState]
  rfl

/-- On two remaining bits, the scanning step decodes those bits padded with one `false` bit onto
    the scratch and resets the scan state. -/
theorem step_scan_raw_two (state : State) (first second : Bool)
    (scratch output : List Alphabet) :
    machine.step (cfg .scan state [first, second] scratch output) =
      some (cfg .scan
        (scanState (some first) (some second) none) []
        (decodeThreeBits first second false :: scratch) output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg, scanState]
  rfl

/-- The physical scanner consumes every raw word within a linear bound,
including an incomplete last triple. -/
theorem scanRaw_evalsInTime_exists (state : State) (bits : List Bool)
    (scratch output : List Alphabet) :
    Nonempty (StateTransition.EvalsToInTime machine.step
      (cfg .scan state bits scratch output)
      (some (cfg .emit (emitState none) []
        ((decodeRawTriples bits).reverse ++ scratch) output))
      (bits.length + 2)) := by
  fun_induction decodeRawTriples bits generalizing state scratch with
  | case1 =>
      exact ⟨EvalsToInTime.mono
        (evalsToInTimeOne machine.step
          (step_scan_nil state scratch output)) (by omega)⟩
  | case2 first =>
      have firstStep := evalsToInTimeOne machine.step
        (step_scan_raw_one state first scratch output)
      have finish := evalsToInTimeOne machine.step
        (step_scan_nil
          (scanState (some first) none none)
          (decodeThreeBits first false false :: scratch) output)
      have run := StateTransition.EvalsToInTime.trans
        machine.step 1 1
        (cfg .scan state [first] scratch output)
        (cfg .scan (scanState (some first) none none) []
          (decodeThreeBits first false false :: scratch) output)
        (some (cfg .emit (emitState none) []
          (decodeThreeBits first false false :: scratch) output))
        firstStep finish
      exact ⟨EvalsToInTime.mono run (by omega)⟩
  | case3 first second =>
      have firstStep := evalsToInTimeOne machine.step
        (step_scan_raw_two state first second scratch output)
      have finish := evalsToInTimeOne machine.step
        (step_scan_nil
          (scanState (some first) (some second) none)
          (decodeThreeBits first second false :: scratch) output)
      have run := StateTransition.EvalsToInTime.trans
        machine.step 1 1
        (cfg .scan state [first, second] scratch output)
        (cfg .scan (scanState (some first) (some second) none) []
          (decodeThreeBits first second false :: scratch) output)
        (some (cfg .emit (emitState none) []
          (decodeThreeBits first second false :: scratch) output))
        firstStep finish
      exact ⟨EvalsToInTime.mono run (by omega)⟩
  | case4 first second third rest ih =>
      let symbol := decodeThreeBits first second third
      let nextState := scanState (some first) (some second) (some third)
      have firstStep := evalsToInTimeOne machine.step
        (step_scan_raw_triple state first second third rest scratch output)
      obtain ⟨finish⟩ := ih nextState (symbol :: scratch)
      have run := StateTransition.EvalsToInTime.trans
        machine.step 1 (rest.length + 2)
        (cfg .scan state (first :: second :: third :: rest)
          scratch output)
        (cfg .scan nextState rest (symbol :: scratch) output)
        (some (cfg .emit (emitState none) []
          ((decodeRawTriples rest).reverse ++
            symbol :: scratch) output))
        firstStep finish
      have hbound : rest.length + 2 + 1 ≤
          (first :: second :: third :: rest).length + 2 := by
        simp only [List.length_cons]
        omega
      refine ⟨?_⟩
      convert EvalsToInTime.mono run hbound using 1;
        simp [symbol, List.reverse_cons, List.append_assoc]

/-- The timed run of the machine through its `scanRaw` phase from the given configuration: the
    configuration it reaches and a bound on the number of steps. -/
noncomputable def scanRaw_evalsInTime (state : State)
    (bits : List Bool) (scratch output : List Alphabet) :
    StateTransition.EvalsToInTime machine.step
      (cfg .scan state bits scratch output)
      (some (cfg .emit (emitState none) []
        ((decodeRawTriples bits).reverse ++ scratch) output))
      (bits.length + 2) :=
  Classical.choice (scanRaw_evalsInTime_exists state bits scratch output)

/-- The complete physical machine outputs its padded raw-symbol decoding. -/
noncomputable def decodeRawTriples_evalsInTime (bits : List Bool) :
    StateTransition.EvalsToInTime machine.step
      (Turing.initList machine bits)
      (some (Turing.haltList machine (decodeRawTriples bits)))
      (bits.length + (decodeRawTriples bits).length + 3) := by
  let word := decodeRawTriples bits
  have scan := scanRaw_evalsInTime (emitState none) bits [] []
  have emit := emit_evalsInTime (emitState none) word.reverse []
  have run := StateTransition.EvalsToInTime.trans
    machine.step (bits.length + 2) (word.reverse.length + 1)
    (cfg .scan (emitState none) bits [] [])
    (cfg .emit (emitState none) [] word.reverse [])
    (some (Turing.haltList machine
      (word.reverse.reverse ++ [])))
    (by simpa [word] using scan) emit
  convert run using 1 <;>
    simp [initList_eq_cfg, word, List.length_reverse]
  omega

/-- The finite scanner has a polynomial-time contract on all
Boolean words, including malformed three-bit streams. -/
noncomputable def decodeRawTriplesPolytimeWitness :
    Turing.TM2ComputableInPolyTime
      (id : List Bool → List Bool)
      (id : List Alphabet → List Alphabet)
      decodeRawTriples where
  tm := machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Alphabet
  time := Polynomial.C 3 + Polynomial.C 2 * Polynomial.X
  outputsFun bits := by
    have hlength := decodeRawTriples_length_le bits
    have hbound : bits.length + (decodeRawTriples bits).length + 3 ≤
        (Polynomial.C 3 + Polynomial.C 2 * Polynomial.X).eval
          bits.length := by
      simp only [Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]
      omega
    simpa [Turing.TM2OutputsInTime] using
      EvalsToInTime.mono (decodeRawTriples_evalsInTime bits) hbound

/-- A bit-to-bit program for the total raw-symbol scan. -/
noncomputable def decodeRawTriplesProgram :
    Program (List Bool) (List Alphabet)
      bitstringEncoding alphabetWordBitEncoding := by
  have hfirst : Nonempty (Turing.TM2ComputableInPolyTime
      bitstringEncoding.encode
      (id : List Alphabet → List Alphabet)
      decodeRawTriples) :=
    ⟨decodeRawTriplesPolytimeWitness⟩
  have hsecond : Nonempty (Turing.TM2ComputableInPolyTime
      (id : List Alphabet → List Alphabet)
      (id : List Bool → List Bool)
      encodeAlphabetWord) :=
    ⟨AlphabetMachine.encodeWordPolytimeWitness⟩
  have hcombined := TM2OutputSize.comp_polytime_witnesses
    hfirst hsecond
  have hraw : PolytimeComputable
      bitstringEncoding bitstringEncoding
      (encodeAlphabetWord ∘ decodeRawTriples) := by
    exact hcombined
  have hphysical : PolytimeComputable
      bitstringEncoding alphabetWordBitEncoding
      decodeRawTriples :=
    PolytimeComputable.transport_encoding
      (rawInputEncoding := bitstringEncoding)
      (rawOutputEncoding := bitstringEncoding)
      (inputEncoding := bitstringEncoding)
      (outputEncoding := alphabetWordBitEncoding)
      (id : List Bool → List Bool)
      decodeRawTriples
      (by intro _; rfl)
      (by intro _; rfl)
      hraw
  exact Program.ofPolytime bitstringEncoding
    alphabetWordBitEncoding decodeRawTriples hphysical

/-- The triple decoding program decodes the bits in triples. -/
@[simp] theorem decodeRawTriplesProgram_run (bits : List Bool) :
    decodeRawTriplesProgram.run bits = decodeRawTriples bits := rfl

end SymPlGH.Bridge.AlphabetDecodeMachine
