module

public import SymPlGH.Bridge.Challenge.ChallengeRationalPairMachine
public import SymPlGH.Bridge.Challenge.ChallengeNaturalMachine
public import SymPlGH.Complexity.Structured.OfPolytime
public import SymPlGH.Assembly.Collapse

/-!
# Counting problems from structured programs, and counting programs under a collapse

The bracketed pair parser of the statement reads any pair of bit words `[x, w]` into the integrated product word of
two raw bit strings (`bitPairPolytimeWitness`). With the one-symbol Boolean answer codec, a structured program on
pairs of bit strings is a verifier of the public counting model (`CountingProblem.ofProgram`). Conversely, under
`CountingCollapse` the count of every public counting problem is a structured program from raw bit strings to
naturals (`countProgramOfCollapse`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Bridge.RationalPairMachine

open SymPlGH SymPlGH.Statement SymPlGH.Complexity.TM2Run SymPlGH.Bridge

/-- The public verifier pair word is the statement's bracketed pair of bit words. -/
theorem encodeBitPair_eq (pair : List Bool × List Bool) :
    PlanarCounting.Statement.encodeBitPair pair = encodePair encodeBits encodeBits pair :=
  rfl

/-- The pair parser reads a bracketed pair of bit words into the product word of two raw bit strings. -/
def bitPair_evalsInTime (first second : List Bool) :
    StateTransition.EvalsToInTime machine.step
      (Turing.initList machine (encodePair encodeBits encodeBits (first, second)))
      (some (Turing.haltList machine
        ((prodBitEncoding bitstringEncoding bitstringEncoding).encode (first, second))))
      (2 * (encodePair encodeBits encodeBits (first, second)).length + 1) := by
  let input := encodePair encodeBits encodeBits (first, second)
  have hinput :
      input.reverse =
        .ket :: second.reverse.map Computability.Γ'.bit ++
          .comma :: first.reverse.map Computability.Γ'.bit ++ [.bra] := by
    simp [input, encodePair, encodeBits, List.reverse_append, List.map_reverse, List.append_assoc]
  have houtput :
      (prodBitEncoding bitstringEncoding bitstringEncoding).encode (first, second) =
        productFirstPayload first ++ true :: second := by
    simp [prodBitEncoding_encode, productFirstFrame_eq_payload_append, bitstringEncoding_encode,
      List.append_assoc]
  have scan := scan_evalsInTime none input [] []
  have ket := evalsToInTimeOne machine.step
    (step_denominator_ket none
      (second.reverse.map Computability.Γ'.bit ++
        .comma :: first.reverse.map Computability.Γ'.bit ++ [.bra]) [])
  have den := denominatorBits_evalsInTime
    (some .ket) second.reverse
    (first.reverse.map Computability.Γ'.bit ++ [.bra]) []
  have num := numeratorBits_evalsInTime
    (some .comma) first.reverse (true :: second)
  have firstTwo :=
    StateTransition.EvalsToInTime.trans
      machine.step (input.length + 1) 1
      (cfg .scan none input [] [])
      (cfg .denominator none [] input.reverse [])
      (some (cfg .denominator (some .ket) []
        (second.reverse.map Computability.Γ'.bit ++
          .comma :: first.reverse.map Computability.Γ'.bit ++ [.bra]) []))
      (by simpa using scan)
      (by simpa [hinput] using ket)
  have firstThree :=
    StateTransition.EvalsToInTime.trans
      machine.step (input.length + 2)
      (second.reverse.length + 1)
      (cfg .scan none input [] [])
      (cfg .denominator (some .ket) []
        (second.reverse.map Computability.Γ'.bit ++
          .comma :: first.reverse.map Computability.Γ'.bit ++ [.bra]) [])
      (some (cfg .numerator (some .comma) []
        (first.reverse.map Computability.Γ'.bit ++ [.bra])
        (true :: second)))
      (by convert firstTwo using 1; omega)
      (by simpa using den)
  have complete :=
    StateTransition.EvalsToInTime.trans
      machine.step
      (input.length + 2 + (second.reverse.length + 1))
      (first.reverse.length + 1)
      (cfg .scan none input [] [])
      (cfg .numerator (some .comma) []
        (first.reverse.map Computability.Γ'.bit ++ [.bra])
        (true :: second))
      (some (Turing.haltList machine
        (productFirstPayload first ++ true :: second)))
      (by convert firstThree using 1; omega)
      (by simpa using num)
  convert complete using 1 <;>
    simp [initList_eq_cfg, houtput, input, encodePair, encodeBits, List.length_reverse]; omega

/-- **The public verifier pair word read as a product of two raw bit strings.** -/
noncomputable def bitPairPolytimeWitness :
    Turing.TM2ComputableInPolyTime
      PlanarCounting.Statement.encodeBitPair
      (prodBitEncoding bitstringEncoding bitstringEncoding).encode
      (id : List Bool × List Bool → List Bool × List Bool) where
  tm := machine
  inputAlphabet := Equiv.refl Computability.Γ'
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.C 1 + Polynomial.C 2 * Polynomial.X
  outputsFun pair := by
    unfold Turing.TM2OutputsInTime
    rcases pair with ⟨first, second⟩
    convert bitPair_evalsInTime first second using 1 <;>
      simp [encodeBitPair_eq]; omega

end SymPlGH.Bridge.RationalPairMachine

namespace PlanarCounting.Statement

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured

/-- Writing a Boolean as the one statement symbol of its bit has a linear-time machine. -/
noncomputable def boolToStatementPolytimeWitness :
    Turing.TM2ComputableInPolyTime boolBitEncoding.encode encodeBool (id : Bool → Bool) where
  tm := (SymPlGH.Complexity.TM2SymbolMap.mapWordPolytimeWitness Computability.Γ'.bit).tm
  inputAlphabet := (SymPlGH.Complexity.TM2SymbolMap.mapWordPolytimeWitness Computability.Γ'.bit).inputAlphabet
  outputAlphabet := (SymPlGH.Complexity.TM2SymbolMap.mapWordPolytimeWitness Computability.Γ'.bit).outputAlphabet
  time := (SymPlGH.Complexity.TM2SymbolMap.mapWordPolytimeWitness Computability.Γ'.bit).time
  outputsFun b := by
    simpa [encodeBool] using
      (SymPlGH.Complexity.TM2SymbolMap.mapWordPolytimeWitness Computability.Γ'.bit).outputsFun
        (boolBitEncoding.encode b)

/-- **A counting problem of the public model from a structured verifier** on pairs of raw bit strings. -/
def CountingProblem.ofProgram (witnessLength : Polynomial ℕ)
    (V : Program (List Bool × List Bool) Bool (prodBitEncoding bitstringEncoding bitstringEncoding)
      boolBitEncoding) : CountingProblem where
  witnessLength := witnessLength
  accepts x w := V.run (x, w)
  verifier := by
    have first := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
      ⟨SymPlGH.Bridge.RationalPairMachine.bitPairPolytimeWitness⟩ V.polytime
    have second := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses first
      ⟨boolToStatementPolytimeWitness⟩
    obtain ⟨machine⟩ := second
    exact ⟨{
      tm := machine.tm
      inputAlphabet := machine.inputAlphabet
      outputAlphabet := machine.outputAlphabet
      time := machine.time
      outputsFun := fun xy => by simpa [Function.comp_def] using machine.outputsFun xy }⟩

@[simp] theorem CountingProblem.ofProgram_count (witnessLength : Polynomial ℕ)
    (V : Program (List Bool × List Bool) Bool (prodBitEncoding bitstringEncoding bitstringEncoding)
      boolBitEncoding) (x : List Bool) :
    (CountingProblem.ofProgram witnessLength V).count x =
      ∑ witness : Fin (witnessLength.eval x.length) → Bool,
        if V.run (x, List.ofFn witness) then 1 else 0 :=
  rfl

end PlanarCounting.Statement

namespace SymPlGH.GHStatement

open PlanarCounting.Statement SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured

/-- Retagging a raw bit string as public statement symbols, as an encoding change of the identity. -/
noncomputable def bitsToPublicPolytimeWitness :
    Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) PlanarCounting.Statement.encodeBits
      (id : List Bool → List Bool) where
  tm := SymPlGH.Bridge.encodeBitsPolytimeWitness.tm
  inputAlphabet := SymPlGH.Bridge.encodeBitsPolytimeWitness.inputAlphabet
  outputAlphabet := SymPlGH.Bridge.encodeBitsPolytimeWitness.outputAlphabet
  time := SymPlGH.Bridge.encodeBitsPolytimeWitness.time
  outputsFun x := SymPlGH.Bridge.encodeBitsPolytimeWitness.outputsFun x

/-- Reading a public binary natural into the integrated natural encoding. -/
noncomputable def publicToNaturalPolytimeWitness :
    Turing.TM2ComputableInPolyTime PlanarCounting.Statement.encodeNat natBitEncoding.encode (id : ℕ → ℕ) where
  tm := SymPlGH.Bridge.statementToNaturalPolytimeWitness.tm
  inputAlphabet := SymPlGH.Bridge.statementToNaturalPolytimeWitness.inputAlphabet
  outputAlphabet := SymPlGH.Bridge.statementToNaturalPolytimeWitness.outputAlphabet
  time := SymPlGH.Bridge.statementToNaturalPolytimeWitness.time
  outputsFun n := SymPlGH.Bridge.statementToNaturalPolytimeWitness.outputsFun n

/-- **Under `CountingCollapse` the count of a counting problem is a structured program** from raw bit strings to
binary naturals. -/
noncomputable def countProgramOfCollapse (collapse : CountingCollapse) (p : CountingProblem) :
    Program (List Bool) ℕ bitstringEncoding natBitEncoding :=
  Program.ofPolytime bitstringEncoding natBitEncoding p.count (by
    have first := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
      ⟨bitsToPublicPolytimeWitness⟩ (collapse p)
    have second := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses first
      ⟨publicToNaturalPolytimeWitness⟩
    obtain ⟨machine⟩ := second
    exact ⟨{
      tm := machine.tm
      inputAlphabet := machine.inputAlphabet
      outputAlphabet := machine.outputAlphabet
      time := machine.time
      outputsFun := fun x => by simpa [Function.comp_def, bitstringEncoding_encode] using machine.outputsFun x }⟩)

@[simp] theorem countProgram_of_collapse_run (collapse : CountingCollapse) (p : CountingProblem) (x : List Bool) :
    (countProgramOfCollapse collapse p).run x = p.count x :=
  rfl

end SymPlGH.GHStatement
