module

public import SymPlGH.Bridge.Challenge.ChallengeFramedEncoding
public import SymPlGH.Encoding.Product
public import SymPlGH.Complexity.TM2.Run
public import SymPlGH.Complexity.TM2.OutputSize

/-!
# Physical expansion of an adaptive option tag

The structured option code starts with one Boolean constructor bit.
Once its payload is a bitized statement word, the public option word
differs only in that first bit: it is the three-bit code of the public
`Γ'` constructor symbol. A one-stack standard TM2 performs that fixed
prefix replacement in one transition and leaves the payload unchanged.
-/

@[expose] public section

namespace SymPlGH.Bridge.AdaptiveOptionTagMachine

open SymPlGH.Statement
open SymPlGH.Complexity.TM2Run
open Turing

/-- Replace the leading constructor bit by the public symbol's fixed
three-bit code. The empty case makes the raw function total. -/
def expandTag : List Bool → List Bool
  | [] => [false, true, true]
  | bit :: payload => bit :: (!bit) :: (!bit) :: payload

/-- Pop the tag, then push the three public code bits in reverse stack
order. The remaining bitized payload stays on the same stack. -/
abbrev machine : Turing.FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  m _ :=
    .pop () (fun _ bit => bit)
      (.push () (fun bit => !(bit.getD false))
        (.push () (fun bit => !(bit.getD false))
          (.push () (fun bit => bit.getD false)
            (.load (fun _ => none) .halt))))

/-- The complete raw tag replacement takes one TM2 transition. -/
theorem step (word : List Bool) :
    machine.step (Turing.initList machine word) =
      some (Turing.haltList machine (expandTag word)) := by
  cases word with
  | nil => rfl
  | cons bit payload => cases bit <;> rfl

/-- The timed run of the tag expansion machine on a word. -/
def run (word : List Bool) :
    StateTransition.EvalsToInTime machine.step
      (Turing.initList machine word)
      (some (Turing.haltList machine (expandTag word))) 1 :=
  evalsToInTimeOne machine.step (step word)

/-- The physical tag replacement has the exact structured-option
input and bitized-public-option output maps. -/
noncomputable def bitizePublicOptionWitness :
    Turing.TM2ComputableInPolyTime
      (optionBitEncoding alphabetWordBitEncoding).encode
      (fun decision : Option (List Alphabet) =>
        encodeAlphabetWord (encodeOption id decision))
      (id : Option (List Alphabet) → Option (List Alphabet)) where
  tm := machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := 1
  outputsFun decision := by
    unfold Turing.TM2OutputsInTime
    cases decision with
    | none =>
        simpa [optionBitEncoding, alphabetWordBitEncoding,
          encodeOption, encodeAlphabetWord, encodeAlphabetSymbol,
          expandTag] using run [false]
    | some word =>
        simpa [optionBitEncoding, alphabetWordBitEncoding,
          encodeOption, encodeAlphabetWord,
          encodeAlphabetSymbol, expandTag] using
          run (true :: encodeAlphabetWord word)

/-- Replace a bitized public constructor symbol by the single
structured-option tag bit. The two redundant symbol bits are discarded. -/
def contractTag : List Bool → List Bool
  | [] => [false]
  | bit :: [] => [bit]
  | bit :: _ :: [] => [bit]
  | bit :: _ :: _ :: payload => bit :: payload

/-- The inverse tag conversion on public option words. -/
abbrev contractMachine : Turing.FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  m _ :=
    .pop () (fun _ bit => bit)
      (.pop () (fun bit _ => bit)
        (.pop () (fun bit _ => bit)
          (.push () (fun bit => bit.getD false)
            (.load (fun _ => none) .halt))))

/-- The contraction machine halts after one step. -/
theorem contract_step (word : List Bool) :
    contractMachine.step (Turing.initList contractMachine word) =
      some (Turing.haltList contractMachine (contractTag word)) := by
  cases word with
  | nil => rfl
  | cons bit rest =>
      cases rest with
      | nil => cases bit <;> rfl
      | cons second rest =>
          cases rest with
          | nil => cases bit <;> cases second <;> rfl
          | cons third payload =>
              cases bit <;> cases second <;> cases third <;> rfl

/-- The timed run of the tag contraction machine on a word. -/
def contractRun (word : List Bool) :
    StateTransition.EvalsToInTime contractMachine.step
      (Turing.initList contractMachine word)
      (some (Turing.haltList contractMachine (contractTag word))) 1 :=
  evalsToInTimeOne contractMachine.step (contract_step word)

/-- A public option word, bitized symbol by symbol, is converted to
the structured option encoding without changing its semantic value. -/
noncomputable def contractPublicOptionWitness
    {α : Type} (word : α → List Alphabet)
    (hinj : Function.Injective word) :
    Turing.TM2ComputableInPolyTime
      (fun decision : Option α =>
        encodeAlphabetWord (encodeOption word decision))
      (optionBitEncoding (bitizedEncoding word hinj)).encode
      (id : Option α → Option α) where
  tm := contractMachine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := 1
  outputsFun decision := by
    unfold Turing.TM2OutputsInTime
    cases decision with
    | none =>
        simpa [optionBitEncoding, bitizedEncoding_encode,
          encodeOption, encodeAlphabetWord, encodeAlphabetSymbol,
          contractTag] using contractRun [false, true, true]
    | some value =>
        simpa [optionBitEncoding, bitizedEncoding_encode,
          encodeOption, encodeAlphabetWord,
          encodeAlphabetSymbol, contractTag] using
          contractRun (true :: false :: false ::
            encodeAlphabetWord (word value))

end SymPlGH.Bridge.AdaptiveOptionTagMachine
