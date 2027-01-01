module

public import SymPlGH.Problem.Planar.PlanarBinaryCSPVariableListParser
public import SymPlGH.Complexity.TM2.InsertCommaAfterBra
public import SymPlGH.Problem.Planar.PlanarPottsNaturalListParser
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.Constant
public import SymPlGH.Complexity.TM2.OutputSize

/-!
# Reading one wrapped public CSP variable

A separator inserted after the opening bracket turns a wrapped variable
word into the public singleton natural list. The finite natural-list
parser reads that list, and a framed selector returns its sole entry.
-/

@[expose] public section

namespace BinaryPlanarCSP.Statement

open SymPlGH
open PlanarCounting.Statement
open SymPlGH.Bridge
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2InsertCommaAfterBra
open SymPlGH.Complexity.TM2InsertBraAfterComma

/-- Swapping brackets and commas leaves the encoding of a natural number unchanged. -/
theorem swapBraComma_encodeNat (value : ℕ) :
    (encodeNat value).map swapBraComma = encodeNat value := by
  simp [encodeNat, List.map_map, Function.comp_def,
    swapBraComma]

/-- Inserting a comma after the opening bracket of a wrapped variable gives the list encoding of
    its value. -/
theorem insertCommaAfterBra_encodeWrappedVariable {n : ℕ}
    (v : Fin n) :
    insertCommaAfterBra (encodeWrappedVariable v) =
      encodeList encodeNat [v.val] := by
  have hswap :
      (encodeWrappedVariable v).map swapBraComma =
        .comma :: (encodeNat v.val ++ [.ket]) := by
    simp [encodeWrappedVariable, encodeVariable,
      swapBraComma, swapBraComma_encodeNat]
  have hno : Computability.Γ'.comma ∉
      encodeNat v.val ++ [Computability.Γ'.ket] := by
    simp [encodeNat]
  calc
    insertCommaAfterBra (encodeWrappedVariable v) =
        (insertBraAfterComma
          (Computability.Γ'.comma ::
            (encodeNat v.val ++ [Computability.Γ'.ket]))).map
          swapBraComma := by rw [insertCommaAfterBra, hswap]
    _ = (Computability.Γ'.comma :: Computability.Γ'.bra ::
          (encodeNat v.val ++ [Computability.Γ'.ket])).map
          swapBraComma := by
        rw [BinaryPlanarCSP.Statement.insertBraAfterComma_comma_cons,
          BinaryPlanarCSP.Statement.insertBraAfterComma_eq_self_of_noComma
            _ hno]
    _ = encodeList encodeNat [v.val] := by
        simp [encodeList, swapBraComma,
          swapBraComma_encodeNat, List.map_append]

/-- One wrapped variable is converted into the public singleton natural
list by the fixed-symbol insertion machine. -/
noncomputable def wrappedVariableToNaturalListWordWitness (n : ℕ) :
    Turing.TM2ComputableInPolyTime
      (encodeWrappedVariable (n := n))
      (encodeList encodeNat)
      (fun v : Fin n => [v.val]) where
  tm := insertCommaAfterBraPolytimeWitness.tm
  inputAlphabet := insertCommaAfterBraPolytimeWitness.inputAlphabet
  outputAlphabet := insertCommaAfterBraPolytimeWitness.outputAlphabet
  time := insertCommaAfterBraPolytimeWitness.time
  outputsFun v := by
    simpa [insertCommaAfterBra_encodeWrappedVariable] using
      insertCommaAfterBraPolytimeWitness.outputsFun
        (encodeWrappedVariable v)

/-- The public word, bitized for structured programs, is read as one
canonical framed natural. -/
noncomputable def wrappedVariableToSingletonFramed (n : ℕ) :
    Program (Fin n) (List ℕ)
      (bitizedEncoding encodeWrappedVariable
        encodeWrappedVariable_injective)
      (listBitEncoding natBitEncoding) := by
  let source := bitizedEncoding
    (encodeWrappedVariable (n := n))
      encodeWrappedVariable_injective
  have hword : Nonempty (Turing.TM2ComputableInPolyTime
      (encodeWrappedVariable (n := n))
      (listBitEncoding natBitEncoding).encode
      (fun v : Fin n => [v.val])) := by
    have h := TM2OutputSize.comp_polytime_witnesses
      ⟨wrappedVariableToNaturalListWordWitness n⟩
      ⟨SymPlGH.Problem.Potts.NaturalListParser.naturalListPolytimeWitness⟩
    simpa [Function.comp_def] using h
  have hmachine : Nonempty (Turing.TM2ComputableInPolyTime
      source.encode (listBitEncoding natBitEncoding).encode
      (fun v : Fin n => [v.val])) := by
    have h := TM2OutputSize.comp_polytime_witnesses
      ⟨AlphabetDecodeMachine.unbitizeInputWitness
        encodeWrappedVariable encodeWrappedVariable_injective⟩
      hword
    simpa [source, Function.comp_def] using h
  exact Program.ofPolytime source
    (listBitEncoding natBitEncoding) (fun v => [v.val]) hmachine

/-- The wrapped variable reader returns the singleton list of the variable's index. -/
@[simp] theorem wrappedVariableToSingletonFramed_run
    (n : ℕ) (v : Fin n) :
    (wrappedVariableToSingletonFramed n).run v = [v.val] := rfl

/-- The framed singleton is projected to the canonical binary natural. -/
noncomputable def wrappedVariableToNumeric (n : ℕ) :
    Program (Fin n) ℕ
      (bitizedEncoding encodeWrappedVariable
        encodeWrappedVariable_injective)
      natBitEncoding :=
  (((selectFramedListGetD natBitEncoding 0).comp
      ((constant (listBitEncoding natBitEncoding)
          natBitEncoding 0).fanout
        (Program.identity (listBitEncoding natBitEncoding)))).comp
    (wrappedVariableToSingletonFramed n)).transport
      Fin.val (fun _ => by simp)

/-- The wrapped variable converter returns the variable's index. -/
@[simp] theorem wrappedVariableToNumeric_run
    (n : ℕ) (v : Fin n) :
    (wrappedVariableToNumeric n).run v = v.val := rfl

/-- A complete public argument list becomes the ordinary framed numeric
scope, in its original order and with repetitions retained. -/
noncomputable def publicVariableListToNumeric (n : ℕ) :
    Program (List (Fin n)) (List ℕ)
      (bitizedEncoding (encodeList encodeVariable)
        encodeVariableList_injective)
      (listBitEncoding natBitEncoding) :=
  (mapFramedList (wrappedVariableToNumeric n)).comp
    (publicVariableListToFramedWords n)

/-- The public variable list converter returns the list of variable indices. -/
@[simp] theorem publicVariableListToNumeric_run
    (n : ℕ) (values : List (Fin n)) :
    (publicVariableListToNumeric n).run values =
      values.map Fin.val := rfl

end BinaryPlanarCSP.Statement
