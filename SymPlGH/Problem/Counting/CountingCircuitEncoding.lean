module

public import SymPlGH.Problem.Counting.CountingThreeCNF

/-!
# Canonical public words for sequential Boolean circuits

A gate is recorded as a fixed three-number row: constructor tag and two
argument indices, with zero padding for unused arguments.  The complete
word also records the input count, gate count and selected output gate.
The row format is read by the standard TM2 CNF writer; this module
establishes the public coding and its mathematical injectivity.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Statement

namespace SequentialBooleanGate

/-- Fixed-width numeric description of a gate.  The tag identifies the
constructor, so padding never causes an ambiguity. -/
def rawWord {inputs index : ℕ} :
    SequentialBooleanGate inputs index → List ℕ
  | .falseGate => [0, 0, 0]
  | .trueGate => [1, 0, 0]
  | .input external => [2, external.val, 0]
  | .neg prior => [3, prior.val, 0]
  | .conj first second => [4, first.val, second.val]

/-- The constructor and every referenced variable can be recovered
from the fixed-width row, including when an index is zero. -/
theorem rawWord_injective {inputs index : ℕ} :
    Function.Injective
      (rawWord : SequentialBooleanGate inputs index → List ℕ) := by
  intro first second h
  cases first <;> cases second <;>
    simp [rawWord, Fin.ext_iff] at h ⊢ <;> exact h

end SequentialBooleanGate

namespace SequentialBooleanCircuit

variable {inputs gates : ℕ}

/-- The physical order of rows is the gate order. -/
def rawGateRows (circuit : SequentialBooleanCircuit inputs gates) :
    List (List ℕ) :=
  List.ofFn (fun index : Fin gates => (circuit.gate index).rawWord)

/-- Raw rows determine the gate function once the input and gate widths
are fixed. -/
theorem gate_eq_of_rawGateRows_eq
    (first second : SequentialBooleanCircuit inputs gates)
    (hrows : first.rawGateRows = second.rawGateRows) :
    first.gate = second.gate := by
  funext index
  apply SequentialBooleanGate.rawWord_injective
  exact congrFun (List.ofFn_injective hrows) index

private theorem encodeNatList_prefix_cancel
    (first second : List ℕ) (tail₁ tail₂ : List Alphabet)
    (h : encodeList encodeNat first ++ tail₁ =
      encodeList encodeNat second ++ tail₂) :
    first = second ∧ tail₁ = tail₂ := by
  let payload (xs : List ℕ) : List Alphabet :=
    [Computability.Γ'.bra] ++
      xs.flatMap (fun n => Computability.Γ'.comma :: encodeNat n)
  have hshape :
      payload first ++ Computability.Γ'.ket :: tail₁ =
        payload second ++ Computability.Γ'.ket :: tail₂ := by
    simpa [encodeList, payload, List.append_assoc] using h
  obtain ⟨hpayload, htail⟩ :=
    append_marker_inj Computability.Γ'.ket
      (payload first) tail₁ (payload second) tail₂
      (by simp [payload, encodeNat])
      (by simp [payload, encodeNat]) hshape
  have hcode : encodeList encodeNat first =
      encodeList encodeNat second := by
    simpa [encodeList, payload] using
      congrArg (fun word => word ++ [Computability.Γ'.ket]) hpayload
  exact ⟨encodeNatList_injective hcode, htail⟩

/-- Nested framed numeric lists retain every gate row. -/
theorem encodeRawGateRows_injective :
    Function.Injective (encodeList (encodeList encodeNat)) := by
  intro first second h
  exact (encodeList_prefix_cancel_of_element
    (encodeList encodeNat) encodeNatList_prefix_cancel
    first second [] [] (by simpa using h)).1

/-- Complete canonical circuit word.  The gate count is explicit even
though it also equals the row-table length, so a TM2 writer can
read its loop bound before scanning the table. -/
def encode (circuit : SequentialBooleanCircuit inputs gates) :
    List Alphabet :=
  encodePair ThreeCNF.encodeUnaryCount
    (encodePair ThreeCNF.encodeUnaryCount
      (encodePair encodeNat
        (encodeList (encodeList encodeNat))))
    (inputs, (gates, (circuit.output.val, circuit.rawGateRows)))

private theorem encodeNumericCircuitTuple_injective :
    Function.Injective
      (encodePair ThreeCNF.encodeUnaryCount
        (encodePair ThreeCNF.encodeUnaryCount
          (encodePair encodeNat
            (encodeList (encodeList encodeNat))))) := by
  have hunary : Function.Injective ThreeCNF.encodeUnaryCount := by
    intro first second h
    have hlength := congrArg List.length h
    simpa [ThreeCNF.encodeUnaryCount] using hlength
  have hlast : Function.Injective
      (encodePair encodeNat
        (encodeList (encodeList encodeNat))) :=
    encodePair_injective_of_noComma encodeNat
      (encodeList (encodeList encodeNat))
      encodeNat_injective encodeRawGateRows_injective
      (by intro n; simp [encodeNat])
  have hmiddle : Function.Injective
      (encodePair ThreeCNF.encodeUnaryCount
        (encodePair encodeNat
          (encodeList (encodeList encodeNat)))) :=
    encodePair_injective_of_noComma ThreeCNF.encodeUnaryCount _
      hunary hlast
      (by intro n; simp [ThreeCNF.encodeUnaryCount])
  exact encodePair_injective_of_noComma ThreeCNF.encodeUnaryCount _
    hunary hmiddle
    (by intro n; simp [ThreeCNF.encodeUnaryCount])

/-- For fixed widths, the public word determines the output gate and
every gate row, hence the entire typed circuit. -/
theorem encode_injective :
    Function.Injective
      (encode : SequentialBooleanCircuit inputs gates → List Alphabet) := by
  intro first second h
  have htuple :
      (inputs, (gates, (first.output.val, first.rawGateRows))) =
        (inputs, (gates, (second.output.val, second.rawGateRows))) :=
    encodeNumericCircuitTuple_injective h
  have houtput : first.output.val = second.output.val :=
    congrArg (fun row : ℕ × (ℕ × (ℕ × List (List ℕ))) => row.2.2.1)
      htuple
  have hrows : first.rawGateRows = second.rawGateRows :=
    congrArg (fun row : ℕ × (ℕ × (ℕ × List (List ℕ))) => row.2.2.2)
      htuple
  cases first with
  | mk firstGate firstOutput =>
    cases second with
    | mk secondGate secondOutput =>
      have hgate : firstGate = secondGate :=
        gate_eq_of_rawGateRows_eq _ _ hrows
      have hout : firstOutput = secondOutput := Fin.ext houtput
      cases hgate
      cases hout
      rfl

end SequentialBooleanCircuit

/-- Circuits of variable width are still a single encodable source
type; the dependent widths carry no unrecorded information. -/
abbrev AnySequentialBooleanCircuit :=
  Σ inputs : ℕ, Σ gates : ℕ, SequentialBooleanCircuit inputs gates

namespace AnySequentialBooleanCircuit

/-- The public word of a circuit of any size. -/
def encode (circuit : AnySequentialBooleanCircuit) : List Alphabet :=
  circuit.2.2.encode

/-- The public word encoding of circuits is injective. -/
theorem encode_injective : Function.Injective encode := by
  rintro ⟨firstInputs, firstGates, first⟩
    ⟨secondInputs, secondGates, second⟩ h
  have htuple :
      (firstInputs, (firstGates,
        (first.output.val, first.rawGateRows))) =
      (secondInputs, (secondGates,
        (second.output.val, second.rawGateRows))) :=
    SequentialBooleanCircuit.encodeNumericCircuitTuple_injective h
  have hinputs : firstInputs = secondInputs :=
    congrArg (fun row : ℕ × (ℕ × (ℕ × List (List ℕ))) => row.1)
      htuple
  cases hinputs
  have hgates : firstGates = secondGates :=
    congrArg (fun row : ℕ × (ℕ × (ℕ × List (List ℕ))) => row.2.1)
      htuple
  cases hgates
  have hcircuit : first = second :=
    SequentialBooleanCircuit.encode_injective h
  cases hcircuit
  rfl

end AnySequentialBooleanCircuit

end SymPlGH.Problem
