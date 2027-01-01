module

public import SymPlGH.Complexity.PolynomialBound
public import SymPlGH.Encoding.List
public import SymPlGH.Encoding.Product

/-!
# Semantics and size contract for threaded framed-list folds

This module defines the machine-independent operation implemented by the
threaded list-fold host.  A state value is paired with a canonically framed
list.  The client operation

```text
State × Entry → State
```

is invoked once per physical list element, and each result becomes the state
supplied to the next invocation.

Polynomiality of one client call alone is not enough: repeated calls could
grow the encoded state exponentially.  `IntermediateStateSizeBound` therefore
requires one explicit polynomial bound for the state after every prefix of
the original input list.  The standard-machine endpoint consumes precisely
this invariant.
-/

@[expose] public section

namespace SymPlGH.Complexity.TM2ThreadedListFold

variable {State Entry : Type*}

/-- Public input encoding: one initial state followed by one framed list of
entries. -/
abbrev inputEncoding
    (stateEncoding : BitEncoding State)
    (entryEncoding : BitEncoding Entry) :
    BitEncoding (State × List Entry) :=
  prodBitEncoding stateEncoding
    (listBitEncoding entryEncoding)

/-- Encoding supplied to one client invocation. -/
abbrev stepInputEncoding
    (stateEncoding : BitEncoding State)
    (entryEncoding : BitEncoding Entry) :
    BitEncoding (State × Entry) :=
  prodBitEncoding stateEncoding entryEncoding

/-- Thread one state-transforming operation through a complete entry list. -/
def foldWords
    (step : State × Entry → State)
    (input : State × List Entry) :
    State :=
  input.2.foldl
    (fun state entry => step (state, entry))
    input.1

/-- State reached after consuming one displayed prefix. -/
def stateAfter
    (step : State × Entry → State)
    (initial : State)
    (consumed : List Entry) :
    State :=
  consumed.foldl
    (fun state entry => step (state, entry))
    initial

/-- Folding over no entries returns the initial state. -/
@[simp]
theorem stateAfter_nil
    (step : State × Entry → State)
    (initial : State) :
    stateAfter step initial [] = initial :=
  rfl

/-- Folding over `consumed ++ [entry]` applies one step to the state after `consumed`. -/
@[simp]
theorem stateAfter_append_singleton
    (step : State × Entry → State)
    (initial : State)
    (consumed : List Entry)
    (entry : Entry) :
    stateAfter step initial (consumed ++ [entry]) =
      step (stateAfter step initial consumed, entry) := by
  simp [stateAfter, List.foldl_append]

/-- Folding over a concatenation folds over the second part from the state after the first. -/
@[simp]
theorem stateAfter_append
    (step : State × Entry → State)
    (initial : State)
    (first second : List Entry) :
    stateAfter step initial (first ++ second) =
      stateAfter step
        (stateAfter step initial first) second := by
  simp [stateAfter, List.foldl_append]

/-- The fold function on a state and entry list is the state after all entries. -/
@[simp]
theorem foldWords_eq_stateAfter
    (step : State × Entry → State)
    (initial : State)
    (entries : List Entry) :
    foldWords step (initial, entries) =
      stateAfter step initial entries :=
  rfl

/-- One polynomial controls the encoded state after every prefix of every
public input.  The suffix witnesses that the prefix is physically present
in the original framed list. -/
def IntermediateStateSizeBound
    (stateEncoding : BitEncoding State)
    (entryEncoding : BitEncoding Entry)
    (step : State × Entry → State)
    (bound : Polynomial ℕ) : Prop :=
  ∀ initial entries consumed remaining,
    entries = consumed ++ remaining →
      stateEncoding.size
          (stateAfter step initial consumed) ≤
        bound.eval
          ((inputEncoding stateEncoding
            entryEncoding).size
              (initial, entries))

/-- A consumed-state bound controls the final encoded result. -/
theorem finalState_size_le
    (stateEncoding : BitEncoding State)
    (entryEncoding : BitEncoding Entry)
    (step : State × Entry → State)
    (bound : Polynomial ℕ)
    (hbound :
      IntermediateStateSizeBound
        stateEncoding entryEncoding step bound)
    (initial : State)
    (entries : List Entry) :
    stateEncoding.size
        (foldWords step (initial, entries)) ≤
      bound.eval
        ((inputEncoding stateEncoding
          entryEncoding).size
            (initial, entries)) := by
  rw [foldWords_eq_stateAfter]
  exact
    hbound initial entries entries []
      (by simp)

/-- A prefix-state polynomial immediately supplies ordinary polynomial
output growth for the complete fold. -/
theorem foldWords_polynomialOutputSize
    (stateEncoding : BitEncoding State)
    (entryEncoding : BitEncoding Entry)
    (step : State × Entry → State)
    (constant exponent : ℕ)
    (hbound :
      IntermediateStateSizeBound
        stateEncoding entryEncoding step
        (SymPlGH.Complexity.monomialMajorant
          constant exponent)) :
    SymPlGH.Complexity.PolynomialOutputSize
      (inputEncoding stateEncoding entryEncoding)
      stateEncoding
      (foldWords step) := by
  refine ⟨constant, exponent, ?_⟩
  rintro ⟨initial, entries⟩
  simpa using
    finalState_size_le
      stateEncoding entryEncoding step
      (SymPlGH.Complexity.monomialMajorant
        constant exponent)
      hbound initial entries

/-- Every physical entry payload is bounded by the complete public input
word containing it. -/
theorem entrySize_le_inputSize
    (stateEncoding : BitEncoding State)
    (entryEncoding : BitEncoding Entry)
    (initial : State)
    {entry : Entry}
    {entries : List Entry}
    (hentry : entry ∈ entries) :
    entryEncoding.size entry ≤
      (inputEncoding stateEncoding
        entryEncoding).size
          (initial, entries) := by
  have helement :=
    elementSize_le_listBitEncodingSize
      entryEncoding hentry
  simp only [inputEncoding,
    prodBitEncoding_size] at ⊢
  omega

/-- The number of threaded client calls is bounded by the complete public
input length. -/
theorem entriesLength_le_inputSize
    (stateEncoding : BitEncoding State)
    (entryEncoding : BitEncoding Entry)
    (initial : State)
    (entries : List Entry) :
    entries.length ≤
      (inputEncoding stateEncoding
        entryEncoding).size
          (initial, entries) := by
  have hlength :=
    length_le_listBitEncodingSize
      entryEncoding entries
  simp only [inputEncoding,
    prodBitEncoding_size] at ⊢
  omega

end SymPlGH.Complexity.TM2ThreadedListFold
