module

public import SymPlGH.Complexity.TM2.InsertBraAfterComma
public import SymPlGH.Statement.BinaryPlanarCSPEncodingProperties
public import SymPlGH.Bridge.Challenge.ChallengeNesting
public import SymPlGH.Bridge.Challenge.ChallengeAlphabetMachine
public import SymPlGH.Bridge.Challenge.ChallengeAlphabetDecodeMachine
public import SymPlGH.Complexity.Structured.OfPolytime

/-!
# Bracketed variable entries in the public binary CSP word

The statement serializes a variable as a binary natural followed by a
closing bracket. Each list separator can be followed by an opening bracket,
so that the depth-aware list scanner sees a wrapped entry. This
module proves the exact word equation and unique decoding of the result.
-/

@[expose] public section

namespace BinaryPlanarCSP.Statement

open PlanarCounting.Statement
open SymPlGH.Complexity.TM2InsertBraAfterComma
open SymPlGH.Bridge
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- The bracketed public word of a variable. -/
def encodeWrappedVariable {n : ℕ} (v : Fin n) : List Alphabet :=
  .bra :: encodeVariable v

/-- The encoding of a variable is wrapped. -/
theorem wrapped_encodeWrappedVariable {n : ℕ} (v : Fin n) :
    WrappedBracketWord (encodeWrappedVariable v) := by
  refine ⟨encodeNat v.val, bracketWord_encodeNat _, ?_⟩
  simp [encodeWrappedVariable, encodeVariable]

/-- Wrapped variable words are prefix-free: equal concatenations have equal heads and tails. -/
theorem encodeWrappedVariable_prefix_cancel {n : ℕ}
    (a b : Fin n) (tail₁ tail₂ : List Alphabet)
    (h : encodeWrappedVariable a ++ tail₁ =
      encodeWrappedVariable b ++ tail₂) :
    a = b ∧ tail₁ = tail₂ := by
  have hword :
      encodeNat a.val ++ .ket :: tail₁ =
        encodeNat b.val ++ .ket :: tail₂ := by
    simpa [encodeWrappedVariable, encodeVariable,
      List.append_assoc] using (List.cons.inj h).2
  have hnoA : Computability.Γ'.ket ∉ encodeNat a.val := by
    simp [encodeNat]
  have hnoB : Computability.Γ'.ket ∉ encodeNat b.val := by
    simp [encodeNat]
  obtain ⟨hnat, htail⟩ :=
    SymPlGH.Statement.append_marker_inj .ket
      (encodeNat a.val) tail₁ (encodeNat b.val) tail₂
      hnoA hnoB hword
  exact ⟨Fin.ext (PlanarCounting.Statement.encodeNat_injective hnat), htail⟩

/-- The encoding of variables is injective. -/
theorem encodeWrappedVariable_injective {n : ℕ} :
    Function.Injective (encodeWrappedVariable (n := n)) := by
  intro a b h
  exact (encodeWrappedVariable_prefix_cancel a b [] []
    (by simpa using h)).1

/-- The encoding of lists of variables is injective. -/
theorem encodeWrappedVariableList_injective {n : ℕ} :
    Function.Injective
      (encodeList (encodeWrappedVariable (n := n))) := by
  intro xs ys h
  exact (SymPlGH.Statement.encodeList_prefix_cancel_of_element
    encodeWrappedVariable encodeWrappedVariable_prefix_cancel
    xs ys [] [] (by
      simpa [encodeList, SymPlGH.Statement.encodeList] using h)).1

/-- Inserting brackets after commas commutes with concatenation. -/
theorem insertBraAfterComma_append (first second : List Alphabet) :
    insertBraAfterComma (first ++ second) =
      insertBraAfterComma first ++ insertBraAfterComma second := by
  simp [insertBraAfterComma, List.flatMap_append]

/-- Inserting opening brackets after commas puts an opening bracket after a leading comma and
    continues on the rest. -/
theorem insertBraAfterComma_comma_cons (word : List Alphabet) :
    insertBraAfterComma (.comma :: word) =
      .comma :: .bra :: insertBraAfterComma word := by
  simp [insertBraAfterComma, expand]

/-- Inserting brackets after commas does nothing on a word without commas. -/
theorem insertBraAfterComma_eq_self_of_noComma
    (word : List Alphabet)
    (hno : Computability.Γ'.comma ∉ word) :
    insertBraAfterComma word = word := by
  induction word with
  | nil => rfl
  | cons symbol remaining ih =>
      have hs : symbol ≠ .comma := by
        intro heq
        exact hno (by simp [heq])
      have hr : .comma ∉ remaining := by
        intro hm
        exact hno (by simp [hm])
      have htail : List.flatMap expand remaining = remaining := by
        simpa [insertBraAfterComma] using ih hr
      simp [insertBraAfterComma, expand, hs, htail]

/-- Inserting brackets after commas leaves a variable word unchanged. -/
theorem insertBraAfterComma_encodeVariable {n : ℕ} (v : Fin n) :
    insertBraAfterComma (encodeVariable v) = encodeVariable v := by
  apply insertBraAfterComma_eq_self_of_noComma
  simp [encodeVariable, encodeNat]

/-- Inserting brackets after commas turns an encoded variable list into the list of wrapped
    variable words. -/
theorem insertBraAfterComma_encodeVariableList {n : ℕ}
    (values : List (Fin n)) :
    insertBraAfterComma (encodeList encodeVariable values) =
      encodeList encodeWrappedVariable values := by
  have hinner (entries : List (Fin n)) :
      insertBraAfterComma
        (entries.flatMap (fun v => .comma :: encodeVariable v)) =
        entries.flatMap (fun v => .comma :: encodeWrappedVariable v) := by
    induction entries with
    | nil => rfl
    | cons v rest ih =>
        simp only [List.flatMap_cons]
        rw [insertBraAfterComma_append,
          insertBraAfterComma_comma_cons,
          insertBraAfterComma_encodeVariable, ih]
        rfl
  calc
    insertBraAfterComma (encodeList encodeVariable values) =
        .bra :: insertBraAfterComma
          (values.flatMap (fun v => .comma :: encodeVariable v)) ++
          [.ket] := by
        simp [encodeList, insertBraAfterComma, expand]
    _ = .bra ::
        values.flatMap (fun v => .comma :: encodeWrappedVariable v) ++
        [.ket] := by rw [hinner]
    _ = encodeList encodeWrappedVariable values := rfl

/-- The canonical list of variables is wrapped by a standard TM2, with
the output remaining in the public symbol alphabet. -/
noncomputable def wrapVariableListWordWitness (n : ℕ) :
    Turing.TM2ComputableInPolyTime
      (encodeList (encodeVariable (n := n)))
      (encodeList (encodeWrappedVariable (n := n)))
      (id : List (Fin n) → List (Fin n)) where
  tm := insertBraAfterCommaPolytimeWitness.tm
  inputAlphabet := insertBraAfterCommaPolytimeWitness.inputAlphabet
  outputAlphabet := insertBraAfterCommaPolytimeWitness.outputAlphabet
  time := insertBraAfterCommaPolytimeWitness.time
  outputsFun values := by
    simpa [insertBraAfterComma_encodeVariableList] using
      insertBraAfterCommaPolytimeWitness.outputsFun
        (encodeList encodeVariable values)

/-- The source and target Boolean codes of the list wrapper are both
injective. The machine pays for its source word and a linear expansion. -/
noncomputable def wrapVariableListProgram (n : ℕ) :
    SymPlGH.Complexity.Structured.Program
      (List (Fin n)) (List (Fin n))
      (SymPlGH.Bridge.bitizedEncoding
        (encodeList encodeVariable) encodeVariableList_injective)
      (SymPlGH.Bridge.bitizedEncoding
        (encodeList encodeWrappedVariable)
        encodeWrappedVariableList_injective) := by
  let source := SymPlGH.Bridge.bitizedEncoding
    (encodeList (encodeVariable (n := n)))
      encodeVariableList_injective
  let target := SymPlGH.Bridge.bitizedEncoding
    (encodeList (encodeWrappedVariable (n := n)))
      encodeWrappedVariableList_injective
  have hsource (values : List (Fin n)) :
      (encodeList encodeVariable values).length ≤
        Polynomial.X.eval (source.encode values).length := by
    simp [source, SymPlGH.Bridge.bitizedEncoding_encode,
      SymPlGH.Bridge.encodeAlphabetWord_length]
    omega
  have hraw : Nonempty
      (Turing.TM2ComputableInPolyTime source.encode
        (encodeList encodeWrappedVariable)
        (id : List (Fin n) → List (Fin n))) := by
    simpa [Function.comp_def, source] using
      (tm2Polytime_comp_of_output_length
        ⟨SymPlGH.Bridge.AlphabetDecodeMachine.unbitizeInputWitness
          (encodeList encodeVariable) encodeVariableList_injective⟩
        ⟨wrapVariableListWordWitness n⟩
        Polynomial.X hsource)
  have htarget (values : List (Fin n)) :
      (encodeList encodeWrappedVariable values).length ≤
        (Polynomial.C 2 * Polynomial.X).eval
          (source.encode values).length := by
    have hlen := length_insertBraAfterComma_le
      (encodeList encodeVariable values)
    rw [insertBraAfterComma_encodeVariableList] at hlen
    simp [source, SymPlGH.Bridge.bitizedEncoding_encode,
      SymPlGH.Bridge.encodeAlphabetWord_length]
    omega
  have hmachine : Nonempty
      (Turing.TM2ComputableInPolyTime
        source.encode target.encode
        (id : List (Fin n) → List (Fin n))) := by
    simpa [Function.comp_def, source, target] using
      (tm2Polytime_comp_of_output_length hraw
        ⟨SymPlGH.Bridge.AlphabetMachine.bitizeOutputWitness
          (encodeList encodeWrappedVariable)
          encodeWrappedVariableList_injective⟩
        (Polynomial.C 2 * Polynomial.X) htarget)
  exact Program.ofPolytime source target id hmachine

/-- Running `wrapVariableListProgram` on `values` returns `values`. -/
@[simp] theorem wrapVariableListProgram_run (n : ℕ)
    (values : List (Fin n)) :
    (wrapVariableListProgram n).run values = values := rfl

end BinaryPlanarCSP.Statement
