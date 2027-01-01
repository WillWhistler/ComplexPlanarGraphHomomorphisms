module

public import SymPlGH.Problem.Planar.PlanarBinaryCSPSelectiveNormalization
public import SymPlGH.Problem.Planar.PlanarBinaryCSPNumericGraph
public import SymPlGH.Bridge.Challenge.ChallengeGenericListAdapters
public import SymPlGH.Complexity.EncodingInjectivityFromTM2

/-!
# Dimension-free public CSP grammar

The physical parser must be uniform across all declared variable counts.
The index words themselves do not contain the bound, so this grammar uses
ordinary natural indices and records the bound only in the outer header.
Official well-formed inputs map to this syntax without changing a symbol.
-/

@[expose] public section

namespace BinaryPlanarCSP.Statement

open SymPlGH
open PlanarCounting.Statement
open SymPlGH.Bridge
open SymPlGH.Complexity

/-- The public word of a variable index. -/
def encodeNumericVariable (value : ℕ) : List Alphabet :=
  encodeNat value ++ [.ket]

/-- The bracketed public word of a variable index. -/
def encodeWrappedNumericVariable (value : ℕ) : List Alphabet :=
  .bra :: encodeNumericVariable value

/-- The public word of a numeric constraint. -/
def encodeNumericConstraint
    (record : SymPlGH.Problem.CSP.RawConstraint) :
    List Alphabet :=
  encodePair encodeNat (encodeList encodeNumericVariable)
    record.serialise

/-- The balanced public word of a numeric constraint. -/
def encodeNormalizedNumericConstraint
    (record : SymPlGH.Problem.CSP.RawConstraint) :
    List Alphabet :=
  encodePair encodeNat (encodeList encodeWrappedNumericVariable)
    record.serialise

/-- The public word of a numeric instance. -/
def encodeNumericRawCode (code : SymPlGH.Problem.CSP.RawInstance) :
    List Alphabet :=
  encodePair encodeUnaryNat (encodeList encodeNumericConstraint)
    (code.variableCount, code.constraints)

/-- The public encoding of a variable is the numeric encoding of its index. -/
theorem encodeVariable_eq_numeric {n : ℕ} (v : Fin n) :
    encodeVariable v = encodeNumericVariable v.val := rfl

/-- The public encoding of a constraint occurrence is the numeric encoding of its numeric record. -/
theorem encodeConstraintOccurrence_eq_numeric {n : ℕ}
    (c : ConstraintOccurrence n) :
    encodeConstraintOccurrence c =
      encodeNumericConstraint c.toNumeric := by
  simp [encodeConstraintOccurrence, encodeNumericConstraint,
    encodePair, ConstraintOccurrence.toNumeric,
    SymPlGH.Problem.CSP.RawConstraint.serialise,
    encodeList, List.flatMap_map,
    encodeVariable_eq_numeric]

/-- Erasing the dependent bound from a public code does not rewrite its
encoded word. -/
theorem encodeRawCode_eq_numeric (code : RawCode) :
    encodeRawCode code = encodeNumericRawCode code.toNumeric := by
  simp [encodeRawCode, encodeNumericRawCode,
    encodePair, RawCode.toNumeric,
    encodeList, List.flatMap_map,
    encodeConstraintOccurrence_eq_numeric]

/-- The encoding of a numeric variable is wrapped. -/
theorem wrapped_encodeWrappedNumericVariable (value : ℕ) :
    WrappedBracketWord (encodeWrappedNumericVariable value) := by
  refine ⟨encodeNat value, bracketWord_encodeNat _, ?_⟩
  simp [encodeWrappedNumericVariable, encodeNumericVariable]

/-- Wrapped numeric variable words are prefix-free: equal concatenations have equal heads and
    tails. -/
theorem encodeWrappedNumericVariable_prefix_cancel
    (first second : ℕ) (tail₁ tail₂ : List Alphabet)
    (h : encodeWrappedNumericVariable first ++ tail₁ =
      encodeWrappedNumericVariable second ++ tail₂) :
    first = second ∧ tail₁ = tail₂ := by
  have hword :
      encodeNat first ++ .ket :: tail₁ =
        encodeNat second ++ .ket :: tail₂ := by
    simpa [encodeWrappedNumericVariable,
      encodeNumericVariable, List.append_assoc] using
      (List.cons.inj h).2
  have hnoA : Computability.Γ'.ket ∉ encodeNat first := by
    simp [encodeNat]
  have hnoB : Computability.Γ'.ket ∉ encodeNat second := by
    simp [encodeNat]
  obtain ⟨hnat, htail⟩ :=
    SymPlGH.Statement.append_marker_inj .ket
      (encodeNat first) tail₁ (encodeNat second) tail₂
      hnoA hnoB hword
  exact ⟨PlanarCounting.Statement.encodeNat_injective hnat, htail⟩

/-- The encoding of numeric variables is injective. -/
theorem encodeWrappedNumericVariable_injective :
    Function.Injective encodeWrappedNumericVariable := by
  intro a b h
  exact (encodeWrappedNumericVariable_prefix_cancel
    a b [] [] (by simpa using h)).1

/-- The encoding of lists of numeric variables is injective. -/
theorem encodeWrappedNumericVariableList_injective :
    Function.Injective (encodeList encodeWrappedNumericVariable) := by
  intro xs ys h
  exact (SymPlGH.Statement.encodeList_prefix_cancel_of_element
    encodeWrappedNumericVariable
    encodeWrappedNumericVariable_prefix_cancel
    xs ys [] []
    (by simpa [encodeList, SymPlGH.Statement.encodeList]
      using h)).1

/-- The encoding of a numeric constraint is wrapped. -/
theorem wrapped_encodeNormalizedNumericConstraint
    (record : SymPlGH.Problem.CSP.RawConstraint) :
    WrappedBracketWord (encodeNormalizedNumericConstraint record) := by
  apply wrapped_encodePair encodeNat
    (encodeList encodeWrappedNumericVariable)
  · exact bracketWord_encodeNat record.label
  · apply bracketWord_encodeList
    intro value _
    exact (wrapped_encodeWrappedNumericVariable value).bracket_word

/-- The encoding of numeric constraints is injective. -/
theorem encodeNormalizedNumericConstraint_injective :
    Function.Injective encodeNormalizedNumericConstraint := by
  intro first second h
  have hp : first.serialise = second.serialise :=
    SymPlGH.Statement.encodePair_injective_of_noComma
      encodeNat (encodeList encodeWrappedNumericVariable)
      PlanarCounting.Statement.encodeNat_injective
      encodeWrappedNumericVariableList_injective
      (by intro value; simp [encodeNat]) h
  exact SymPlGH.Problem.CSP.RawConstraint.ext first second
    (congrArg Prod.fst hp) (congrArg Prod.snd hp)

/-- The encoding of lists of numeric constraints is injective. -/
theorem encodeNormalizedNumericConstraintList_injective :
    Function.Injective
      (encodeList encodeNormalizedNumericConstraint) := by
  let word := encodeNormalizedNumericConstraint
  let elementBits := bitizedEncoding word
    encodeNormalizedNumericConstraint_injective
  let outputBits := listBitEncoding elementBits
  let scanner := Classical.choice
    (statement_wrapped_list_to_framed_polynomial_time
      word encodeNormalizedNumericConstraint_injective
      wrapped_encodeNormalizedNumericConstraint)
  exact input_injective_of_tm2_identity scanner
    outputBits.encode_injective

/-- After a comma, selective normalization wraps a numeric variable word. -/
theorem selectiveNormalizeFrom_numericVariable_afterComma
    (value : ℕ) :
    selectiveNormalizeFrom (some .comma)
      (encodeNumericVariable value) =
      encodeWrappedNumericVariable value := by
  let bounded : Fin (value + 1) := ⟨value, Nat.lt_succ_self value⟩
  simpa [bounded, encodeNumericVariable,
    encodeWrappedNumericVariable, encodeWrappedVariable,
    encodeVariable] using
    selectiveNormalizeFrom_variable_afterComma bounded

/-- Selective normalization of a comma followed by a numeric variable word wraps the variable word. -/
theorem selectiveNormalizeFrom_numericVariableEntry
    (previous : Option Alphabet) (value : ℕ)
    (hprevious : previous ≠ some .comma) :
    selectiveNormalizeFrom previous
      (.comma :: encodeNumericVariable value) =
      .comma :: encodeWrappedNumericVariable value := by
  rw [selectiveNormalizeFrom_comma previous _ hprevious,
    selectiveNormalizeFrom_numericVariable_afterComma]

/-- A comma followed by a numeric variable word ends with a closing bracket. -/
theorem lastSymbolFrom_numericVariableEntry
    (previous : Option Alphabet) (value : ℕ) :
    lastSymbolFrom previous
      (.comma :: encodeNumericVariable value) = some .ket := by
  simp [encodeNumericVariable, lastSymbolFrom,
    lastSymbolFrom_append_ket]

/-- Selective normalization wraps every numeric variable word in a comma-separated entry list. -/
theorem selectiveNormalizeFrom_numericVariableEntries
    (previous : Option Alphabet) (values : List ℕ)
    (hprevious : previous ≠ some .comma) :
    selectiveNormalizeFrom previous
      (values.flatMap
        (fun value => .comma :: encodeNumericVariable value) ++
          [.ket]) =
      values.flatMap
        (fun value => .comma :: encodeWrappedNumericVariable value) ++
          [.ket] := by
  induction values generalizing previous with
  | nil =>
      simpa using selectiveNormalizeFrom_ket previous hprevious
  | cons value rest ih =>
      simp only [List.flatMap_cons]
      conv_lhs =>
        rw [List.append_assoc, selectiveNormalizeFrom_append,
          selectiveNormalizeFrom_numericVariableEntry previous value
            hprevious,
          lastSymbolFrom_numericVariableEntry]
      rw [ih (some .ket) (by decide)]
      simp [List.append_assoc]

/-- Selective normalization of an encoded numeric variable list is the list of wrapped variable
    words. -/
theorem selectiveNormalizeFrom_numericVariableList
    (previous : Option Alphabet) (values : List ℕ) :
    selectiveNormalizeFrom previous
      (encodeList encodeNumericVariable values) =
      encodeList encodeWrappedNumericVariable values := by
  rw [show encodeList encodeNumericVariable values =
      .bra ::
        (values.flatMap
          (fun value => .comma :: encodeNumericVariable value) ++
          [.ket]) from rfl,
    selectiveNormalizeFrom_bra]
  simpa [encodeList] using
    selectiveNormalizeFrom_numericVariableEntries
      (some .bra) values (by decide)

/-- Selective normalization of an encoded numeric constraint is its normalized encoding. -/
theorem selectiveNormalizeFrom_numericConstraint
    (previous : Option Alphabet)
    (record : SymPlGH.Problem.CSP.RawConstraint) :
    selectiveNormalizeFrom previous
      (encodeNumericConstraint record) =
      encodeNormalizedNumericConstraint record := by
  have hsource : encodeNumericConstraint record =
      .bra ::
        (encodeNat record.label ++
          (.comma ::
            (encodeList encodeNumericVariable record.scope ++
              [.ket]))) := by
    simp [encodeNumericConstraint, encodePair,
      SymPlGH.Problem.CSP.RawConstraint.serialise,
      List.append_assoc]
  have htarget : encodeNormalizedNumericConstraint record =
      .bra ::
        (encodeNat record.label ++
          (.comma ::
            (encodeList encodeWrappedNumericVariable record.scope ++
              [.ket]))) := by
    simp [encodeNormalizedNumericConstraint, encodePair,
      SymPlGH.Problem.CSP.RawConstraint.serialise,
      List.append_assoc]
  have hno : Computability.Γ'.comma ∉
      encodeNat record.label := by
    simp [encodeNat]
  have hnat := selectiveNormalizeFrom_noComma
    (some (.bra : Alphabet)) (encodeNat record.label)
    (by decide) hno
  have hprev := lastSymbolFrom_noComma
    (some (.bra : Alphabet)) (encodeNat record.label)
    (by decide) hno
  have htail :
      selectiveNormalizeFrom
        (lastSymbolFrom (some .bra) (encodeNat record.label))
        (.comma ::
          (encodeList encodeNumericVariable record.scope ++ [.ket])) =
      .comma ::
        (encodeList encodeWrappedNumericVariable record.scope ++
          [.ket]) := by
    rw [selectiveNormalizeFrom_comma _ _ hprev,
      selectiveNormalizeFrom_append,
      selectiveNormalizeFrom_numericVariableList,
      lastSymbolFrom_encodeList,
      selectiveNormalizeFrom_ket (some .ket) (by decide)]
  rw [hsource, htarget, selectiveNormalizeFrom_bra,
    selectiveNormalizeFrom_append, hnat, htail]

/-- An encoded numeric constraint ends with a closing bracket. -/
theorem lastSymbolFrom_numericConstraint
    (previous : Option Alphabet)
    (record : SymPlGH.Problem.CSP.RawConstraint) :
    lastSymbolFrom previous
      (encodeNumericConstraint record) = some .ket := by
  unfold encodeNumericConstraint encodePair
  simpa [SymPlGH.Problem.CSP.RawConstraint.serialise,
    List.append_assoc] using
    lastSymbolFrom_append_ket previous
      ([Computability.Γ'.bra] ++ encodeNat record.label ++
        [Computability.Γ'.comma] ++
        encodeList encodeNumericVariable record.scope)

/-- Selective normalization of a comma followed by a numeric constraint word normalizes the
    constraint word. -/
theorem selectiveNormalizeFrom_numericConstraintEntry
    (previous : Option Alphabet)
    (record : SymPlGH.Problem.CSP.RawConstraint)
    (hprevious : previous ≠ some .comma) :
    selectiveNormalizeFrom previous
      (.comma :: encodeNumericConstraint record) =
      .comma :: encodeNormalizedNumericConstraint record := by
  rw [selectiveNormalizeFrom_comma previous _ hprevious,
    selectiveNormalizeFrom_numericConstraint]

/-- A comma followed by an encoded numeric constraint ends with a closing bracket. -/
theorem lastSymbolFrom_numericConstraintEntry
    (previous : Option Alphabet)
    (record : SymPlGH.Problem.CSP.RawConstraint) :
    lastSymbolFrom previous
      (.comma :: encodeNumericConstraint record) = some .ket := by
  exact lastSymbolFrom_numericConstraint (some .comma) record

/-- Selective normalization normalizes every numeric constraint word in a comma-separated entry
    list. -/
theorem selectiveNormalizeFrom_numericConstraintEntries
    (previous : Option Alphabet)
    (records : List SymPlGH.Problem.CSP.RawConstraint)
    (hprevious : previous ≠ some .comma) :
    selectiveNormalizeFrom previous
      (records.flatMap
        (fun record => .comma :: encodeNumericConstraint record) ++
          [.ket]) =
      records.flatMap
        (fun record => .comma ::
          encodeNormalizedNumericConstraint record) ++ [.ket] := by
  induction records generalizing previous with
  | nil =>
      simpa using selectiveNormalizeFrom_ket previous hprevious
  | cons record rest ih =>
      simp only [List.flatMap_cons]
      conv_lhs =>
        rw [List.append_assoc, selectiveNormalizeFrom_append,
          selectiveNormalizeFrom_numericConstraintEntry previous record
            hprevious,
          lastSymbolFrom_numericConstraintEntry]
      rw [ih (some .ket) (by decide)]
      simp [List.append_assoc]

/-- Selective normalization of an encoded numeric constraint list is the list encoding of the
    normalized constraint words. -/
theorem selectiveNormalize_numericConstraintList
    (records : List SymPlGH.Problem.CSP.RawConstraint) :
    selectiveNormalize
      (encodeList encodeNumericConstraint records) =
      encodeList encodeNormalizedNumericConstraint records := by
  unfold selectiveNormalize
  rw [show encodeList encodeNumericConstraint records =
      .bra ::
        (records.flatMap
          (fun record => .comma :: encodeNumericConstraint record) ++
          [.ket]) from rfl,
    selectiveNormalizeFrom_bra]
  simpa [encodeList] using
    selectiveNormalizeFrom_numericConstraintEntries
      (some .bra) records (by decide)

/-- The raw dimension-free constraint list encoding is injective because
the selective normalizer maps it to the proved injective balanced list. -/
theorem encodeNumericConstraintList_injective :
    Function.Injective (encodeList encodeNumericConstraint) := by
  intro first second h
  apply encodeNormalizedNumericConstraintList_injective
  calc
    encodeList encodeNormalizedNumericConstraint first =
        selectiveNormalize
          (encodeList encodeNumericConstraint first) :=
      (selectiveNormalize_numericConstraintList first).symm
    _ = selectiveNormalize
          (encodeList encodeNumericConstraint second) :=
      congrArg selectiveNormalize h
    _ = encodeList encodeNormalizedNumericConstraint second :=
      selectiveNormalize_numericConstraintList second

/-- The encoding of numeric raw codes is injective. -/
theorem encodeNumericRawCode_injective :
    Function.Injective encodeNumericRawCode := by
  intro first second h
  have hfields :
      (first.variableCount, first.constraints) =
        (second.variableCount, second.constraints) :=
    SymPlGH.Statement.encodePair_injective_of_noComma
      encodeUnaryNat (encodeList encodeNumericConstraint)
      PlanarCounting.Statement.encodeUnaryNat_injective
      encodeNumericConstraintList_injective
      (by intro count; simp [encodeUnaryNat]) h
  cases first
  cases second
  cases hfields
  rfl

end BinaryPlanarCSP.Statement
