module

public import SymPlGH.Problem.Planar.PlanarBinaryCSPPublicConstraintParser
public import SymPlGH.Bridge.Challenge.ChallengeGenericListAdapters
public import SymPlGH.Complexity.EncodingInjectivityFromTM2
public import Mathlib.Tactic

/-!
# Selective bracket insertion in the public CSP word

A list separator before an existing opening bracket is left alone. Every
other separator is followed by a variable payload, whose first symbol is a
bit or its closing marker in the zero case. Inserting an opening bracket
before that first symbol balances the nested constraint grammar.
-/

@[expose] public section

namespace BinaryPlanarCSP.Statement

open PlanarCounting.Statement

/-- The symbols written for a symbol, inserting a bracket after a comma where needed. -/
def selectiveInsertedSymbol
    (previous : Option Alphabet) (symbol : Alphabet) : List Alphabet :=
  if previous = some .comma ∧ symbol ≠ .bra then [.bra, symbol]
  else [symbol]

/-- Selective normalization of a word after a given previous symbol. -/
def selectiveNormalizeFrom (previous : Option Alphabet) :
    List Alphabet → List Alphabet
  | [] => []
  | symbol :: rest =>
      selectiveInsertedSymbol previous symbol ++
        selectiveNormalizeFrom (some symbol) rest

/-- The last symbol of a word, or the previous symbol if it is empty. -/
def lastSymbolFrom (previous : Option Alphabet) :
    List Alphabet → Option Alphabet
  | [] => previous
  | symbol :: rest => lastSymbolFrom (some symbol) rest

/-- Selective bracket insertion in a word. -/
def selectiveNormalize (word : List Alphabet) : List Alphabet :=
  selectiveNormalizeFrom none word

/-- The last symbol of a concatenation is computed by scanning the two parts in order. -/
theorem lastSymbolFrom_append (previous : Option Alphabet)
    (first second : List Alphabet) :
    lastSymbolFrom previous (first ++ second) =
      lastSymbolFrom (lastSymbolFrom previous first) second := by
  induction first generalizing previous with
  | nil => rfl
  | cons symbol rest ih =>
      simpa [lastSymbolFrom] using ih (some symbol)

/-- The last symbol of a word ending in a closing bracket is the closing bracket. -/
theorem lastSymbolFrom_append_ket (previous : Option Alphabet)
    (word : List Alphabet) :
    lastSymbolFrom previous (word ++ [.ket]) = some .ket := by
  rw [lastSymbolFrom_append]
  rfl

/-- Selective normalization of a concatenation normalizes the first part and then the second part
    from the last symbol of the first. -/
theorem selectiveNormalizeFrom_append
    (previous : Option Alphabet)
    (first second : List Alphabet) :
    selectiveNormalizeFrom previous (first ++ second) =
      selectiveNormalizeFrom previous first ++
        selectiveNormalizeFrom (lastSymbolFrom previous first) second := by
  induction first generalizing previous with
  | nil => rfl
  | cons symbol rest ih =>
      simp only [List.cons_append, selectiveNormalizeFrom,
        lastSymbolFrom]
      rw [ih]
      simp [List.append_assoc]

/-- Selective normalization keeps an opening bracket and continues from it. -/
theorem selectiveNormalizeFrom_bra
    (previous : Option Alphabet) (rest : List Alphabet) :
    selectiveNormalizeFrom previous (.bra :: rest) =
      .bra :: selectiveNormalizeFrom (some .bra) rest := by
  simp [selectiveNormalizeFrom, selectiveInsertedSymbol]

/-- Selective normalization keeps a comma and continues from it. -/
theorem selectiveNormalizeFrom_comma
    (previous : Option Alphabet) (rest : List Alphabet)
    (hprevious : previous ≠ some .comma) :
    selectiveNormalizeFrom previous (.comma :: rest) =
      .comma :: selectiveNormalizeFrom (some .comma) rest := by
  simp [selectiveNormalizeFrom, selectiveInsertedSymbol, hprevious]

/-- Selective normalization keeps a final closing bracket. -/
theorem selectiveNormalizeFrom_ket
    (previous : Option Alphabet)
    (hprevious : previous ≠ some .comma) :
    selectiveNormalizeFrom previous [.ket] = [.ket] := by
  simp [selectiveNormalizeFrom, selectiveInsertedSymbol, hprevious]

/-- Selective normalization leaves a word without commas unchanged. -/
theorem selectiveNormalizeFrom_noComma
    (previous : Option Alphabet)
    (word : List Alphabet)
    (hprevious : previous ≠ some .comma)
    (hword : .comma ∉ word) :
    selectiveNormalizeFrom previous word = word := by
  induction word generalizing previous with
  | nil => rfl
  | cons symbol rest ih =>
      have hsymbol : symbol ≠ .comma := by
        intro hs
        exact hword (by simp [hs])
      have hrest : .comma ∉ rest := by
        intro hr
        exact hword (by simp [hr])
      simp [selectiveNormalizeFrom, selectiveInsertedSymbol,
        hprevious, ih (some symbol) (by simp [hsymbol]) hrest]

/-- If neither the previous symbol nor any letter of the word is a comma, the last symbol is not a
    comma. -/
theorem lastSymbolFrom_noComma
    (previous : Option Alphabet)
    (word : List Alphabet)
    (hprevious : previous ≠ some .comma)
    (hword : .comma ∉ word) :
    lastSymbolFrom previous word ≠ some .comma := by
  induction word generalizing previous with
  | nil => exact hprevious
  | cons symbol rest ih =>
      have hsymbol : symbol ≠ .comma := by
        intro hs
        exact hword (by simp [hs])
      have hrest : .comma ∉ rest := by
        intro hr
        exact hword (by simp [hr])
      simpa [lastSymbolFrom] using
        ih (some symbol) (by simp [hsymbol]) hrest

/-- After a comma, selective normalization wraps a variable word. -/
theorem selectiveNormalizeFrom_variable_afterComma {n : ℕ}
    (v : Fin n) :
    selectiveNormalizeFrom (some .comma) (encodeVariable v) =
      encodeWrappedVariable v := by
  unfold encodeVariable encodeWrappedVariable encodeNat
  cases hbits : Computability.encodeNat v.val with
  | nil =>
      simp [selectiveNormalizeFrom, selectiveInsertedSymbol,
        encodeVariable, encodeNat, hbits]
  | cons bit rest =>
      have hno : Computability.Γ'.comma ∉
          (rest.map Computability.Γ'.bit ++ [.ket]) := by
        simp
      have hrest := selectiveNormalizeFrom_noComma
        (some (.bit bit))
        (rest.map Computability.Γ'.bit ++ [.ket])
        (by simp) hno
      simp [selectiveNormalizeFrom, selectiveInsertedSymbol,
        hrest, encodeVariable, encodeNat, hbits]

/-- An encoded list ends with a closing bracket. -/
theorem lastSymbolFrom_encodeList
    {α : Type} (encode : α → List Alphabet)
    (previous : Option Alphabet) (values : List α) :
    lastSymbolFrom previous (encodeList encode values) =
      some .ket := by
  unfold encodeList
  simpa [List.append_assoc] using
    lastSymbolFrom_append_ket previous
      ([Computability.Γ'.bra] ++
        values.flatMap (fun value => .comma :: encode value))

end BinaryPlanarCSP.Statement
