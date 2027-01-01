module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuComplementRelativePinProgram
public import SymPlGH.Problem.LanguageEquality

/-!
# Checked relative-pin target language

The paid raw writer is validated against the fixed original language
with two appended binary tables: equality for colour-zero pins and
disequality for colour-one pins. The original ordered scopes are
preserved, including repeated variable indices.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Problem
open SymPlGH.Problem.CSP

variable {K : Type} [Field K]

/-- Append one named binary table to a finite weighted language. -/
def caiFuAppendBinaryTable
    (L : WeightedLanguage K 2)
    (table : (Fin 2 → Fin 2) → K) :
    WeightedLanguage K 2 where
  signatureCount := L.signatureCount + 1
  arity := Fin.snoc L.arity 2
  signature := by
    intro label
    cases label using Fin.lastCases with
    | cast old =>
        simpa only [Fin.snoc_castSucc] using L.signature old
    | last =>
        simpa only [Fin.snoc_last] using table

omit [Field K] in
/-- Appending a binary table to a language keeps the arities of the old labels. -/
@[simp] theorem caiFuAppendBinaryTable_arity_old
    (L : WeightedLanguage K 2)
    (table : (Fin 2 → Fin 2) → K)
    (label : Fin L.signatureCount) :
    (caiFuAppendBinaryTable L table).arity label.castSucc =
      L.arity label := by
  simp [caiFuAppendBinaryTable]

omit [Field K] in
/-- The appended binary table has arity two. -/
@[simp] theorem caiFuAppendBinaryTable_arity_last
    (L : WeightedLanguage K 2)
    (table : (Fin 2 → Fin 2) → K) :
    (caiFuAppendBinaryTable L table).arity
      (Fin.last L.signatureCount) = 2 := by
  simp [caiFuAppendBinaryTable]

omit [Field K] in
/-- Appending a binary table to a language keeps the signatures of the old labels. -/
theorem caiFuAppendBinaryTable_signature_old
    (L : WeightedLanguage K 2)
    (table : (Fin 2 → Fin 2) → K)
    (label : Fin L.signatureCount) :
    HEq ((caiFuAppendBinaryTable L table).signature label.castSucc)
      (L.signature label) := by
  simp [caiFuAppendBinaryTable]

omit [Field K] in
/-- The last signature of the extended language is the appended binary table. -/
theorem caiFuAppendBinaryTable_signature_last
    (L : WeightedLanguage K 2)
    (table : (Fin 2 → Fin 2) → K) :
    HEq ((caiFuAppendBinaryTable L table).signature
      (Fin.last L.signatureCount)) table := by
  simp [caiFuAppendBinaryTable]

/-- The literal Boolean disequality table. -/
def caiFuBooleanDisequalityTable : (Fin 2 → Fin 2) → K :=
  fun bits => if bits 0 ≠ bits 1 then 1 else 0

/-- The target language keeps all old labels and adds one binary
equality and one binary disequality label. -/
def caiFuRelativePinLanguage (L : WeightedLanguage K 2) :
    WeightedLanguage K 2 :=
  caiFuAppendBinaryTable L.withEquality caiFuBooleanDisequalityTable

/-- The relative pin language keeps the signatures of the old labels. -/
theorem caiFuRelativePinLanguage_signature_old
    (L : WeightedLanguage K 2)
    (label : Fin L.signatureCount) :
    HEq ((caiFuRelativePinLanguage L).signature
      label.castSucc.castSucc)
      (L.signature label) := by
  exact HEq.trans
    (caiFuAppendBinaryTable_signature_old
      L.withEquality caiFuBooleanDisequalityTable label.castSucc)
    (L.withEquality_signature_old label)

/-- All printed source records and pin rows are valid for the
fixed target language. -/
theorem caiFuRelativePinRawCode_wellFormed
    (L : WeightedLanguage K 2)
    (code : RawInstance)
    (hcode : code.WellFormed L.toIndexedArityFamily)
    (zeroPins onePins : List ℕ)
    (hzero : ∀ site ∈ zeroPins, site < code.variableCount)
    (hone : ∀ site ∈ onePins, site < code.variableCount) :
    (caiFuRelativePinRawCode L.signatureCount
      (code, (zeroPins, onePins))).WellFormed
        (caiFuRelativePinLanguage L).toIndexedArityFamily := by
  constructor
  intro item hitem
  simp only [caiFuRelativePinRawCode, List.mem_append,
    List.mem_map] at hitem
  rcases hitem with (hold | hzeroRow) | honeRow
  · have h := hcode.constraintWellFormed item hold
    refine ⟨?_, ?_, ?_⟩
    · have hold_lt : item.label < L.signatureCount := h.label_lt
      change item.label < L.signatureCount + 2
      omega
    · change item.scope.length =
        (caiFuRelativePinLanguage L).arity
          (((⟨item.label, h.label_lt⟩ : Fin L.signatureCount).castSucc).castSucc)
      change item.scope.length =
        (Fin.snoc
          (α := fun _ : Fin (L.signatureCount + 2) => ℕ)
          (Fin.snoc
            (α := fun _ : Fin (L.signatureCount + 1) => ℕ)
            L.arity 2) 2)
          (((⟨item.label, h.label_lt⟩ : Fin L.signatureCount).castSucc).castSucc)
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact h.scopeLength
    · intro site hsite
      exact Nat.lt_succ_of_lt (h.variables_lt site hsite)
  · obtain ⟨site, hmem, rfl⟩ := hzeroRow
    refine ⟨by change L.signatureCount < L.signatureCount + 2; omega,
      ?_, ?_⟩
    · simp [caiFuRelativePinLanguage, caiFuAppendBinaryTable,
        WeightedLanguage.withEquality, Fin.snoc]
    · intro value hvalue
      change value < code.variableCount + 1
      simp at hvalue
      rcases hvalue with h | h
      · subst value
        exact Nat.lt_succ_of_lt (hzero site hmem)
      · subst value
        exact Nat.lt_succ_self _
  · obtain ⟨site, hmem, rfl⟩ := honeRow
    refine ⟨by change L.signatureCount + 1 < L.signatureCount + 2; omega,
      ?_, ?_⟩
    · simp [caiFuRelativePinLanguage, caiFuAppendBinaryTable,
        WeightedLanguage.withEquality, Fin.snoc]
    · intro value hvalue
      change value < code.variableCount + 1
      simp at hvalue
      rcases hvalue with h | h
      · subst value
        exact Nat.lt_succ_of_lt (hone site hmem)
      · subst value
        exact Nat.lt_succ_self _

/-- The source-paid printer has a literal checked target on every
validated input packet. -/
noncomputable def caiFuRelativePinCheckedCode
    (L : WeightedLanguage K 2)
    (code : RawInstance)
    (hcode : code.WellFormed L.toIndexedArityFamily)
    (zeroPins onePins : List ℕ)
    (hzero : ∀ site ∈ zeroPins, site < code.variableCount)
    (hone : ∀ site ∈ onePins, site < code.variableCount) :
    RawInstance.CheckedInstance
      (caiFuRelativePinLanguage L).toIndexedArityFamily :=
  ⟨(caiFuRelativePinRawProgram L.signatureCount).run
      (code, (zeroPins, onePins)),
    by simpa using
      caiFuRelativePinRawCode_wellFormed L code hcode
        zeroPins onePins hzero hone⟩

/-- The checked relative pin code has the relative pin raw code as underlying instance. -/
@[simp] theorem caiFuRelativePinCheckedCode_val
    (L : WeightedLanguage K 2)
    (code : RawInstance)
    (hcode : code.WellFormed L.toIndexedArityFamily)
    (zeroPins onePins : List ℕ)
    (hzero : ∀ site ∈ zeroPins, site < code.variableCount)
    (hone : ∀ site ∈ onePins, site < code.variableCount) :
    (caiFuRelativePinCheckedCode L code hcode zeroPins onePins
      hzero hone).val =
      caiFuRelativePinRawCode L.signatureCount
        (code, (zeroPins, onePins)) := rfl

end SymPlGH.Bridge
