module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuComplementRelativePinChecked
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuComplementShift
public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedNumericQuery

/-!
# Eliminate relative pin connectors by paid fixed substitutions

The shared-reference target has the literal original right roster,
then equality, then disequality. Both virtual binary labels have
fixed OpenCSP realizations whenever scaled disequality is available.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Problem

private theorem weightedLanguage_eq_of_tables {K : Type} {d : ℕ}
    (first second : WeightedLanguage K d) (count : first.signatureCount = second.signatureCount)
    (arity : ∀ label : Fin first.signatureCount, first.arity label = second.arity (Fin.cast count label))
    (read : ∀ label : Fin first.signatureCount, HEq (first.signature label) (second.signature (Fin.cast count label))) :
    first = second := by
  rcases first with ⟨⟨n, sourceArity⟩, sourceTable⟩
  rcases second with ⟨⟨m, targetArity⟩, targetTable⟩
  change n = m at count
  subst m
  have arityEq : sourceArity = targetArity := funext arity
  subst targetArity
  exact congrArg (fun table => (⟨⟨n, sourceArity⟩, table⟩ : WeightedLanguage K d))
    (funext fun label => eq_of_heq (read label))

private theorem table_heq_of_signature_eq {K : Type}
    (first second : SymPlGH.Statement.Signature K 2) (same : first = second) :
    HEq first.table second.table := by
  subst second
  rfl

private theorem appendBinary_eq_roster {K : Type} [Field K]
    (old : List (SymPlGH.Statement.Signature K 2)) (table : (Fin 2 → Fin 2) → K) :
    caiFuAppendBinaryTable (languageOfList old) table = languageOfList (old ++ [⟨2, table⟩]) := by
  let left := caiFuAppendBinaryTable (languageOfList old) table
  let right := languageOfList (old ++ [⟨2, table⟩])
  let extra : SymPlGH.Statement.Signature K 2 := ⟨2, table⟩
  have count : left.signatureCount = right.signatureCount := by
    change old.length + 1 = (old ++ [extra]).length
    simp
  have previous (label : Fin old.length) : (old ++ [extra]).get (Fin.cast count label.castSucc) = old.get label := by
    change (old ++ [extra])[label.val] = old[label.val]
    exact List.getElem_append_left label.isLt
  have appended : (old ++ [extra]).get (Fin.cast count (Fin.last old.length)) = extra := by
    change (old ++ [extra])[old.length] = extra
    simp [List.getElem_append_right]
  refine weightedLanguage_eq_of_tables left right count ?_ ?_
  · intro label
    change Fin (old.length + 1) at label
    cases label using Fin.lastCases with
    | cast index =>
      exact (caiFuAppendBinaryTable_arity_old (languageOfList old) table index).trans
        (congrArg SymPlGH.Statement.Signature.arity (previous index)).symm
    | last =>
      exact (caiFuAppendBinaryTable_arity_last (languageOfList old) table).trans
        (congrArg SymPlGH.Statement.Signature.arity appended).symm
  · intro label
    change Fin (old.length + 1) at label
    cases label using Fin.lastCases with
    | cast index =>
      exact HEq.trans (caiFuAppendBinaryTable_signature_old (languageOfList old) table index)
        (table_heq_of_signature_eq _ _ (previous index)).symm
    | last =>
      exact HEq.trans (caiFuAppendBinaryTable_signature_last (languageOfList old) table)
        (table_heq_of_signature_eq _ _ appended).symm

private theorem equality_eq_roster {K : Type} [Field K]
    (old : List (SymPlGH.Statement.Signature K 2)) :
    (languageOfList old).withEquality = languageOfList (old ++ [⟨2, equalitySignature⟩]) := by
  exact appendBinary_eq_roster old equalitySignature

/-- A scaled disequality suffices to eliminate both relative pin
labels from the checked nonplanar adaptive hard source. -/
theorem caiFuRelativePin_structuredHard_of_scaledDisequality
    (P : Presentation 2) (scalar : P.K) (nonzero : scalar ≠ 0)
    (actual : NonplanarRealizable (languageOfList P.palette.right) 2
      (fun word : Fin 2 → Fin 2 => if word 0 = word 1 then 0 else scalar))
    (hard : CheckedRawCSPStructuredTuringHard P (caiFuRelativePinLanguage (languageOfList P.palette.right))) :
    CheckedRawCSPStructuredTuringHard P (languageOfList P.palette.right) := by
  let L := languageOfList P.palette.right
  let eq : (Fin 2 → Fin 2) → P.K := equalitySignature
  let neq : (Fin 2 → Fin 2) → P.K := caiFuBooleanDisequalityTable
  let added := P.extend [] [(⟨2, eq⟩ : SymPlGH.Statement.Signature P.K 2)]
  have eqRoster : L.withEquality = languageOfList added.palette.right := equality_eq_roster _
  have roster : caiFuRelativePinLanguage L = caiFuMixedSourceLanguage added neq := by
    change caiFuAppendBinaryTable L.withEquality neq = _
    rw [eqRoster]
    exact appendBinary_eq_roster added.palette.right neq
  have lifted := NonplanarRealizable.withEquality_of_old L actual
  have scaledNeq : NonplanarRealizable (languageOfList added.palette.right) 2 (fun word => scalar * neq word) := by
    rw [← eqRoster]
    have tableEq : (fun word : Fin 2 → Fin 2 => if word 0 = word 1 then 0 else scalar) = fun word => scalar * neq word := by
      funext word
      by_cases equal : word 0 = word 1 <;> simp [neq, caiFuBooleanDisequalityTable, equal]
    exact tableEq ▸ lifted
  have hardWithoutNeq : CheckedRawCSPStructuredTuringHard added (languageOfList added.palette.right) := by
    apply caiFuMixedNumeric_structuredHard_of_realizedAppended added neq scalar nonzero scaledNeq
    have h := roster ▸ hard
    exact h
  have scaledEq : NonplanarRealizable L 2 (fun word => scalar ^ 2 * eq word) := by
    have h := caiFuNonplanarScaledEquality_of_disequality L scalar actual
    have tableEq : (fun word : Fin 2 → Fin 2 => if word 0 = word 1 then scalar ^ 2 else 0) = fun word => scalar ^ 2 * eq word := by
      funext word
      by_cases equal : word 0 = word 1 <;> simp [eq, equalitySignature, equal]
    exact tableEq ▸ h
  exact caiFuMixedNumeric_structuredHard_of_realizedAppended P eq (scalar ^ 2) (pow_ne_zero _ nonzero)
    scaledEq hardWithoutNeq

/-- Transfer a hard relative-pin singleton to any language realizing
its original table. The two scalar-corrected connector substitutions
run on the singleton before the final witness query. -/
theorem caiFuRelativePin_structuredHard_of_realizedSingleton
    (P : Presentation 2) (L : WeightedLanguage P.K 2) {arity : ℕ}
    (table : (Fin arity → Fin 2) → P.K) (actualTable : NonplanarRealizable L arity table)
    (scalar : P.K) (nonzero : scalar ≠ 0)
    (actual : NonplanarRealizable (fixedTableLanguage table) 2
      (fun word : Fin 2 → Fin 2 => if word 0 = word 1 then 0 else scalar))
    (hard : CheckedRawCSPStructuredTuringHard P (caiFuRelativePinLanguage (fixedTableLanguage table))) :
    CheckedRawCSPStructuredTuringHard P L := by
  let Q := P.withPalette ⟨[], [⟨arity, table⟩]⟩
  have same : fixedTableLanguage table = languageOfList Q.palette.right := by
    refine weightedLanguage_eq_of_tables (fixedTableLanguage table) (languageOfList Q.palette.right) rfl ?_ ?_
    · intro label
      change Fin 1 at label
      have zero : label = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim _ _
      subst label
      rfl
    · intro label
      change Fin 1 at label
      have zero : label = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim _ _
      subst label
      rfl
  apply checkedRawCSPStructuredTuringHard_of_realizableFixedTable P L table actualTable
  have singleton := caiFuRelativePin_structuredHard_of_scaledDisequality Q scalar nonzero
    (same ▸ actual) (same ▸ hard)
  have restored : CheckedRawCSPStructuredTuringHard Q (fixedTableLanguage table) := same.symm ▸ singleton
  exact restored

end SymPlGH.Bridge
