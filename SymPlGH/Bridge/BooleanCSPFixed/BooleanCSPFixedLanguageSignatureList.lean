module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPPlanarLabelEmbeddingProgram
/-!
# Materialize a fixed weighted language as literal palette rows

The menu of Cai–Fu Corollary 7.6 has a dependent weighted-language
interface. Its five tables can be materialized once as a fixed list
of `Signature` rows and appended after the original language. A
fixed label embedding then maps each menu label to that literal row.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem

theorem signatureList_table_cast
    {K : Type} {d arity : ℕ}
    {first second : Statement.Signature K d}
    (heq : first = second)
    (hfirst : first.arity = arity)
    (hsecond : second.arity = arity)
    (bits : Fin arity → Fin d) :
    first.table (bits ∘ Fin.cast hfirst) =
      second.table (bits ∘ Fin.cast hsecond) := by
  cases heq
  rfl

/-- Ordered literal signatures of a finite weighted language. -/
def weightedLanguageSignatureList
    {K : Type} [Field K]
    (language : WeightedLanguage K 2) :
    List (Statement.Signature K 2) :=
  List.ofFn fun index : Fin language.signatureCount =>
    ⟨language.arity index, language.signature index⟩

/-- The signature list of a language has one entry per signature. -/
@[simp] theorem weightedLanguageSignatureList_length
    {K : Type} [Field K]
    (language : WeightedLanguage K 2) :
    (weightedLanguageSignatureList language).length =
      language.signatureCount := by
  simp [weightedLanguageSignatureList]

/-- A fixed language is an exact ordered sublanguage of the
concatenation of arbitrary original rows and its own literal rows. -/
noncomputable def CSPFixedLabelEmbedding.appendSignatureList
    {K : Type} [Field K]
    (base : List (Statement.Signature K 2))
    (language : WeightedLanguage K 2) :
    CSPFixedLabelEmbedding language
      (languageOfList (base ++ weightedLanguageSignatureList language)) := by
  let rows := weightedLanguageSignatureList language
  let target := base ++ rows
  let label (index : Fin language.signatureCount) : Fin target.length :=
    ⟨base.length + index.val, by simp [target, rows]⟩
  have hget (index : Fin language.signatureCount) :
      target.get (label index) =
        ⟨language.arity index, language.signature index⟩ := by
    change (base ++ rows).get (label index) = _
    simp [label, rows, target, List.get_eq_getElem,
      List.getElem_append_right,
      weightedLanguageSignatureList]
  refine {
    label := label
    arity_eq := ?_
    table_eq := ?_ }
  · intro index
    change (target.get (label index)).arity = language.arity index
    rw [hget]
  · intro index bits
    change (target.get (label index)).table
        (bits ∘ Fin.cast _) = language.signature index bits
    exact signatureList_table_cast (hget index)
      (congrArg Statement.Signature.arity (hget index)) rfl bits

end SymPlGH.Bridge
