module

public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicRepeatedInstanceSemanticWord
public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicDistinctInstanceTrace

/-!
# Exact factor trace for all repeated-scope CSP constraints

The semantic word includes both positive and zero first-scope width.
At every literal constraint index its table is the original weighted
CSP factor, with the original ordered ports and repeated variable IDs.
The actual-word trace therefore recovers the partition function
times the explicit product of nonzero physical scalars. The cap and
initial identity remain visible resources here.
-/

@[expose] public section

namespace SymPlGH.Bridge

set_option maxRecDepth 2048

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

variable {F : Type} [Field F] {d : ℕ}

omit [Field F] in
/-- A repeated instance has one canonical input per constraint. -/
theorem publicRepeatedInstanceCanonicalInputs_length
    (L : WeightedLanguage F d)
    (source : PublicRepeatedInstanceInput L) :
    (publicRepeatedInstanceCanonicalInputs L source).length =
      source.val.constraints.length := by
  have h := congrArg List.length
    (publicRepeatedInstanceCanonicalInputs_items L source)
  simpa only [List.length_map] using h

/-- Read the certified public repeated row at one literal constraint
index. -/
noncomputable def publicRepeatedInstanceInputAt
    (L : WeightedLanguage F d)
    (source : PublicRepeatedInstanceInput L)
    (index : Fin source.val.constraints.length) :
    PublicRepeatedScopeInput L :=
  (publicRepeatedInstanceCanonicalInputs L source).get
    ⟨index.val, by
      rw [publicRepeatedInstanceCanonicalInputs_length]
      exact index.isLt⟩

omit [Field F] in
/-- The canonical input at an index carries the constraint at that index. -/
theorem publicRepeatedInstanceInputAt_item
    (L : WeightedLanguage F d)
    (source : PublicRepeatedInstanceInput L)
    (index : Fin source.val.constraints.length) :
    (publicRepeatedInstanceInputAt L source index).val.val.1 =
      source.val.constraintAt index := by
  have hitems := publicRepeatedInstanceCanonicalInputs_items L source
  have hget := congrArg
    (fun xs : List RawConstraint => xs[index.val]?) hitems
  simp only [List.getElem?_map] at hget
  have hlen := publicRepeatedInstanceCanonicalInputs_length L source
  rw [List.getElem?_eq_getElem (by omega : index.val <
    (publicRepeatedInstanceCanonicalInputs L source).length)] at hget
  rw [List.getElem?_eq_getElem index.isLt] at hget
  exact Option.some.inj hget

/-- The table of the selected physical letter is exactly the
weighted-language factor at its original literal index. -/
theorem publicRepeatedLetter_table_eq_publicFactor
    {palette : Palette F d} {L : WeightedLanguage F d}
    (R : FixedActualCSPRoutingResources palette L)
    (source : PublicRepeatedInstanceInput L)
    (index : Fin source.val.constraints.length)
    (letter : ActualDiagonalWordLetter palette
      source.val.variableCount)
    (hmatch :
      ∃ hwidth : (publicRepeatedInstanceInputAt L source index).val.val.2 + 1 =
          source.val.variableCount,
        letter.scalar =
          (publicRepeatedInstanceInputAt L source index).factorScalar R ∧
        letter.table = fun assignment =>
          (publicRepeatedInstanceInputAt L source index).factorTable
            (assignment ∘ Fin.cast hwidth))
    (assignment : Fin source.val.variableCount → Domain d) :
    letter.table assignment =
      (source.val.denoteWeighted L source.property.2).signature
        index
        ((source.val.denoteWeighted L
          source.property.2).localAssignment
            assignment index) := by
  obtain ⟨hwidth, _, htable⟩ := hmatch
  rw [htable]
  let input := publicRepeatedInstanceInputAt L source index
  have hitem : input.val.val.1 =
      source.val.constraintAt index :=
    publicRepeatedInstanceInputAt_item L source index
  have hlabel :
      (⟨input.val.val.1.label,
        input.property.label_lt⟩ : Fin L.signatureCount) =
      source.val.labelAt source.property.2 index := by
    apply Fin.ext
    exact congrArg RawConstraint.label hitem
  change L.signature
      ⟨input.val.val.1.label, input.property.label_lt⟩
      ((assignment ∘ Fin.cast hwidth) ∘
        input.val.val.1.occurrenceVariable
          (input.val.val.2 + 1) input.val.property ∘
        Fin.cast input.property.scopeLength.symm) = _
  simp [hitem, RawInstance.denoteWeighted,
    RawConstraint.occurrenceVariable, Function.comp_def]
  congr 1
  apply (Fin.heq_fun_iff (congrArg L.arity hlabel)).2
  intro port
  apply congrArg assignment
  apply Fin.ext
  simp [RawInstance.variableAt,
    SymPlGH.Encoding.Table.boundedEntry,
    SymPlGH.Encoding.Table.entry]

/-- Every original constraint contributes a matching actual word
letter. Nullary factors and empty constraint lists require no special
convention or discarded scalar. -/
theorem FixedActualCSPRoutingResources.exists_publicRepeatedInstanceSemanticWord
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    (source : PublicRepeatedInstanceInput L) :
    ∃ letters : Fin source.val.constraints.length →
        ActualDiagonalWordLetter P.palette
          source.val.variableCount,
      ((List.ofFn letters).map (·.gadget)).map
          ActualPaletteFixedWidthOperator.asAnyWidth =
        R.publicRepeatedFactorRow P signatureEncoding source ∧
      (∀ index assignment,
        (letters index).table assignment =
          (source.val.denoteWeighted L
            source.property.2).signature index
            ((source.val.denoteWeighted L
              source.property.2).localAssignment
                assignment index)) ∧
      (∀ index, (letters index).scalar ≠ 0) := by
  obtain ⟨row, hrow, hmatches⟩ :=
    R.exists_publicRepeatedInstanceLetters P
      signatureEncoding source
  have hinputLength :=
    publicRepeatedInstanceCanonicalInputs_length L source
  have hrowLength : row.length =
      source.val.constraints.length :=
    hmatches.length_eq.trans hinputLength
  let letters : Fin source.val.constraints.length →
      ActualDiagonalWordLetter P.palette
        source.val.variableCount :=
    SymPlGH.Encoding.Table.entry row hrowLength
  have hlist : List.ofFn letters = row := by
    exact SymPlGH.Encoding.Table.ofFn_entry row hrowLength
  have hmatchAt (index : Fin source.val.constraints.length) :
      ∃ hwidth :
          (publicRepeatedInstanceInputAt L source index).val.val.2 + 1 =
            source.val.variableCount,
        (letters index).scalar =
          (publicRepeatedInstanceInputAt L source index).factorScalar R ∧
        (letters index).table = fun assignment =>
          (publicRepeatedInstanceInputAt L source index).factorTable
            (assignment ∘ Fin.cast hwidth) := by
    exact hmatches.get
      (by rw [hrowLength]; exact index.isLt)
      (by rw [hinputLength]; exact index.isLt)
  refine ⟨letters, ?_, ?_, ?_⟩
  · rw [hlist]
    simpa only [List.map_map, Function.comp_def] using hrow
  · intro index assignment
    exact publicRepeatedLetter_table_eq_publicFactor
      R source index (letters index) (hmatchAt index) assignment
  · intro index
    obtain ⟨_, hscalar, _⟩ := hmatchAt index
    rw [hscalar]
    exact (publicRepeatedInstanceInputAt L source index).factorScalar_ne_zero R

end SymPlGH.Bridge
