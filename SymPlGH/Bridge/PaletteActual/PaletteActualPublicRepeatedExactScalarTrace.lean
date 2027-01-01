module

public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicRepeatedScalarRow
public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicRepeatedSourcePaidTrace
public import SymPlGH.Bridge.PaletteActual.PaletteActualDiagonalWordRecovery

/-!
# Exact source-paid repeated CSP trace multiplier

The semantic letters agree pointwise with the costed field-scalar row.
Their chronological product is the precise multiplier in the physical
trace, including nullary factors and the empty row.
-/

@[expose] public section

namespace SymPlGH.Bridge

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

/-- The capped fold of the repeated factor row returns an operator whose full trace is the product
    of the scalar row times the partition function of the instance. -/
theorem FixedActualCSPRoutingResources.publicRepeatedSourcePaidTrace_exactScalar
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    (source : PublicRepeatedInstanceInput L) :
    let cap := (R.repeatedSourceCapProgram signatureEncoding).run source
    ∃ product : ActualPaletteFixedWidthOperator P.palette
        source.val.variableCount,
      (actualPaletteAnyWidthWordCappedFoldProgram P.palette
        signatureEncoding).run
          ((cap,
              (actualPaletteAnyWidthIdentityProgramRawBacked P.palette
                signatureEncoding).run source.val.variableCount),
            (R.publicRepeatedFactorRowProgram P
              signatureEncoding).run source) =
        (cap, product.asAnyWidth) ∧
      ((actualPaletteTraceAllProgram P.palette
        signatureEncoding).run product.asAnyWidth).val.evaluate
          Fin.elim0 =
        ((R.publicRepeatedScalarRowProgram P).run source).prod *
          (source.val.denoteWeighted L
            source.property.2).partitionFunction := by
  dsimp only
  obtain ⟨row, hrow, hmatches⟩ :=
    R.exists_publicRepeatedInstanceLetters P signatureEncoding source
  have hinputLength :=
    publicRepeatedInstanceCanonicalInputs_length L source
  have hrowLength : row.length = source.val.constraints.length :=
    hmatches.length_eq.trans hinputLength
  let letters : Fin source.val.constraints.length →
      ActualDiagonalWordLetter P.palette source.val.variableCount :=
    SymPlGH.Encoding.Table.entry row hrowLength
  have hlist : List.ofFn letters = row :=
    SymPlGH.Encoding.Table.ofFn_entry row hrowLength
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
  have htable : ∀ index assignment,
      (letters index).table assignment =
        (source.val.denoteWeighted L source.property.2).signature index
          ((source.val.denoteWeighted L
            source.property.2).localAssignment assignment index) := by
    intro index assignment
    exact publicRepeatedLetter_table_eq_publicFactor
      R source index (letters index) (hmatchAt index) assignment
  have hscalarRow : row.map (·.scalar) =
      (R.publicRepeatedScalarRowProgram P).run source := by
    rw [R.publicRepeatedScalarRowProgram_run]
    have h : ∀ {ls : List (ActualDiagonalWordLetter P.palette
        source.val.variableCount)}
        {xs : List (PublicRepeatedScopeInput L)},
        List.Forall₂
          (fun letter input =>
            ∃ hwidth : input.val.val.2 + 1 =
                source.val.variableCount,
              letter.scalar = input.factorScalar R ∧
              letter.table = fun assignment =>
                input.factorTable (assignment ∘ Fin.cast hwidth))
          ls xs →
        ls.map (·.scalar) = xs.map (·.factorScalar R) := by
      intro ls xs hmatch
      induction hmatch with
      | nil => rfl
      | @cons letter input restLetters restInputs hpair _ ih =>
          obtain ⟨_, hscalar, _⟩ := hpair
          simp only [List.map_cons]
          rw [hscalar, ih]
    exact h hmatches
  have hphysical :
      ((List.ofFn letters).map (·.gadget)).map
          ActualPaletteFixedWidthOperator.asAnyWidth =
        (R.publicRepeatedFactorRowProgram P signatureEncoding).run source := by
    rw [hlist, R.publicRepeatedFactorRowProgram_run]
    simpa only [List.map_map, Function.comp_def] using hrow
  let initial := actualPaletteFixedWidthIdentity P.palette
    source.val.variableCount
  let cap := (R.repeatedSourceCapProgram signatureEncoding).run source
  have hprefix : ∀ consumed remaining,
      ((List.ofFn letters).map (·.gadget)).map
          ActualPaletteFixedWidthOperator.asAnyWidth =
        consumed ++ remaining →
      (actualPaletteAnyWidthOperatorBitEncoding P.palette
        signatureEncoding).size
        (stateAfter (actualPaletteAnyWidthWordStepProgram P.palette
          signatureEncoding).run initial.asAnyWidth consumed) ≤ cap := by
    intro consumed remaining hsplit
    have hcover := R.repeatedSourceCap_covers P signatureEncoding
      source consumed remaining (hphysical.symm.trans hsplit)
    rw [actualPaletteFixedWidthIdentity_program] at hcover
    exact hcover
  obtain ⟨product, hrun, hvalue⟩ :=
    actualPalettePublicCSPWordTrace_value
      P.palette signatureEncoding L source.val source.property.2
      cap initial (actualPaletteFixedWidthIdentity_matrix P.palette _)
      letters htable hprefix
  refine ⟨product, ?_, ?_⟩
  · rw [← hphysical]
    rw [actualPaletteFixedWidthIdentity_program]
    exact hrun
  · rw [hvalue, diagonalWordScalar_one_eq_prod, hlist,
      hscalarRow]

end SymPlGH.Bridge
