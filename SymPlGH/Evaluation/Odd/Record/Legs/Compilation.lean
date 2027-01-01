module

public import SymPlGH.Evaluation.Odd.Record.Legs.RecordProgram

/-!
# Compile, then expand the legs

Lemma 15.18 (from a connected input `G` the record is constructed in polynomial time; the expansions of Lemma 15.17
insert isometries and their adjoints on the legs, so the resulting closed diagram `N` has the normalized value).

A record compilation read at every letter over a datum `R` (`ReadRecordCompilationProgram`) gives one over the datum
with the rotations of the leg-expanded datum `R.expand X Y` (`ReadRecordCompilationProgram.expand`), for an
isometric expansion `X` with non-empty words given by a table of letter codes: the expression of an input is the
record expression after the leg expansion (`RecordDatum.expandedRecord`), its value is unchanged
(`value_expandedRecord`), its shape is kept (`readRecordShape_expandedRecord`), and its token word is printed by the
printer of the compilation followed by `expandRecordTokensProgram`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Evaluation.Odd.Record.Legs SymPlGH.Evaluation.Odd.Record.Bend
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted

variable {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  {L : ExactFieldPresentation} {ι : D.presentation.field.K →ₐ[ℚ] L.K} {R : RecordDatum L} {root : L.K}

/-- **Compile, then expand the legs** (Lemmas 15.17 and 15.18). -/
def ReadRecordCompilationProgram.expand (C : ReadRecordCompilationProgram (period := period) ι R root)
    (X Y : R.LegExpansion) (hd : ∀ a, R.dual (R.dual a) = a) (hX : X.Isometric) (hword : ∀ a, X.word a ≠ [])
    (wordT : List (List ℕ)) (htab : WordTable (word := X.word) wordT) :
    ReadRecordCompilationProgram (period := period) ι
      ((R.expand X Y).bendDatum (RecordDatum.expand_dual_dual X Y hd)) root where
  expr x := RecordDatum.expandedRecord X Y hd (C.expr x)
  value_eq x := by
    rw [C.value_eq x]
    congr 1
    exact (RecordDatum.value_expandedRecord Y hd hX (C.readShape x)).symm
  exprProgram := (expandRecordTokensProgram wordT).comp C.exprProgram
  exprProgram_eq x := by
    show (expandRecordTokensProgram wordT).run (C.exprProgram.run x) = _
    rw [C.exprProgram_eq, expandRecordTokensProgram_run]
    exact expandRecordTokensN_eq X Y hd wordT htab hword (C.readShape x)
  shape x := (RecordDatum.readRecordShape_expandedRecord Y hd hword (C.readShape x)).flat
  readShape x := RecordDatum.readRecordShape_expandedRecord Y hd hword (C.readShape x)

end SymPlGH.Evaluation.Odd.Record
