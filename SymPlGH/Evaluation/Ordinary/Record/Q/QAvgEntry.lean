module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QRecordParts

/-!
# The averaged entry of a type Q record

See Lemma 17.27. The complete entry of a
type Q record at a tuple is a fixed scale times the sum over the exterior labels of the Q values of its template
(`qAvgEntryProgram`, `qAvgEntryProgram_run`). It computes the record when the sum of the Q values over the labels is a
sum of readings (`hsum`, from the Q value at every label) whose average is the record (`havg`, the loop average of
Lemma 17.19) (`qAvgEntryProgram_eq`, and over the complex embedding `qAvgEntryProgram_eq_of_complex`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Complexity SymPlGH.Complexity.Structured PlanarCounting.Statement

namespace Strand

variable {m R D : ℕ} [NeZero R] [NeZero D] (codeLetter : Fin m → Fin 4 → Fin m) (L : ExactFieldPresentation)
  {d : ℕ} [NeZero d] (par : Fin d → ZMod 2) (T : Fin m → Matrix (Fin d) (Fin d) L.K) {Bq : Type} (bq : BitEncoding Bq)
  {nA nC nJ : ℕ}
  (tabP : Program (Fin nJ × (Fin R × Fin nA × ConfigL D nC)) (Fin m × ZMod 2) (cellLAtBits R nA D nC nJ)
    (prodBitEncoding (finBitEncoding m) zBits))
  (qBitL : Program ((Fin nJ × (List (Fin D) × List (Fin D))) × Bq) (L.K × List (Fin 4))
    (prodBitEncoding (prodBitEncoding (finBitEncoding nJ) (tuplesBits D)) bq)
    (prodBitEncoding L.toValueCodecPresentation.bitEncoding qCodesBits))
  {C : Type} (bits : BitEncoding C) (template : Program C (QTemplateL m R nA nC Bq) bits (qTemplateLBits m R nA nC bq))

/-- **The averaged entry of a type Q record**: a scale times the sum over the exterior labels of the Q values of the
template of the input at the query tuple. -/
def qAvgEntryProgram (scale : L.K) : Program (C × List (Fin D)) L.K
    (prodBitEncoding bits (listBitEncoding (finBitEncoding D))) L.toValueCodecPresentation.bitEncoding :=
  L.toValueCodecPresentation.multiplicationProgram.comp
    ((constant _ L.toValueCodecPresentation.bitEncoding scale).fanout
      ((qValueSumLProgram codeLetter L par T bq tabP qBitL).comp
        (((projectSecond bits (listBitEncoding (finBitEncoding D))).fanout
          (projectSecond bits (listBitEncoding (finBitEncoding D)))).fanout
          (template.comp (projectFirst bits (listBitEncoding (finBitEncoding D)))))))

set_option backward.isDefEq.respectTransparency false in
/-- The averaged entry program computes the averaged entry of a type Q record. -/
theorem qAvgEntryProgram_run (scale : L.K) (c : C) (a : List (Fin D)) :
    (qAvgEntryProgram codeLetter L par T bq tabP qBitL bits template scale).run (c, a) =
      scale * qValueSumL codeLetter L par T bq tabP qBitL (a, a) (template.run c) := by
  rw [qAvgEntryProgram]
  simp only [Program.comp_run, Program.fanout_run, constant_run, projectSecond_run, projectFirst_run,
    SymPlGH.Statement.Presentation.multiplicationProgram_run]
  rw [qValueSumLProgram_run]

/-- **The averaged entry computes the record**: when the sum over the labels of the Q values of the template is the
sum `S` (`hsum`) and the record is the average of `S` (`havg`). -/
theorem qAvgEntryProgram_eq (n : ℕ) (c : C) (a : List (Fin D)) (S rec : L.K)
    (hsum : qValueSumL codeLetter L par T bq tabP qBitL (a, a) (template.run c) = S)
    (havg : rec = (n : L.K)⁻¹ * S) :
    (qAvgEntryProgram codeLetter L par T bq tabP qBitL bits template (n : L.K)⁻¹).run (c, a) = rec := by
  rw [qAvgEntryProgram_run, hsum, havg]

/-- **The averaged entry computes the record, over the complex embedding** (the form of the loop average): when the
sum over the labels of the Q values is `S` and the embedded record is the average of the embedded `S`. -/
theorem qAvgEntryProgram_eq_of_complex (n : ℕ) (c : C) (a : List (Fin D)) (S rec : L.K)
    (hsum : qValueSumL codeLetter L par T bq tabP qBitL (a, a) (template.run c) = S)
    (havg : L.complexEmbedding rec = (n : ℂ)⁻¹ * L.complexEmbedding S) :
    (qAvgEntryProgram codeLetter L par T bq tabP qBitL bits template (n : L.K)⁻¹).run (c, a) = rec := by
  refine qAvgEntryProgram_eq codeLetter L par T bq tabP qBitL bits template n c a S rec hsum ?_
  apply L.complexEmbedding.injective
  rw [havg, map_mul, map_inv₀, map_natCast]

end Strand

end SymPlGH.Evaluation.Ordinary.TypedRecord
