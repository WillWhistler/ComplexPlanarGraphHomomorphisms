module

public import SymPlGH.Problem.Rooted.RootedZeroWriter
public import SymPlGH.Bridge.Challenge.ChallengeFieldListSum
public import SymPlGH.Complexity.Structured.FramedListZipDefault

/-!
# Costed fixed-field recovery for rooted planar GH queries

The query polynomial is fixed with the GH presentation. Its ordered
coefficients are printed once as a constant framed row, paired with the
oracle answers, multiplied in the presented field, and summed by the
proved variable-length field program. A short answer row receives zero
defaults; the exact query batch has the expected length.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open SymPlGH.Complexity.Structured

noncomputable section

/-- Multiply a fixed coefficient row by the ordered answers and sum it
using the standard bit-costed field arithmetic programs. -/
def fixedCoefficientDotProductProgram {d : ℕ}
    (F : SymPlGH.Statement.Presentation d)
    (coefficients : List F.K) :
    Program (List F.K) F.K
      (SymPlGH.listBitEncoding
        (SymPlGH.Bridge.valueBitEncoding F))
      (SymPlGH.Bridge.valueBitEncoding F) := by
  let E := SymPlGH.Bridge.valueBitEncoding F
  let L := SymPlGH.listBitEncoding E
  let fixedRow : Program (List F.K) (List F.K) L L :=
    constant L L coefficients
  let paired :=
    zipFramedListsWithDefault E E (0 : F.K)
  let multiplied :=
    mapFramedList
      (SymPlGH.Bridge.presentation_value_encoding_adapters F).multiplicationProgram
  exact (SymPlGH.Bridge.bitizedFieldListSumProgram F).comp
    (multiplied.comp
      (paired.comp (fixedRow.fanout (Program.identity L))))

/-- For equal lengths, the dot product program returns the dot product. -/
theorem fixedCoefficientDotProductProgram_run_of_length {d : ℕ}
    (F : SymPlGH.Statement.Presentation d)
    (coefficients answers : List F.K)
    (hlength : coefficients.length = answers.length) :
    (fixedCoefficientDotProductProgram F coefficients).run answers =
      ((coefficients.zip answers).map
        (fun pair => pair.1 * pair.2)).sum := by
  simp only [fixedCoefficientDotProductProgram, Program.comp_run,
    Program.fanout_run, Program.identity_run, constant_run,
    mapFramedList_run,
    SymPlGH.Bridge.bitizedFieldListSumProgram_run]
  rw [zipFramedListsWithDefault_eq_zip_of_length_eq
    (SymPlGH.Bridge.valueBitEncoding F)
    (SymPlGH.Bridge.valueBitEncoding F) 0
    coefficients answers hlength]
  rfl

/-- Public rooted-query recovery over the field carried by the GH
presentation. -/
def rootedPolynomialRecoverProgram {q : ℕ}
    (P : Presentation q) (poly : RootedQueryPolynomial P) :
    Program (List P.field.K) P.field.K
      (SymPlGH.listBitEncoding
        (SymPlGH.Bridge.valueBitEncoding
          P.field.toValueCodecPresentation))
      (SymPlGH.Bridge.valueBitEncoding
        P.field.toValueCodecPresentation) :=
  fixedCoefficientDotProductProgram
    P.field.toValueCodecPresentation (poly.map Prod.fst)

/-- The costed recovery computes the ordinary coefficient/answer dot
product when the oracle returns one answer for every fixed query. -/
theorem rootedPolynomialRecoverProgram_run_of_length {q : ℕ}
    (P : Presentation q) (poly : RootedQueryPolynomial P)
    (answers : List P.field.K)
    (hlength : poly.length = answers.length) :
    (rootedPolynomialRecoverProgram P poly).run answers =
      rootedPolynomialRecover P poly answers := by
  have hcoeff : (poly.map Prod.fst).length = answers.length := by
    simpa using hlength
  rw [rootedPolynomialRecoverProgram,
    fixedCoefficientDotProductProgram_run_of_length
      P.field.toValueCodecPresentation (poly.map Prod.fst)
      answers hcoeff]
  induction poly generalizing answers with
  | nil =>
      cases answers with
      | nil => rfl
      | cons answer rest => simp at hlength
  | cons term rest ih =>
      cases answers with
      | nil => simp at hlength
      | cons answer answers =>
          have hrest : rest.length = answers.length := by
            simpa using hlength
          change term.1 * answer +
              ((((rest.map Prod.fst).zip answers).map
                (fun pair : P.field.K × P.field.K =>
                  pair.1 * pair.2)).sum) =
              term.1 * answer + rootedPolynomialRecover P rest answers
          exact congrArg (fun x => term.1 * answer + x)
            (ih answers hrest (by simpa using hrest))

end
end SymPlGH.GHStatement
