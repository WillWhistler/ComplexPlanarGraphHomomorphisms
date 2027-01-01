module

public import SymPlGH.Evaluation.Odd.Record.LetterClosurePhys

/-!
# The laws of a letter algebra on the words of pieces

Lemma 15.17 (the letter algebra is the range of the grade projection),
Lemma 15.16.

The verification data state the letter algebras on the words of pieces: the projection of a word is
`projWord Q U`, the product and unit are `letterMul a`, `letterUnit a` compressed by it (`compress`), and the
tensor product of maps between words is read through `jflat_append`. On the one-letter words these are the
physical maps of `[b, b^v]`, `b = base a` (`projWord_letter`, `projWord_letterPair`, `letterMul_eq_physMul`). So:

* `physMulMap_of_projMul`: the closure of the range under the product in the form of the verification data
  (`proj_mul`) is the map law `Q μ (Q ⊗ Q) = μ (Q ⊗ Q)`;
* `letter_unitL`, `letter_unitR`: the unit laws of the compressed product and unit on the word `[a]`;
* `letter_closure_eq`: the closure law on a component passing the range.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {p : ℕ} {base : Fin p → Fin R.letters}
  (Q : R.LetterProjections base) (a : Fin p)

/-- The projection of a one-letter word is the projection of the letter. -/
theorem projWord_letter (hQb : R.OBimod laws (Q a)) : projWord laws Q [a] = Q a := by
  rw [projWord, projWord]
  erw [otensor_oid_nil laws _ hQb.1]
  rfl

/-- The projection of the word `[a, a]` is `Q_a ⊗ Q_a`. -/
theorem projWord_letterPair (hQb : R.OBimod laws (Q a)) :
    projWord laws Q [a, a] = otensor laws (Q a) (Q a) := by
  rw [projWord, projWord_letter Q a hQb]
  rfl

variable (hQb : R.OBimod laws (Q a))
include hQb

/-- The closure of the range under the product, in the form of the verification data, is the map law. -/
theorem physMulMap_of_projMul
    (hmul : ocomp laws (projWord laws Q [a]) (ocomp laws (letterMul laws a) (projWord laws Q [a, a])) =
      ocomp laws (letterMul laws a) (projWord laws Q [a, a])) :
    ocomp laws (Q a) (ocomp laws (physMul laws (base a)) (otensor laws (Q a) (Q a))) =
      ocomp laws (physMul laws (base a)) (otensor laws (Q a) (Q a)) := by
  rw [projWord_letter Q a hQb, projWord_letterPair Q a hQb, letterMul_eq_physMul] at hmul
  exact hmul

/-- The compressed product on the word `[a]` is `μ (Q ⊗ Q)`. -/
theorem compress_letterMul
    (hmulMap : ocomp laws (Q a) (ocomp laws (physMul laws (base a)) (otensor laws (Q a) (Q a))) =
      ocomp laws (physMul laws (base a)) (otensor laws (Q a) (Q a))) :
    compress laws Q (letterMul laws a) = ocomp laws (physMul laws (base a)) (otensor laws (Q a) (Q a)) := by
  unfold compress
  rw [projWord_letter Q a hQb, projWord_letterPair Q a hQb, letterMul_eq_physMul]
  exact hmulMap

/-- The compressed unit on the word `[a]` is `Q η`. -/
theorem compress_letterUnit :
    compress laws Q (U := []) (V := [a]) (letterUnit laws a) = ocomp laws (Q a) (ocup laws (base a)) := by
  unfold compress
  rw [projWord_letter Q a hQb, letterUnit_eq_ocup]
  erw [ocomp_oid_right]
  rfl

variable (snake : R.Snake) (hb : R.StandardBends) (hQi : ocomp laws (Q a) (Q a) = Q a) (hQa : oadj laws (Q a) = Q a)
  (hmulMap : ocomp laws (Q a) (ocomp laws (physMul laws (base a)) (otensor laws (Q a) (Q a))) =
    ocomp laws (physMul laws (base a)) (otensor laws (Q a) (Q a)))
  (hci : ocomp laws (otensor laws (Q a) (oid laws [base a, R.dual (base a)])) (physCopair laws (base a)) =
    ocomp laws (otensor laws (oid laws [base a, R.dual (base a)]) (Q a)) (physCopair laws (base a)))
include snake hb hQi hQa hmulMap hci

/-- **The left unit law of the letter algebra on the word `[a]`** (Section 15), in the form of the
verification data: the compressed product after the compressed unit tensored with the projection of `[a]`. -/
theorem letter_unitL :
    ocomp laws (compress laws Q (letterMul laws a))
      (ocast R (jflat_append base [] [a]).symm (jflat_append base [a] [a]).symm
        (otensor laws (compress laws Q (U := []) (V := [a]) (letterUnit laws a)) (projWord laws Q [a]))) =
      projWord laws Q [a] := by
  have hub : R.OBimod laws (ocomp laws (Q a) (ocup laws (base a))) := obimod_ocomp hQb (obimod_ocup laws _)
  rw [compress_letterMul Q a hQb hmulMap, compress_letterUnit Q a hQb, projWord_letter Q a hQb]
  show ocomp laws (ocomp laws (physMul laws (base a)) (otensor laws (Q a) (Q a)))
    (otensor laws (ocomp laws (Q a) (ocup laws (base a))) (Q a)) = Q a
  rw [← ocomp_assoc, otensor_ocomp_obimod laws _ _ _ _ hub hQb, ocomp_assoc laws (Q a) (Q a), hQi]
  exact physMap_unitL (Q a) snake hb hQb hQi hQa hmulMap hci

/-- **The right unit law of the letter algebra on the word `[a]`**, in the form of the verification data. -/
theorem letter_unitR :
    ocomp laws (compress laws Q (letterMul laws a))
      (ocast R (jflat_append base [a] []).symm (jflat_append base [a] [a]).symm
        (otensor laws (projWord laws Q [a]) (compress laws Q (U := []) (V := [a]) (letterUnit laws a)))) =
      projWord laws Q [a] := by
  have hub : R.OBimod laws (ocomp laws (Q a) (ocup laws (base a))) := obimod_ocomp hQb (obimod_ocup laws _)
  rw [compress_letterMul Q a hQb hmulMap, compress_letterUnit Q a hQb, projWord_letter Q a hQb]
  show ocomp laws (ocomp laws (physMul laws (base a)) (otensor laws (Q a) (Q a)))
    (otensor laws (Q a) (ocomp laws (Q a) (ocup laws (base a)))) = Q a
  rw [← ocomp_assoc, otensor_ocomp_obimod laws _ _ _ _ hQb hQb, ocomp_assoc laws (Q a) (Q a), hQi]
  exact physMap_unitR (Q a) snake hb hQb hQi hQa hmulMap hci

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
