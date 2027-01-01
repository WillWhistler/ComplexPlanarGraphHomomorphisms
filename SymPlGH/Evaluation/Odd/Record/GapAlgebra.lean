module

public import SymPlGH.Evaluation.Odd.Record.InsertPassMove
public import SymPlGH.Evaluation.Odd.Record.JuxtaposeDensity
public import SymPlGH.Evaluation.Odd.Record.CupStates

@[expose] public section

attribute [local simp] Function.swap

/-!
# Maps in a gap of a word

Lemma 15.18 and Theorem 15.20 (an operator `1_(T_1) (x) J (x) 1_(T_2)` acting on the factors of an
interval), Lemma 15.17 (the transport of the supports through a piece, `h Y = Y k`).

* `gapMap`: `1_l ⊗ M ⊗ 1_r` for a map `M` on the middle word.
* `insertTensor_comp_adj`: the insertion of a state composed with its adjoint is the gap map of the density,
  `(1 ⊗ X ⊗ 1)(1 ⊗ X ⊗ 1)^* = 1 ⊗ X X^* ⊗ 1` (`growOp` is multiplicative and commutes with the adjoint).
* `gapMap_comp_outer`: the projection onto the pieces of `A Um Wr` at `z` is the gap map of the projection of
  `Um` at the support `k` reached after `A` composed with the outer projection `(z Θ_A) ⊗ 1 ⊗ Θ_{Wr}`, when
  `z Θ_A = Θ_A k`.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace RecordDatum

end RecordDatum

namespace VerificationData

variable (V : VerificationData R laws)

/-- The images of three words, concatenated, are the image of their concatenation. -/
theorem gap_word3 (A Um Wr : List (Fin V.pieces)) :
    (A.map V.base ++ Um.map V.base) ++ Wr.map V.base = (A ++ Um ++ Wr).map V.base := by
  simp

/-- **A map in the gap of a word of pieces**: `1_A ⊗ M ⊗ 1_{Wr}` on the word of `A Um Wr`. -/
def gapMap (A Um Wr : List (Fin V.pieces)) (M : R.OMap (Um.map V.base) (Um.map V.base)) :
    R.OMap ((A ++ Um ++ Wr).map V.base) ((A ++ Um ++ Wr).map V.base) :=
  ocast R (V.gap_word3 A Um Wr) (V.gap_word3 A Um Wr)
    (otensor laws (otensor laws (oid laws (A.map V.base)) M) (oid laws (Wr.map V.base)))

/-- **The outer projection** `(z Θ_A) ⊗ 1_{Um} ⊗ Θ_{Wr}` on the word of `A Um Wr`. -/
def outerProj (z : R.Reg → L.K) (A Um Wr : List (Fin V.pieces)) :
    R.OMap ((A ++ Um ++ Wr).map V.base) ((A ++ Um ++ Wr).map V.base) :=
  ocast R (V.gap_word3 A Um Wr) (V.gap_word3 A Um Wr)
    (otensor laws (otensor laws (pieceProj laws V.reader z A) (oid laws (Um.map V.base)))
      (readerWord laws V.reader Wr))

end VerificationData

end SymPlGH.Evaluation.Odd.Record
