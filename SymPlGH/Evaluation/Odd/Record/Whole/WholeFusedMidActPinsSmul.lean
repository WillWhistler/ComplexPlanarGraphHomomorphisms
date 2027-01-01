module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeFusedMidActPins

/-!
# The slices of a pinned middle action up to a scale (Lemma 15.17)

Lemma 15.17.

The loop of a chart through a passage is linear (`RecordDatum.chartLoopW_smul`), so the commutation of a chart with
the chart of an action does not see a nonzero scale of the chart (`RecordDatum.chartCommL_of_smul`). Hence a factor of
a slot piece whose conjugated slices are a common nonzero multiple of the slices of a pinned middle action commutes
with the whole turned left action (`RecordDatum.RecordVacua.chartCommL_pieceConj_of_midAct_slices_smul`): the
normalisations of the copy, of `m^* η` and of the cut need not be matched.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

section Scale

variable {L : ExactFieldPresentation} {R : RecordDatum L}
variable {Y V HV : Type} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V] [Fintype HV] [DecidableEq HV]

/-- **The loop of a chart is linear in the chart.** -/
theorem chartLoopW_smul (P : RefPassage R.Reg Y ℂ) (e : HV ≃ Y × V) (c : ℂ)
    (X : Matrix (R.Reg × V) (R.Reg × V) ℂ) : chartLoopW P e (c • X) = c • chartLoopW P e X := by
  have h : onSecond Y (c • X) = c • onSecond Y X := by
    ext p q
    simp only [onSecond, Matrix.of_apply, Matrix.smul_apply]
    split_ifs <;> simp
  unfold chartLoopW loopC
  rw [h, Matrix.mul_smul, Matrix.smul_mul]
  rfl

/-- **The commutation with the chart of an action does not see a nonzero scale of the chart.** -/
theorem chartCommL_of_smul {Wc : Matrix (R.Reg × V) (R.Reg × HV) ℂ} {P : RefPassage R.Reg Y ℂ} {e : HV ≃ Y × V}
    {X : Matrix (R.Reg × V) (R.Reg × V) ℂ} {c : ℂ} (hc : c ≠ 0) (hX : ChartCommL Wc P e (c • X)) :
    ChartCommL Wc P e X := by
  unfold ChartCommL at *
  rw [chartLoopW_smul, Matrix.mul_smul, Matrix.smul_mul] at hX
  exact smul_right_injective _ hc hX

end Scale

namespace RecordVacua

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {X : RecordVacua laws}
  {d : Fin R.letters}

/-- **A factor of a slot piece commutes with the whole turned left action when its slices are a common nonzero
multiple of those of a pinned middle action** (Lemma 15.17): as
`chartCommL_pieceConj_of_midAct_slices`, with the slice identity `P_t Σ_i (BF BY ⊗ (E_i ⊗ 1)) = c U X_(t z) U†` for
one `c ≠ 0`. -/
theorem chartCommL_pieceConj_of_midAct_slices_smul (B : X.BlockLetterActs d) (ξ : L.K) (v : X.V)
    (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) {x y : List (Fin R.letters)}
    {s : R.OMap [] (x ++ y)} {f : R.OMap ([d] ++ x) [d]} {g : R.OMap (y ++ [R.dual d]) [R.dual d]}
    (hs : R.OBimod laws s) (hf : R.OBimod laws f) (hg : R.OBimod laws g)
    (hA : (α_ (X.rH v) (⟨[d]⟩ : WordCat laws) ⟨x⟩).inv ≫ (X.wholeTurnedR B ξ v hH ▷ (⟨x⟩ : WordCat laws)) ≫
        wordRd laws f = (X.rH v ◁ wordRd laws f) ≫ X.wholeTurnedR B ξ v hH)
    {T Z K : Type} [Fintype T] [DecidableEq T] [Fintype Z] [Fintype K] (F : T → Matrix R.Reg R.Reg ℂ)
    (horth : ∀ t t', F t * F t' = if t = t' then F t else 0) (Y : Z → Matrix R.Reg R.Reg ℂ)
    (E : (T × Z) × K → Matrix (WordIdx R.letterDim (x ++ y)) (WordIdx R.letterDim []) ℂ)
    (hsS : R.unitValC laws s = ∑ i, (F i.1.1 * Y i.1.2) ⊗ₖ E i)
    (BF : T → T → Matrix (WordIdx R.letterDim [d]) (WordIdx R.letterDim [d]) ℂ)
    (BY : Z → Z → Matrix (WordIdx R.letterDim [d]) (WordIdx R.letterDim [d]) ℂ)
    (hB : ∀ t z, rightCutMat (R.wordPassC laws [d]) (F t * Y z) =
      ∑ q : T × Z, (F q.1 * Y q.2) ⊗ₖ (BF q.1 t * BY q.2 z))
    (P : T → Matrix (WordIdx R.letterDim ([d] ++ [R.dual d]))
      (WordIdx R.letterDim (([d] ++ x) ++ (y ++ [R.dual d]))) ℂ)
    (hfg : R.unitValC laws (otensor laws f g) = ∑ t, F t ⊗ₖ P t) {Wp : Type} [Fintype Wp] [DecidableEq Wp]
    (U : Matrix (WordIdx R.letterDim [fusedX R d true, fusedY R d true]) Wp ℂ) (Xs : T × Z → Matrix Wp Wp ℂ)
    {c : ℂ} (hc : c ≠ 0)
    (hsl : ∀ q : T × Z, P q.1 * ∑ i,
      ((BF q.1 i.1.1 * BY q.2 i.1.2) ⊗ₖ
        (E i ⊗ₖ (1 : Matrix (WordIdx R.letterDim [R.dual d]) (WordIdx R.letterDim [R.dual d]) ℂ)).submatrix
          (appendEquiv R.letterDim (x ++ y) [R.dual d]) (appendEquiv R.letterDim [] [R.dual d])).submatrix
        ((Equiv.cast (congrArg (WordIdx R.letterDim) (midIns_word [d] x y [R.dual d]).symm)).trans
          (appendEquiv R.letterDim [d] ((x ++ y) ++ [R.dual d])))
        (appendEquiv R.letterDim [d] ([] ++ [R.dual d])) = c • (U * Xs q * Uᴴ)) :
    ChartCommL (wordMatChart laws (wholeFusedLact B ξ v hH true)) (R.wordPassC laws (X.host v))
      (appendEquiv R.letterDim (X.host v) [fusedX R d true, fusedY R d true])
      (pieceConj U (∑ q : T × Z, (F q.1 * Y q.2) ⊗ₖ Xs q)) := by
  have h := chartCommL_pieceConj_of_midAct_slices B ξ v hH hs hf hg hA F horth Y E hsS BF BY hB P hfg U
    (fun q => c • Xs q) (fun q => (hsl q).trans (by rw [Matrix.mul_smul, Matrix.smul_mul]))
  refine chartCommL_of_smul hc ?_
  have e : pieceConj U (∑ q : T × Z, (F q.1 * Y q.2) ⊗ₖ (c • Xs q)) =
      c • pieceConj (R := R) U (∑ q : T × Z, (F q.1 * Y q.2) ⊗ₖ Xs q) := by
    simp only [pieceConj, Matrix.kronecker_smul, ← Finset.smul_sum, Matrix.mul_smul, Matrix.smul_mul]
  rw [← e]
  exact h

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
