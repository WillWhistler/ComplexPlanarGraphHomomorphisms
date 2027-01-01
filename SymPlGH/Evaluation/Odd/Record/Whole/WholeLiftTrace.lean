module

public import SymPlGH.Evaluation.Odd.Record.ReaderCorner
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLiftsOfVacua
public import SymPlGH.Evaluation.Odd.Record.ClosedPasses
public import SymPlGH.Evaluation.Odd.Record.CarriedCuts
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCutProduct
public import SymPlGH.Evaluation.Odd.Record.Support.SupportProjections
public import SymPlGH.Evaluation.Odd.Record.VerificationInvariants

/-!
# The trace of a whole lift of realized vacua

Lemma 15.17 (the dimension of the lifted block, `d_B dim(h_i R)`), Lemma 15.17 (with standard bends the contractions
are ordinary positive traces).

A central element acting equally on both sides of every letter acts equally on both sides of every bimodule map
(`RecordDatum.rcut_eq_ocut_of_letters`, through the passage of its source word).

For realized vacua whose block cuts have right closure `b` on their supports, `bendTrace (host v) (Q v i) = b • s_i`:
the partial trace over its host of a block cut is `b L_{s_i}` (`RecordVacua.wordTrace_Q`), a block cut cut by a central
`y` has the trace `b tr L_{y s_i}` (`RecordVacua.trace_ocut_Q`), and the projection `z (Q_i ⊗ Q_j)` of a whole lift cut
by a central `y` has the trace `b² tr L_{y z s_i s_j}` (`RecordVacua.trace_ocut_proj`): the tensor trace formula closes
`Q_j` on the right to `b s_j`, the right cut by `s_j` is its left cut on `Q_i`, and the bend trace of `y z s_j Q_i` is
`b y z s_j s_i`. So the projection of a whole lift cut by a central `p` below its incidence has the trace `b² tr L_p`
(`RecordVacua.trace_ocut_proj_of_le`), the trace hypothesis of `LocalCharts.trace_leftSupp_proj`.

The right closure of the completion `1_R ⊗ M` of an endomorphism of a word natural for its passages is `tr M`
(`RecordDatum.bendTrace_ocomplete`); so block cuts in completion form `s_i (1_R ⊗ D)` with `tr D = b` have right
closure `b` on their supports (`RecordVacua.bendTrace_Q_of_complete`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **A central element acting equally on both sides of a letter passes the letter.** -/
theorem passes_of_letter_cut {z : R.Reg → L.K} (hz : R.IsCentral z) (c : Fin R.letters)
    (hc : ocut R z (oid laws [c]) = rcut laws z (oid laws [c])) : Passes (R.leftMul z) (R.refPassage laws c) := by
  refine passes_letter_of_word laws c (passes_of_otensor_ocut laws hz [c] ?_)
  have e1 : (otensor laws (oid laws [c]) (ocut R z (oid laws [])) : R.OMap ([c] ++ []) ([c] ++ [])) =
      rcut laws z (oid laws [c]) := rfl
  rw [e1, ← hc, otensor_oid_oid]
  rfl

/-- **A central element acting equally on both sides of every letter acts equally on both sides of every bimodule
map.** -/
theorem rcut_eq_ocut_of_letters {z : R.Reg → L.K} (hz : R.IsCentral z)
    (hl : ∀ c, ocut R z (oid laws [c]) = rcut laws z (oid laws [c])) {u v : List (Fin R.letters)} (f : R.OMap u v)
    (hf : R.OBimod laws f) : rcut laws z f = ocut R z f :=
  (ocut_eq_rcut_of_passesAs hz ((passesAs_self_iff _ _).2
    (passes_word laws (R.leftMul z) (fun c => passes_of_letter_cut laws hz c (hl c)) u)) f hf).symm

/-- The partial trace over the empty word of a cut of its identity is the left multiplication. -/
theorem wordTrace_ocut_oid_nil (z : R.Reg → L.K) : R.wordTrace laws (ocut R z (oid laws [])) = R.leftMul z := by
  ext s₂ s
  simp only [wordTrace, Matrix.of_apply, Fintype.sum_unique]
  rw [atUnit_ocut, atUnit_oid_one, Matrix.mul_one, Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one]

namespace RecordVacua

variable {laws} (X : RecordVacua laws)

/-- **The partial trace over its host of a block cut with right closure `b` on its support `s` is `b L_s`.** -/
theorem wordTrace_Q (hs : R.Snake) (hb : R.StandardBends)
    (hQ : ∀ v i, bendTrace laws (X.host v) (X.Q v i) = (X.b v : L.K) • ocut R (X.s v i) (oid laws []))
    (v : X.V) (i : X.ι v) : R.wordTrace laws (X.Q v i) = (X.b v : L.K) • R.leftMul (X.s v i) := by
  ext s₂ s
  simp only [wordTrace, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← atUnit_bendTrace_apply laws hs hb, hQ, atUnit_smul, Matrix.smul_apply, atUnit_ocut, atUnit_oid_one,
    Matrix.mul_one, Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one, smul_eq_mul]

/-- **A block cut with right closure `b` on its support `s`, cut by a central `y`, has the trace `b tr L_{y s}`.** -/
theorem trace_ocut_Q (hs : R.Snake) (hb : R.StandardBends)
    (hQ : ∀ v i, bendTrace laws (X.host v) (X.Q v i) = (X.b v : L.K) • ocut R (X.s v i) (oid laws []))
    (v : X.V) (i : X.ι v) {y : R.Reg → L.K} (hy : R.IsCentral y) :
    Matrix.trace (atUnit (R.regAlgebra laws) (ocut R y (X.Q v i))) =
      (X.b v : L.K) * Matrix.trace (R.leftMul (R.prod y (X.s v i))) := by
  rw [← trace_bendTrace laws hs hb (X.host v) (ocut R y (X.Q v i)), bendTrace_ocut laws hy, hQ, ocut_smul,
    atUnit_smul, Matrix.trace_smul, trace_atUnit_ocut_ocut_oid laws, leftMul_mul_leftMul laws, smul_eq_mul]

/-- **The trace of a whole lift of realized vacua** (Section 15): when the block cuts have right closure
`b` on their supports, the projection `z (Q_i ⊗ Q_j)` of a whole lift cut by a central `y` has the trace
`b² tr L_{y z s_i s_j}`, the incidence of the whole type being `z s_i s_j`. -/
theorem trace_ocut_proj (hs : R.Snake) (hb : R.StandardBends)
    (hQ : ∀ v i, bendTrace laws (X.host v) (X.Q v i) = (X.b v : L.K) • ocut R (X.s v i) (oid laws []))
    (t : X.WT) {y : R.Reg → L.K} (hy : R.IsCentral y) :
    Matrix.trace (atUnit (R.regAlgebra laws) (ocut R y (X.wholeLifts.proj t))) =
      (X.b t.1 : L.K) ^ 2 * Matrix.trace (R.leftMul (R.prod y (X.wholeLifts.inc t))) := by
  obtain ⟨v, i, j, d⟩ := t
  have hyz : R.IsCentral (R.prod y (X.z v d)) := isCentral_prod laws hy (X.z_central v d)
  have hyzj : R.IsCentral (R.prod (R.prod y (X.z v d)) (X.s v j)) := isCentral_prod laws hyz (X.s_central v j)
  have hel : R.prod (R.prod (R.prod y (X.z v d)) (X.s v j)) (X.s v i) =
      R.prod y (R.prod (X.z v d) (R.prod (X.s v i) (X.s v j))) := by
    rw [R.prod_assoc laws, R.prod_assoc laws, prod_comm_of_central (X.s_central v j) (X.s v i)]
  have hQj : rcut laws (X.s v j) (X.Q v i) = ocut R (X.s v j) (X.Q v i) :=
    rcut_eq_ocut_of_letters laws (X.s_central v j) (X.s_letter v j) (X.Q v i) (X.obimod_Q v i)
  have hrc : Matrix.trace (R.passedTrace laws (ocut R (R.prod y (X.z v d)) (X.Q v i)) * R.leftMul (X.s v j)) =
      Matrix.trace (atUnit (R.regAlgebra laws) (ocut R (R.prod (R.prod y (X.z v d)) (X.s v j)) (X.Q v i))) := by
    rw [← wordTrace_ocut_oid_nil laws (X.s v j), ← trace_atUnit_otensor, trace_otensor_ocut_nil, rcut_ocut laws hyz,
      hQj, ocut_ocut laws]
  show Matrix.trace (atUnit (R.regAlgebra laws)
      (ocut R y (ocut R (X.z v d) (otensor laws (X.Q v i) (X.Q v j))))) =
    (X.b v : L.K) ^ 2 * Matrix.trace (R.leftMul (R.prod y (R.prod (X.z v d) (R.prod (X.s v i) (X.s v j)))))
  rw [ocut_ocut laws, ← otensor_ocut_left laws hyz, trace_atUnit_otensor, X.wordTrace_Q hs hb hQ v j, Matrix.mul_smul,
    Matrix.trace_smul, hrc, X.trace_ocut_Q hs hb hQ v i hyzj, hel, smul_eq_mul, sq, mul_assoc]

/-- **The projection of a whole lift cut by a central `p` below its incidence has the trace `b² tr L_p`.** -/
theorem trace_ocut_proj_of_le (hs : R.Snake) (hb : R.StandardBends)
    (hQ : ∀ v i, bendTrace laws (X.host v) (X.Q v i) = (X.b v : L.K) • ocut R (X.s v i) (oid laws []))
    (t : X.WT) {p : R.Reg → L.K} (hp : R.IsCentral p) (hle : R.prod p (X.wholeLifts.inc t) = p) :
    Matrix.trace (atUnit (R.regAlgebra laws) (ocut R p (X.wholeLifts.proj t))) =
      (X.wholeLifts.dim t : L.K) ^ 2 * Matrix.trace (R.leftMul p) := by
  rw [X.trace_ocut_proj hs hb hQ t hp]
  exact congrArg (fun q => (X.b t.1 : L.K) ^ 2 * Matrix.trace (R.leftMul q)) hle

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
