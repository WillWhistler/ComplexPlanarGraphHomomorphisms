module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeReachLive
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeTransportInverse
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotMateGrams
public import SymPlGH.Evaluation.Odd.Record.ComponentTransport
public import SymPlGH.Evaluation.Odd.Record.Corner.CornerGrams

@[expose] public section

attribute [local simp] Function.swap

/-!
# A one-sided chart on the readers cut by a central idempotent, and the right cut it transports

Lemma 15.17 (the right multiplication by `k` on a piece acts as the left multiplication by a
central projection; `h Y = Y k`), Lemma 15.17 (the selected pieces, the chart of the whole letter),
Lemma 15.17 (the mates of the readers).

For a self-adjoint idempotent reader `A` with cap weight `G_A = β L_Q` and a central self-adjoint idempotent `e`, put
`V = e A`. The corner `T = e (A ⊗ A^∨)` contains `K = V ⊗ V^∨`, which contains the range `P P^*` of an action chart `P`
of `V` with `P^* P = p π`; the trace of `T` is `β tr V = β² tr L_p = tr P^* P`, so `P P^* = K` and
`V ⊗ V^∨ = V ⊗ A^∨` (`range_of_mixed_trace`, by `equal_nested_idem`). Testing the second equality against central
cuts gives `G_V² = β G_V`, so `k = β⁻¹ gramValue(pieceCap(V)^*)` is a central idempotent with `A k = V`
(`right_cut_of_mixed`). With the action laws on the cut readers and the powers rule for the chart, the charts are lawful
and the right supports transport the original readers: `rcut (rightSupp a) (rd a) = ocut e (rd a)`
(`WholeLifts.LocalActions.charts_laws_of_uncut_cap`).
-/

noncomputable section
set_option autoImplicit false
namespace SymPlGH.Evaluation.Odd.Record.RecordDatum
open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- The word trace of the left cut by `z` is the left multiplication by `z` times the word trace. -/
theorem wordTrace_left_cut {u : List (Fin R.letters)} (z : R.Reg → L.K) (f : R.OMap u u) :
    R.wordTrace laws (ocut R z f) = R.leftMul z * R.wordTrace laws f := by
  ext i j
  simp only [wordTrace, Matrix.of_apply, atUnit_ocut, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.mul_sum]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact Finset.sum_comm

variable {b : Fin R.letters} {A : R.OMap [b] [b]}

/-- The passed trace of the right cut by a central `z` is the left multiplication by `z` times the
passed trace. -/
theorem passedTrace_right_cut (hs : R.Snake) (hb : R.StandardBends) (hA : R.OBimod laws A)
    {z : R.Reg → L.K} (hz : R.IsCentral z) :
    R.passedTrace laws (rcut laws z A) = R.leftMul z * R.passedTrace laws A := by
  rw [← wordTrace_mateLetter laws hs hb (obimod_rcut hz hA), mateLetter_rcut hz hA,
    wordTrace_left_cut, wordTrace_mateLetter laws hs hb hA]

/-- Two nested self-adjoint idempotent bimodule maps (`K Q = Q`) with equal traces at the unit are
    equal. -/
theorem equal_nested_idem {u : List (Fin R.letters)} {K Q : R.OMap u u}
    (hk : R.OBimod laws K) (hq : R.OBimod laws Q)
    (hk2 : ocomp laws K K = K) (hq2 : ocomp laws Q Q = Q)
    (hks : oadj laws K = K) (hqs : oadj laws Q = Q)
    (hkq : ocomp laws K Q = Q)
    (ht : Matrix.trace (atUnit (R.regAlgebra laws) K) = Matrix.trace (atUnit (R.regAlgebra laws) Q)) :
    K = Q := by
  have hqk := congrArg (oadj laws) hkq
  rw [oadj_ocomp, hqs, hks] at hqk
  apply sub_eq_zero.mp
  apply eq_zero_of_trace_oadj_ocomp (laws := laws) (obimod_sub' hk hq).1
  rw [oadj_sub', hks, hqs, ocomp_sub_left', ocomp_sub_right', ocomp_sub_right',
    hk2, hkq, hqk, hq2, sub_self, sub_zero, atUnit_sub', Matrix.trace_sub, ht, sub_self]

/-- If the passed trace of an idempotent self-adjoint bimodule map is a multiple of the central
idempotent `Q`, the right cut by `Q` leaves it unchanged. -/
theorem rcut_full_weight (hs : R.Snake) (hb : R.StandardBends) (hA : R.OBimod laws A)
    (hi : ocomp laws A A = A) (ha : oadj laws A = A)
    {Q : R.Reg → L.K} (hc : R.IsCentral Q) (hq : R.prod Q Q = Q) {β : L.K}
    (hg : R.passedTrace laws A = β • R.leftMul Q) : rcut laws Q A = A := by
  have hB := obimod_rcut hc hA
  have hw : ocomp laws A (rcut laws Q A) = rcut laws Q A := by rw [ocomp_rcut hc _ _ hA.1 hA, hi]
  symm
  refine equal_nested_idem hA hB hi ?_ ha ?_ hw ?_
  · rw [← rcut_ocomp hc _ _ hB, hw, rcut_rcut hc hc, hq]
  · rw [oadj_rcut hc _ hA.2.2, star_eq_of_centralIdem laws hc hq, ha]
  · rw [← trace_passedTrace laws A, ← trace_passedTrace laws (rcut laws Q A),
      passedTrace_right_cut hs hb hA hc, hg, Matrix.mul_smul, leftMul_mul_leftMul laws, hq]

/-- The trace of the left cut of `A` tensored with the mate letter of `A` is `β` times the trace of
the left cut. -/
theorem mixed_trace (hs : R.Snake) (hb : R.StandardBends) (hA : R.OBimod laws A)
    (hi : ocomp laws A A = A) (ha : oadj laws A = A)
    {Q : R.Reg → L.K} (hc : R.IsCentral Q) (hq : R.prod Q Q = Q) {β : L.K}
    (hg : R.passedTrace laws A = β • R.leftMul Q) {e : R.Reg → L.K} (he : R.IsCentral e) :
    Matrix.trace (atUnit (R.regAlgebra laws) (otensor laws (ocut R e A) (mateLetter laws b A))) =
      β * Matrix.trace (atUnit (R.regAlgebra laws) (ocut R e A)) := by
  have h := passedTrace_right_cut hs hb (obimod_ocut he hA) hc
  rw [rcut_ocut laws he, rcut_full_weight hs hb hA hi ha hc hq hg] at h
  rw [trace_atUnit_otensor, wordTrace_mateLetter laws hs hb hA, hg, Matrix.trace_mul_comm,
    Matrix.smul_mul, ← h, Matrix.trace_smul, smul_eq_mul, trace_passedTrace]

/-- The left cut of an idempotent bimodule map by a central idempotent is idempotent. -/
theorem ocut_idem_of_idem {u : List (Fin R.letters)} {f : R.OMap u u} (hf : R.OBimod laws f)
    (hf2 : ocomp laws f f = f) {e : R.Reg → L.K} (he : R.IsCentral e) (he2 : R.prod e e = e) :
    ocomp laws (ocut R e f) (ocut R e f) = ocut R e f := by
  rw [← ocut_ocomp, ocomp_ocut_right laws he _ _ hf.1 hf.2.1, hf2, ocut_ocut laws, he2]

/-- The piece corner of the left-cut readers is the right cut of the left cut of the piece corner.
-/
theorem mixed_corners {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base}
    (hs : R.Snake) (hr : ∀ a, R.OBimod laws (rd a)) {e : R.Reg → L.K} (he : R.IsCentral e) (a : Fin p) :
    pieceCorner laws (fun i => ocut R e (rd i)) a =
      rcut laws e (ocut R e (pieceCorner laws rd a)) := by
  rw [pieceCorner_eq_otensor_mate hs (fun i => obimod_ocut he (hr i)) a,
    pieceCorner_eq_otensor_mate hs hr a, mateLetter_ocut he (hr a), otensor_rcut_right, otensor_ocut_left laws he]

end SymPlGH.Evaluation.Odd.Record.RecordDatum
end
noncomputable section
set_option autoImplicit false
namespace SymPlGH.Evaluation.Odd.Record.RecordDatum
open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- If a bimodule map `P` with `P Pᴴ P = P` is absorbed by the piece corner of the cut readers and
    its Gram trace is `β` times the trace of the cut reader, then `P Pᴴ` is that piece corner, and
    the cut reader tensored with the mate letter of the cut reader equals its tensor with the mate
    letter of the reader. -/
theorem range_of_mixed_trace {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base}
    (hs : R.Snake) (hb : R.StandardBends) (hr : ∀ a, R.OBimod laws (rd a))
    (hi : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (ha : ∀ a, oadj laws (rd a) = rd a) {e : R.Reg → L.K} (he : R.IsCentral e)
    (he2 : R.prod e e = e) (a : Fin p) {Q : R.Reg → L.K} (hc : R.IsCentral Q) (hq : R.prod Q Q = Q)
    {β : L.K} (hg : R.passedTrace laws (rd a) = β • R.leftMul Q)
    {u : List (Fin R.letters)} {P : R.OMap u [base a, R.dual (base a)]} (hP : R.OBimod laws P)
    (hIP : ocomp laws P (ocomp laws (oadj laws P) P) = P)
    (hKP : ocomp laws (pieceCorner laws (fun i => ocut R e (rd i)) a) P = P)
    (ht : Matrix.trace (atUnit (R.regAlgebra laws) (ocomp laws (oadj laws P) P)) =
      β * Matrix.trace (atUnit (R.regAlgebra laws) (ocut R e (rd a)))) :
    ocomp laws P (oadj laws P) = pieceCorner laws (fun i => ocut R e (rd i)) a ∧
    otensor laws (ocut R e (rd a)) (mateLetter laws (base a) (ocut R e (rd a))) =
      otensor laws (ocut R e (rd a)) (mateLetter laws (base a) (rd a)) := by
  let T := ocut R e (pieceCorner laws rd a)
  let K := pieceCorner laws (fun i => ocut R e (rd i)) a
  have hf := pieceCorner_bimod hr a
  have hT := obimod_ocut he hf
  have hT2 : ocomp laws T T = T := ocut_idem_of_idem hf (pieceCorner_idem hs hr hi a) he he2
  have hTs : oadj laws T = T := by
    unfold T
    rw [oadj_ocut laws he _ hf.2.1, star_eq_of_centralIdem laws he he2, pieceCorner_adj hs hb hr ha]
  have htensor : T = otensor laws (ocut R e (rd a)) (mateLetter laws (base a) (rd a)) := by
    unfold T
    rw [pieceCorner_eq_otensor_mate hs hr, otensor_ocut_left laws he]
  have hk : K = rcut laws e T := mixed_corners hs hr he a
  have htk : ocomp laws T K = K := by rw [hk, ocomp_rcut he _ _ hT.1 hT, hT2]
  have hkt : ocomp laws K T = K := by rw [hk, ← rcut_ocomp he _ _ hT, hT2]
  have htp : ocomp laws T P = P := by
    have hrw := congrArg (ocomp laws T) hKP
    rw [ocomp_assoc, htk, hKP] at hrw
    exact hrw.symm
  have hp2 : ocomp laws (ocomp laws P (oadj laws P)) (ocomp laws P (oadj laws P)) =
      ocomp laws P (oadj laws P) := by
    rw [← ocomp_assoc, ocomp_assoc laws (oadj laws P) P, ocomp_assoc laws P, hIP]
  have hps : oadj laws (ocomp laws P (oadj laws P)) = ocomp laws P (oadj laws P) := by
    rw [oadj_ocomp, oadj_oadj laws _ hP.1]
  have hw : T = ocomp laws P (oadj laws P) := by
    refine equal_nested_idem hT (obimod_ocomp hP (obimod_oadj laws hP)) hT2 hp2 hTs hps
      (by rw [ocomp_assoc, htp]) ?_
    rw [htensor, mixed_trace hs hb (hr a) (hi a) (ha a) hc hq hg he, ← ht]
    unfold ocomp
    rw [atUnit_compNode, atUnit_compNode, Matrix.trace_mul_comm]
  have hkt' : K = T := by
    rw [← hkt, hw, ocomp_assoc, hKP]
  refine ⟨hw.symm.trans hkt'.symm, ?_⟩
  exact (pieceCorner_eq_otensor_mate hs (fun i => obimod_ocut he (hr i)) a).symm.trans
    (hkt'.trans htensor)

variable {b : Fin R.letters} {A V : R.OMap [b] [b]}

/-- The right cut of an idempotent `V` absorbs `V` in the tensor test with any bimodule map. -/
theorem cut_test_tensor (hV : R.OBimod laws V) (hi : ocomp laws V V = V)
    {z : R.Reg → L.K} (hz : R.IsCentral z) (X : R.OMap [R.dual b] [R.dual b]) (hX : R.OBimod laws X) :
    ocomp laws (otensor laws (rcut laws z V) (oid laws [R.dual b])) (otensor laws V X) =
      otensor laws (rcut laws z V) X := by
  rw [otensor_ocomp_obimod laws _ _ _ _ hV (obimod_oid laws _), ← rcut_ocomp hz _ _ hV, hi,
    ocomp_oid_left laws _ hX.1]

/-- From the mixed test, the central element `k` is idempotent and the right cut of `A` by `k` is
`V`. -/
theorem right_cut_of_mixed (hs : R.Snake) (hb : R.StandardBends)
    (hA : R.OBimod laws A) (hi : ocomp laws A A = A) (ha : oadj laws A = A)
    (hV : R.OBimod laws V) (hvi : ocomp laws V V = V) (hva : oadj laws V = V)
    (hav : ocomp laws A V = V)
    {Q k : R.Reg → L.K} (hc : R.IsCentral Q) (hq : R.prod Q Q = Q) (hk : R.IsCentral k)
    {β : L.K} (hb0 : β ≠ 0)
    (hg : R.passedTrace laws A = β • R.leftMul Q)
    (hv : R.passedTrace laws V = β • R.leftMul k)
    (hm : otensor laws V (mateLetter laws b V) = otensor laws V (mateLetter laws b A)) :
    R.prod k k = k ∧ rcut laws k A = V := by
  have hqv : rcut laws Q V = V := by
    have h := congrArg (rcut laws Q) hav
    rw [rcut_ocomp hc _ _ hV, rcut_full_weight hs hb hA hi ha hc hq hg, hav] at h
    exact h.symm
  have hqk : R.prod Q k = k := by
    have h := passedTrace_right_cut hs hb hV hc
    rw [hqv, hv, Matrix.mul_smul, leftMul_mul_leftMul laws] at h
    exact leftMul_injective laws (smul_right_injective _ hb0 h.symm)
  have hkk : R.prod k k = k := by
    apply eq_of_trace_leftMul_central laws (R.isCentral_prod laws hk hk) hk
    intro z hz
    have h := congrArg (ocomp laws (otensor laws (rcut laws z V) (oid laws [R.dual b]))) hm
    rw [cut_test_tensor hV hvi hz _ (obimod_mateLetter hV),
      cut_test_tensor hV hvi hz _ (obimod_mateLetter hA)] at h
    have ht := congrArg (fun g => Matrix.trace (atUnit (R.regAlgebra laws) g)) h
    rw [trace_atUnit_otensor, trace_atUnit_otensor, wordTrace_mateLetter laws hs hb hV,
      wordTrace_mateLetter laws hs hb hA, passedTrace_right_cut hs hb hV hz, hv, hg,
      Matrix.mul_assoc, Matrix.mul_assoc] at ht
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at ht
    rw [leftMul_mul_leftMul laws k k, leftMul_mul_leftMul laws k Q,
      prod_comm_of_central hk Q, hqk] at ht
    rw [Matrix.trace_mul_comm, Matrix.trace_mul_comm (R.leftMul k)]
    exact mul_left_cancel₀ hb0 (mul_left_cancel₀ hb0 ht)
  have hvk := rcut_full_weight hs hb hV hvi hva hk hkk hv
  have hB := obimod_rcut hk hA
  have hw : ocomp laws A (rcut laws k A) = rcut laws k A := by rw [ocomp_rcut hk _ _ hA.1 hA, hi]
  refine ⟨hkk, equal_nested_idem hB hV ?_ hvi ?_ hva ?_ ?_⟩
  · rw [← rcut_ocomp hk _ _ hB, hw, rcut_rcut hk hk, hkk]
  · rw [oadj_rcut hk _ hA.2.2, star_eq_of_centralIdem laws hk hkk, ha]
  · rw [← rcut_ocomp hk _ _ hV, hav, hvk]
  · rw [← trace_passedTrace laws (rcut laws k A), ← trace_passedTrace laws V,
      passedTrace_right_cut hs hb hA hk, hg, hv, Matrix.mul_smul, leftMul_mul_leftMul laws,
      prod_comm_of_central hk Q, hqk]

end SymPlGH.Evaluation.Odd.Record.RecordDatum
end

noncomputable section
set_option autoImplicit false
namespace SymPlGH.Evaluation.Odd.Record.RecordDatum.WholeLifts.LocalActions
open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}
  {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base}

/-- Input cap weight at the original reader, cup weight at the left cut.
The action laws are for the cut. Output includes transport of the cut. -/
theorem charts_laws_of_uncut_cap (hW : W.Laws) (hs : R.Snake) (hb : R.StandardBends)
    (hr : ∀ a, R.OBimod laws (rd a)) (hi : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (ha : ∀ a, oadj laws (rd a) = rd a) {e : R.Reg → L.K} (he : R.IsCentral e)
    (he2 : R.prod e e = e)
    {Λ : W.LocalActions (base := base) (fun i => ocut R e (rd i))} (hΛ : Λ.Laws)
    (hpow : ∀ a, ∃ n m, n < m ∧ ∃ c : L.K, c ≠ 0 ∧
      atUnit (R.regAlgebra laws) (ocomp laws (oadj laws (Λ.chart a)) (Λ.chart a)) ^ m =
        c • atUnit (R.regAlgebra laws) (ocomp laws (oadj laws (Λ.chart a)) (Λ.chart a)) ^ n)
    {β : Fin p → L.K} (hd : ∀ a, (W.dim (Λ.ty a) : L.K) = β a)
    {pa Q : Fin p → R.Reg → L.K} (hpp : ∀ a, R.prod (pa a) (pa a) = pa a)
    (hqc : ∀ a, R.IsCentral (Q a)) (hqq : ∀ a, R.prod (Q a) (Q a) = Q a)
    (hp : ∀ a, R.gramValue (atUnit (R.regAlgebra laws)
      (pieceCup laws (base := base) (fun i => ocut R e (rd i)) a)) = β a • pa a)
    (hq : ∀ a, R.gramValue (atUnit (R.regAlgebra laws)
      (oadj laws (pieceCap laws rd a))) = β a • Q a)
    (hdim : ∀ a, Matrix.trace (atUnit (R.regAlgebra laws) (ocut R (pa a) (W.proj (Λ.ty a)))) =
      β a ^ 2 * Matrix.trace (R.leftMul (pa a))) :
    Λ.charts.Laws ∧ ∀ a, rcut laws (Λ.charts.rightSupp a) (rd a) = ocut R e (rd a) := by
  let V : R.PieceReaders base := fun i => ocut R e (rd i)
  have hv : ∀ i, R.OBimod laws (V i) := fun i => obimod_ocut he (hr i)
  have hvi : ∀ i, ocomp laws (V i) (V i) = V i := fun i => ocut_idem_of_idem (hr i) (hi i) he he2
  have hva : ∀ i, oadj laws (V i) = V i := by
    intro i
    unfold V
    rw [oadj_ocut laws he _ (hr i).2.1, star_eq_of_centralIdem laws he he2, ha]
  have hβ : ∀ i, β i ≠ 0 := fun i => (hd i) ▸ LocalCharts.dim_ne_zero hW (Λ.ty i)
  have hls := fun i => Λ.charts.leftSupp_idem_of (hβ i) (hd i) (hp i) (hpp i)
  have hG := fun i => chart_adj_chart hW hv hΛ hs i (hpow i)
  have key : ∀ a, ocomp laws (Λ.chart a) (oadj laws (Λ.chart a)) = pieceCorner laws V a ∧
      R.prod (Λ.charts.rightSupp a) (Λ.charts.rightSupp a) = Λ.charts.rightSupp a ∧
      rcut laws (Λ.charts.rightSupp a) (rd a) = V a := by
    intro a
    have hlsc := (LocalCharts.bentGram_eq (Ch := Λ.charts) hW hv a).1
    have hπ := hW.obimod_proj (Λ.ty a)
    have hGG : ocomp laws (ocomp laws (oadj laws (Λ.chart a)) (Λ.chart a))
        (ocomp laws (oadj laws (Λ.chart a)) (Λ.chart a)) =
        (1 : L.K) • ocomp laws (oadj laws (Λ.chart a)) (Λ.chart a) := by
      rw [one_smul, hG, ← ocut_ocomp, ocomp_ocut_right laws hlsc _ _ hπ.1 hπ.2.1,
        hW.proj_idem, ocut_ocut laws, hls]
    have hPG := ocomp_gram_of_mul_self (obimod_chart hΛ a) (chart_proj hW hv hΛ a) hGG
    rw [one_smul] at hPG
    have hg : R.passedTrace laws (rd a) = β a • R.leftMul (Q a) := by
      rw [passedTrace_eq_leftMul_gram laws hs hb (hr a) (hi a) (ha a)]
      exact (congrArg R.leftMul (hq a)).trans (leftMul_smul _ _)
    have ht : Matrix.trace (atUnit (R.regAlgebra laws) (ocomp laws (oadj laws (Λ.chart a)) (Λ.chart a))) =
        β a * Matrix.trace (atUnit (R.regAlgebra laws) (V a)) := by
      have ht' : Matrix.trace (atUnit (R.regAlgebra laws) (V a)) =
          Matrix.trace (R.leftMul (R.gramValue (atUnit (R.regAlgebra laws) (pieceCup laws V a)))) := by
        have h := trace_atUnit_eq_trace_leftMul_gram laws hs hb (V a) (hv a) (hvi a) (hva a)
        rw [cupWord_single] at h
        exact h
      rw [hG, Λ.charts.leftSupp_eq (hβ a) (hd a) (hp a), hdim, ht', hp, leftMul_smul,
        Matrix.trace_smul, smul_eq_mul, sq, mul_assoc]
    obtain ⟨hfinish, hm⟩ := range_of_mixed_trace hs hb hr hi ha he he2 a (hqc a) (hqq a) hg
      (obimod_chart hΛ a) hPG (corner_chart hW hv hΛ hs a) ht
    have hc := (LocalCharts.capGram_eq (Ch := Λ.charts) hW hv a).1
    have hvG : R.passedTrace laws (V a) = β a • R.leftMul (Λ.charts.rightSupp a) := by
      rw [passedTrace_eq_leftMul_gram laws hs hb (hv a) (hvi a) (hva a)]
      unfold LocalCharts.rightSupp
      rw [show (W.dim (Λ.charts.ty a) : L.K) = β a from hd a, leftMul_smul, smul_smul,
        mul_inv_cancel₀ (hβ a), one_smul]
      rfl
    have hav : ocomp laws (rd a) (V a) = V a := by
      unfold V
      rw [ocomp_ocut_right laws he _ _ (hr a).1 (hr a).2.1, hi]
    exact ⟨hfinish, right_cut_of_mixed hs hb (hr a) (hi a) (ha a) (hv a) (hvi a) (hva a) hav
      (hqc a) (hqq a) hc (hβ a) hg hvG hm⟩
  refine ⟨?_, fun a => (key a).2.2⟩
  exact {
    obimod_chart := obimod_chart hΛ
    chart_proj := chart_proj hW hv hΛ
    corner_chart := corner_chart hW hv hΛ hs
    chart_mul := chart_mul hW hv hΛ hs
    chart_unit := chart_unit hW hv hΛ
    chart_pass := chart_pass hW hv hΛ
    chart_adj_chart := hG
    chart_chart_adj := fun a => (key a).1
    leftSupp_idem := hls
    rightSupp_idem := fun a => (key a).2.1 }

end SymPlGH.Evaluation.Odd.Record.RecordDatum.WholeLifts.LocalActions
