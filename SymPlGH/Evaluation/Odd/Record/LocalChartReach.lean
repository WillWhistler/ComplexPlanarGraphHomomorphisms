module

public import SymPlGH.Evaluation.Odd.Record.OneSlotCharts
public import SymPlGH.Evaluation.Odd.Record.Member.MemberReach
public import SymPlGH.Evaluation.Odd.Record.LetterAtoms

/-!
# Reach from one lawful chart (Lemma 15.17)

Lemma 15.17 (in the proof, exactly one `k` has `r := eΘk = eΘ ≠ 0`).

A lawful chart of projection readers transports every idempotent scalar `z` through each reader: `zΘ = Θr` for an
idempotent scalar `r`, the normalized cap Gram of `zΘ` (`RecordDatum.WholeLifts.LocalCharts.scalar_transport_of_chart`,
by `right_cut_of_mixed`, the mixed corner `zΘ ⊗ (zΘ)^∨ = zΘ ⊗ Θ^∨` holding since the scalar passes the corner). At an
atom `e` with `eΘ ≠ 0`, one atom `k ≤ r` has `Θk ≠ 0`, and `eΘk` is `0` or `eΘ`; so `eΘ = Θk`, and the reader reaches an
atom from every atom at which it is live (`RecordDatum.WholeLifts.LocalCharts.reach_live_of_chart`), for the readers
cut by a central idempotent as well (`RecordDatum.WholeLifts.LocalCharts.reach_live_cut_of_chart`). Neither the
availability of the atoms nor a mate law of the readers enters.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace SymPlGH.Evaluation.Odd.Record.RecordDatum.WholeLifts.LocalCharts
open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}
  {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base} {Ch : W.LocalCharts rd}

/-- A scalar cuts the corner of a piece equally from both sides. -/
theorem scalar_passes_pieceCorner (hCh : Ch.Laws) (hW : W.Laws) {z : R.Reg → L.K} (hz : W.Scalar z)
    (a : Fin p) : ocut R z (pieceCorner laws rd a) = rcut laws z (pieceCorner laws rd a) := by
  have hP := hCh.obimod_chart a
  have hπ := hW.obimod_proj (Ch.ty a)
  have hp := hCh.chart_proj a
  have h : ocut R z (Ch.chart a) = rcut laws z (Ch.chart a) := by
    calc ocut R z (Ch.chart a) = ocut R z (ocomp laws (Ch.chart a) (W.proj (Ch.ty a))) := by rw [hp]
      _ = _ := by
        rw [← ocomp_ocut_right laws hz.1 _ _ hP.1 hP.2.1, hz.2,
          ocomp_rcut hz.1 _ _ hP.1 hπ, hp]
  rw [← hCh.chart_chart_adj, ocut_ocomp, h, rcut_ocomp hz.1 _ _ (obimod_oadj laws hP)]

/-- The right support of a chart at a piece is a scalar when the reader of the piece passes every strand. -/
theorem scalar_of_reader_passes (hW : W.Laws) (hr : ∀ i, R.OBimod laws (rd i))
    (a : Fin p) (hp : ∀ s, W.PassesMap s (rd a)) : W.Scalar (Ch.rightSupp a) := by
  obtain ⟨hc, he⟩ := capGram_eq (Ch := Ch) hW hr a
  have hbc := R.isCentral_smul ((W.dim (Ch.ty a) : L.K)) hc
  refine ⟨hc, fun s => ?_⟩
  have hpc := obimod_pieceCap hr a
  have hT := obimod_otensor (obimod_oid laws [R.dual (base a)]) (hr a)
  have pc : W.PassesMap s (pieceCap laws rd a) :=
    passes_ocomp hW (obimod_ocap laws _) hT (passes_ocap hW s _) (passes_otensor hW (obimod_oid laws _)
      (hr a) (passes_oid hW s _) (hp s))
  have hpass := passes_ocomp hW hpc (obimod_oadj laws hpc) pc (passes_oadj hW hpc pc)
  rw [he] at hpass
  have h := ocut_proj_eq_rcut_of_passes hW hbc s hpass
  rw [ocut_smul_left, rcut_smul_left] at h
  exact smul_right_injective _ (dim_ne_zero hW (Ch.ty a)) h

/-- The passed trace of a self-adjoint idempotent reader is its dimension times left multiplication by the right
support of the chart. -/
theorem passedTrace_rightSupp (hW : W.Laws) (hs : R.Snake) (hb : R.StandardBends)
    (a : Fin p) (hr : R.OBimod laws (rd a)) (hi : ocomp laws (rd a) (rd a) = rd a)
    (ha : oadj laws (rd a) = rd a) :
    R.passedTrace laws (rd a) = (W.dim (Ch.ty a) : L.K) • R.leftMul (Ch.rightSupp a) := by
  rw [passedTrace_eq_leftMul_gram laws hs hb hr hi ha]
  unfold rightSupp
  rw [leftMul_smul, smul_smul, mul_inv_cancel₀ (dim_ne_zero hW _), one_smul]
  rfl

end SymPlGH.Evaluation.Odd.Record.RecordDatum.WholeLifts.LocalCharts
end

noncomputable section
set_option autoImplicit false
namespace SymPlGH.Evaluation.Odd.Record.RecordDatum.WholeLifts.LocalCharts
open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}
  {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base} {Ch : W.LocalCharts rd}

/-- For a scalar idempotent `z`, the cut of the reader by `z` is a right cut by some scalar idempotent. -/
theorem scalar_transport_of_chart (hCh : Ch.Laws) (hW : W.Laws) (hs : R.Snake)
    (hb : R.StandardBends) (hR : W.ReaderLaws rd) (hr : ∀ i, R.OBimod laws (rd i))
    (a : Fin p) (hi : ocomp laws (rd a) (rd a) = rd a) (ha : oadj laws (rd a) = rd a)
    {z : R.Reg → L.K} (hz : W.Scalar z) (hzz : R.prod z z = z) :
    ∃ r, W.Scalar r ∧ R.prod r r = r ∧ rcut laws r (rd a) = ocut R z (rd a) := by
  let V : R.PieceReaders base := fun i => ocut R z (rd i)
  let D : W.LocalCharts V := ⟨Ch.ty, Ch.chart⟩
  have hv : ∀ i, R.OBimod laws (V i) := fun i => obimod_ocut hz.1 (hr i)
  have hvi : ocomp laws (V a) (V a) = V a := ocut_idem_of_idem (hr a) hi hz.1 hzz
  have hva : oadj laws (V a) = V a := by
    unfold V
    rw [oadj_ocut laws hz.1 _ (hr a).2.1, star_eq_of_centralIdem laws hz.1 hzz, ha]
  have hav : ocomp laws (rd a) (V a) = V a := by
    unfold V
    rw [ocomp_ocut_right laws hz.1 _ _ (hr a).1 (hr a).2.1, hi]
  have hpass : ∀ s, W.PassesMap s (V a) := by
    intro s
    have hh := passes_ocomp hW (obimod_ocut hz.1 (obimod_oid laws [base a])) (hr a)
      (passes_ocut_oid hW hz s _) (passes_reader hW hR s a)
    rw [← ocut_ocomp, ocomp_oid_left laws _ (hr a).1] at hh
    exact hh
  have hsc := scalar_of_reader_passes (Ch := D) hW hv a hpass
  have hm : otensor laws (V a) (mateLetter laws (base a) (V a)) =
      otensor laws (V a) (mateLetter laws (base a) (rd a)) := by
    rw [← pieceCorner_eq_otensor_mate hs hv a]
    unfold V
    rw [mixed_corners hs hr hz.1 a, rcut_ocut laws hz.1, ← scalar_passes_pieceCorner hCh hW hz,
      ocut_ocut laws, hzz, pieceCorner_eq_otensor_mate hs hr a, otensor_ocut_left laws hz.1]
  exact ⟨D.rightSupp a, hsc, right_cut_of_mixed hs hb (hr a) hi ha (hv a) hvi hva hav
    (scalar_rightSupp (Ch := Ch) hW hR hr a).1 (hCh.rightSupp_idem a) hsc.1
    (dim_ne_zero hW (Ch.ty a)) (passedTrace_rightSupp (Ch := Ch) hW hs hb a (hr a) hi ha)
    (passedTrace_rightSupp (Ch := D) hW hs hb a (hv a) hvi hva) hm⟩

/-- Every atom that cuts the reader of a piece nonzero is reached from the lawful chart. -/
theorem reach_live_of_chart (hCh : Ch.Laws) (hW : W.Laws) (hs : R.Snake)
    (hb : R.StandardBends) (hR : W.ReaderLaws rd) (hr : ∀ i, R.OBimod laws (rd i))
    (a : Fin p) (hi : ocomp laws (rd a) (rd a) = rd a) (ha : oadj laws (rd a) = rd a)
    (e : W.Atom) (hn : ocut R e.1 (rd a) ≠ 0) : W.reach rd a e ≠ none := by
  classical
  obtain ⟨r, hsc, hrr, heq⟩ := scalar_transport_of_chart hCh hW hs hb hR hr a hi ha e.2.1 e.2.2.2.1
  obtain ⟨S, hS⟩ := exists_sum_atomsBelow hsc (star_eq_of_centralIdem laws hsc.1 hrr) hrr
  by_contra hno
  apply hn
  calc ocut R e.1 (rd a) = rcut laws r (rd a) := heq.symm
    _ = rcut laws (∑ x ∈ S, x.1.1) (rd a) := by rw [← hS]
    _ = ∑ x ∈ S, rcut laws x.1.1 (rd a) := rcut_finsum_left _ _ _
    _ = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      have h : ocut R e.1 (rcut laws x.1.1 (rd a)) = rcut laws x.1.1 (rd a) := by
        rw [← rcut_ocut laws e.2.1.1, ← heq, rcut_rcut hsc.1 x.1.2.1.1, R.prod_comm_of_central hsc.1,
          x.2]
      rcases ocut_rcut_reader_cases hCh hW hs hR hr a e x.1.2.1 x.1.2.2.2.1 with h0 | h1
      · exact h.symm.trans h0
      · exact (reach_ne_none_of_eq (k := x.1) hn (h1.symm.trans h) hno).elim


/-- For readers cut by a central idempotent with lawful charts, every atom that cuts a reader nonzero is reached. -/
theorem reach_live_cut_of_chart {c : R.Reg → L.K} (hc : R.IsCentral c) (hcc : R.prod c c = c)
    (hW : W.Laws) (hs : R.Snake) (hb : R.StandardBends)
    (hr : ∀ i, R.OBimod laws (rd i)) (hi : ∀ i, ocomp laws (rd i) (rd i) = rd i)
    (ha : ∀ i, oadj laws (rd i) = rd i)
    {D : W.LocalCharts (cutReaders R c rd)} (hD : D.Laws) (hR : W.ReaderLaws (cutReaders R c rd)) :
    ∀ (a : Fin p) (e : W.Atom), ocut R e.1 (cutReaders R c rd a) ≠ 0 →
      W.reach (cutReaders R c rd) a e ≠ none := by
  intro a e hn
  exact reach_live_of_chart hD hW hs hb hR (fun i => obimod_ocut hc (hr i)) a
    (ocut_idem_of_idem (hr a) (hi a) hc hcc)
    (by change oadj laws (ocut R c (rd a)) = ocut R c (rd a)
        rw [oadj_ocut laws hc _ (hr a).2.1, star_eq_of_centralIdem laws hc hcc, ha]) e hn

end SymPlGH.Evaluation.Odd.Record.RecordDatum.WholeLifts.LocalCharts
