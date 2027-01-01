module

public import SymPlGH.Evaluation.Odd.Record.OneSlotCharts
public import SymPlGH.Evaluation.Odd.Record.Member.MemberReach
public import SymPlGH.Evaluation.Odd.Record.DatumExpect
public import SymPlGH.Evaluation.Odd.Record.CentralIdem

@[expose] public section

attribute [local simp] Function.swap

/-!
# Transport of a minimal projection from one live chart, with the support on the original reader

Lemma 15.17 (the available support of the partial trace of `Θ k`; one live chart at a member; `h Y = Y k`; the action
corner).

Let `V = Θ k` with `Θ` a self-adjoint idempotent reader and `k` a central idempotent, `c` a central idempotent passing
`Θ`, and `e` a central idempotent below which no nonzero central idempotent kills `V`. If the cap weights of `V` and
`e V` are multiples `β L_k`, `μ L_k` and a chart at the member `e c` gives the right cut `e c Θ = Θ r` and the left
form `(e c Θ) k = h (e c Θ)`, then `e V = V` and `e (c Θ) = (c Θ) k` (`transport_from_one_live_chart`): the passed
traces force `r` to fix the live part and `β = μ`, equal traces of nested projections give `e V = V`
(`global_of_local_right_cut`), and the support test kills `e c - h e c`.
-/

noncomputable section
set_option autoImplicit false
namespace SymPlGH.Evaluation.Odd.Record.RecordDatum
open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {b : Fin R.letters} {V : R.OMap [b] [b]}

/-- The passed trace of a nonzero self-adjoint idempotent bimodule map is nonzero. -/
theorem passedTrace_ne_of_proj (hv : R.OBimod laws V)
    (hi : ocomp laws V V = V) (ha : oadj laws V = V) (hn : V ≠ 0) :
    R.passedTrace laws V ≠ 0 := by
  intro he
  apply hn
  apply eq_zero_of_trace_oadj_ocomp (laws := laws) hv.1
  rw [ha, hi, ← trace_passedTrace laws V, he, Matrix.trace_zero]

/-- The right cut of an idempotent bimodule map by a central idempotent is idempotent. -/
theorem rcut_idem_of_idem (hv : R.OBimod laws V)
    (hi : ocomp laws V V = V) {c : R.Reg → L.K} (hc : R.IsCentral c) (hcc : R.prod c c = c) :
    ocomp laws (rcut laws c V) (rcut laws c V) = rcut laws c V := by
  rw [← rcut_ocomp hc _ _ (obimod_rcut hc hv), ocomp_rcut hc _ _ hv.1 hv, hi, rcut_rcut hc hc, hcc]

/-- A central idempotent `e` fixes a self-adjoint idempotent `V` when it does so locally after a nonzero right cut by
`c`, given that the passed traces of `V` and of its cut by `e` are multiples of the same matrix. -/
theorem global_of_local_right_cut (hs : R.Snake) (hb : R.StandardBends)
    (hv : R.OBimod laws V) (hi : ocomp laws V V = V) (ha : oadj laws V = V)
    {e c : R.Reg → L.K} (he : R.IsCentral e) (hee : R.prod e e = e)
    (hc : R.IsCentral c) (hcc : R.prod c c = c)
    (ht : ocut R e V ≠ 0) (hx : rcut laws c V ≠ 0)
    {M : Matrix R.Reg R.Reg L.K} {β μ : L.K}
    (hg : R.passedTrace laws V = β • M) (hg' : R.passedTrace laws (ocut R e V) = μ • M)
    (hloc : ocut R e (rcut laws c V) ≠ 0 → ∃ r, R.IsCentral r ∧ R.prod r r = r ∧
      ocut R e (rcut laws c V) = rcut laws r (rcut laws c V)) :
    ocut R e V = V := by
  have htB := obimod_ocut he hv
  have htI := ocut_idem_of_idem hv hi he hee
  have htA : oadj laws (ocut R e V) = ocut R e V := by
    rw [oadj_ocut laws he _ hv.2.1, star_eq_of_centralIdem laws he hee, ha]
  have hxA : oadj laws (rcut laws c V) = rcut laws c V := by
    rw [oadj_rcut hc _ hv.2.2, star_eq_of_centralIdem laws hc hcc, ha]
  have hμ : μ ≠ 0 := by
    intro h
    exact passedTrace_ne_of_proj htB htI htA ht (by rw [hg', h, zero_smul])
  have hM : R.leftMul c * M ≠ 0 := by
    intro h
    apply passedTrace_ne_of_proj (obimod_rcut hc hv) (rcut_idem_of_idem hv hi hc hcc) hxA hx
    rw [passedTrace_right_cut hs hb hv hc, hg, Matrix.mul_smul, h, smul_zero]
  have heq : R.passedTrace laws (ocut R e (rcut laws c V)) = μ • (R.leftMul c * M) := by
    rw [← rcut_ocut laws he, passedTrace_right_cut hs hb htB hc, hg', Matrix.mul_smul]
  have hne : ocut R e (rcut laws c V) ≠ 0 := by
    intro h
    rw [h] at heq
    have h0 : atUnit (R.regAlgebra laws) (0 : R.OMap [b] [b]) = 0 := by ext p q; simp [atUnit]
    exact (smul_ne_zero hμ hM) (heq.symm.trans (by ext i j; simp [passedTrace, h0]))
  obtain ⟨r, hr, hrr, heq'⟩ := hloc hne
  rw [heq', passedTrace_right_cut hs hb (obimod_rcut hc hv) hr, passedTrace_right_cut hs hb hv hc,
    hg, Matrix.mul_smul, Matrix.mul_smul] at heq
  have hh := congrArg (fun N => R.leftMul r * N) heq
  rw [Matrix.mul_smul, Matrix.mul_smul, ← Matrix.mul_assoc, leftMul_mul_leftMul laws, hrr, heq] at hh
  have hfix := (smul_right_injective _ hμ) hh.symm
  rw [hfix] at heq
  have hbμ : β = μ := smul_left_injective _ hM heq
  symm
  refine equal_nested_idem hv htB hi htI ha htA ?_ ?_
  · rw [ocomp_ocut_right laws he _ _ hv.1 hv.2.1, hi]
  · rw [← trace_passedTrace laws V, ← trace_passedTrace laws (ocut R e V), hg, hg', hbμ]

end SymPlGH.Evaluation.Odd.Record.RecordDatum
end

noncomputable section
set_option autoImplicit false
namespace SymPlGH.Evaluation.Odd.Record.RecordDatum
open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {b : Fin R.letters} {Θ : R.OMap [b] [b]}

/-- Right cuts by two central elements commute. -/
theorem rcut_swap_letter {k c : R.Reg → L.K} (hk : R.IsCentral k) (hc : R.IsCentral c) :
    rcut laws k (rcut laws c Θ) = rcut laws c (rcut laws k Θ) := by
  rw [rcut_rcut hc hk, rcut_rcut hk hc, R.prod_comm_of_central hc]

/-- A minimal projection is transported from one live chart: under the support and trace hypotheses, the cut by `e`
fixes the right cut by `k`, and the cut by `e` after the cut by `c` is the right cut by `k`. -/
theorem transport_from_one_live_chart (hs : R.Snake) (hb : R.StandardBends)
    (hΘ : R.OBimod laws Θ) (hi : ocomp laws Θ Θ = Θ) (ha : oadj laws Θ = Θ)
    {e k c : R.Reg → L.K}
    (he : R.IsCentral e) (hee : R.prod e e = e) (hen : e ≠ 0)
    (hk : R.IsCentral k) (hkk : R.prod k k = k)
    (hc : R.IsCentral c) (hcc : R.prod c c = c)
    (hpass : ocut R c Θ = rcut laws c Θ)
    (hlive : rcut laws k (ocut R c Θ) ≠ 0)
    (hsupp : ∀ y, R.IsCentral y → R.prod y y = y → R.prod y e = y →
      ocut R y (rcut laws k Θ) = 0 → y = 0)
    {β μ : L.K} (hg : R.passedTrace laws (rcut laws k Θ) = β • R.leftMul k)
    (hg' : R.passedTrace laws (ocut R e (rcut laws k Θ)) = μ • R.leftMul k)
    (hchart : ocut R (R.prod e c) Θ ≠ 0 →
      (∃ r, R.IsCentral r ∧ R.prod r r = r ∧ rcut laws r Θ = ocut R (R.prod e c) Θ) ∧
      (∃ h, R.IsCentral h ∧ R.prod h h = h ∧
        rcut laws k (ocut R (R.prod e c) Θ) = ocut R h (ocut R (R.prod e c) Θ))) :
    ocut R e (rcut laws k Θ) = rcut laws k Θ ∧
    ocut R e (ocut R c Θ) = rcut laws k (ocut R c Θ) := by
  let V := rcut laws k Θ
  let d := R.prod e c
  have hd : R.IsCentralIdem d := prod_central_idem laws ⟨he, hee⟩ ⟨hc, hcc⟩
  have hde : R.prod d e = d := by
    unfold d
    rw [R.prod_assoc laws, R.prod_comm_of_central hc e, ← R.prod_assoc laws, hee]
  have hcv : rcut laws c V = rcut laws k (ocut R c Θ) := by
    rw [hpass, rcut_swap_letter hk hc]
  have hkey : ocut R e (rcut laws c V) = rcut laws k (ocut R d Θ) := by
    rw [hcv, rcut_ocut laws hc, ocut_ocut laws, ← rcut_ocut laws hd.1]
  have hdone : ocut R e V = V := by
    have hv := obimod_rcut hk hΘ
    have hva : oadj laws V = V := by
      unfold V
      rw [oadj_rcut hk _ hΘ.2.2, star_eq_of_centralIdem laws hk hkk, ha]
    refine global_of_local_right_cut hs hb hv (rcut_idem_of_idem hΘ hi hk hkk) hva he hee hc hcc
      (fun h => hen (hsupp e he hee hee h)) (by rwa [hcv]) hg hg' ?_
    intro hn
    have hn' : ocut R d Θ ≠ 0 := by
      intro hz
      apply hn
      rw [hkey, hz, rcut_zero_right]
    obtain ⟨r, hr, hrr, hrT⟩ := (hchart hn').1
    refine ⟨r, hr, hrr, ?_⟩
    rw [hkey, hcv, rcut_swap_letter hr hk, rcut_ocut laws hc, hrT, ocut_ocut laws]
    have hcd : R.prod c d = d := by
      unfold d
      rw [← R.prod_assoc laws, R.prod_comm_of_central hc e, R.prod_assoc laws, hcc]
    rw [hcd]
  have hfull : rcut laws k (ocut R d Θ) = rcut laws k (ocut R c Θ) := by
    rw [← hkey, ← rcut_ocut laws he, hdone, hcv]
  have hne : ocut R d Θ ≠ 0 := by
    intro hn
    apply hlive
    rw [← hfull, hn, rcut_zero_right]
  obtain ⟨h, hh, hhh, hT⟩ := (hchart hne).2
  have hhd : R.IsCentralIdem (R.prod h d) := prod_central_idem laws ⟨hh, hhh⟩ hd
  have hsub : R.prod (R.prod h d) d = R.prod h d := by rw [R.prod_assoc laws, hd.2]
  have hsub' : R.prod d (R.prod h d) = R.prod h d := by rw [R.prod_comm_of_central hd.1, hsub]
  have heq : d = R.prod h d := by
    apply sub_eq_zero.mp
    apply hsupp _ (R.isCentral_sub hd.1 hhd.1)
    · rw [R.prod_sub_left', R.prod_sub_right', R.prod_sub_right', hd.2, hsub, hsub', hhd.2, sub_self, sub_zero]
    · rw [R.prod_sub_left', hde, R.prod_assoc laws, hde]
    · rw [ocut_sub_left', ← rcut_ocut laws hd.1, ← ocut_ocut laws h d, ← rcut_ocut laws hd.1, hT,
        ocut_ocut laws h h, hhh, sub_self]
  refine ⟨hdone, ?_⟩
  rw [← hfull, hT, ocut_ocut laws h, ← heq, ocut_ocut laws e]

end SymPlGH.Evaluation.Odd.Record.RecordDatum
