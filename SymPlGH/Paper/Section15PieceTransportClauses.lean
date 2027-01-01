module

public import SymPlGH.Paper.Section15CutsUnderEnds
public import SymPlGH.Paper.Section15StepsTransportAlong
public import SymPlGH.Paper.Section15StepsInsertion

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 15.72 (Step 9: transport), its clauses

Let `Y` be a piece with the left end projection `sp'` and the right end projection `sp` (`PieceSupports`), and let
the realisable central projections lie in the algebra `𝒞` of the cuts.

* `scalar_of_gens`: the finite test of clause (CU): agreement on the lifts of generating types carried into by
  injective bimodule maps gives agreement on every type.
* `lemma_15_72_core`, in the whole lifts:
  (i) **from a left cut to a right cut**: for a cut `e ≤ sp'` there is a cut `ẽ ≤ sp` with `e Y = Y ẽ ≠ 0`;
  (ii) **the algebra of a cut piece**: the chart `ch` of the piece is a bimodule map carrying the product and the
  unit of the algebra of its whole type to those of the piece, `ch^* ch` is the projection of the whole type cut by
  the left end projection and `ch ch^*` the corner of the piece; and the closure of an operator of the cut piece,
  with the vector `x` at `e`, by the cups of the piece from the right is read at `e` as the trace of its matrix;
  (iii) every realisable central projection is the sum of the cuts below it, distinct cuts are orthogonal, and, with
  the field splitting the scalars, every element of `𝒞` is a scalar on each cut;
  (v) along a string running from a minimal realisable `k₀` to `k` every cut `e ≤ k₀` reaches a cut `ẽ ≤ k`, and
  (T2) holds from `e` to `ẽ`.

Paper: Lemma 15.72.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
  SymPlGH.Evaluation.Odd.Record.RecordDatum.WholeLifts
open SymPlGH.Paper.Section15 (PieceSupports)
open SymPlGH.Evaluation.Odd.Overlap (sgn)
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}
  {V : VerShared R laws} {base : Fin V.pieces → Fin R.letters} {rd : R.PieceReaders base}
  {Ch : W.LocalCharts rd}

/-- **Lemma 15.72, clauses (i), (ii), (iii) and the transport of (v), in the whole lifts.** -/
theorem lemma_15_72_core (hCh : Ch.Laws) (hW : W.Laws) (snake : R.Snake) (hb : R.StandardBends)
    (hR : W.ReaderLaws rd) (hrd : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hra : ∀ a, oadj laws (rd a) = rd a)
    {Av : (R.Reg → L.K) → Prop} (hAv : ∀ z, Av z → R.IsCentral z ∧ R.prod z z = z)
    (hmul : ∀ x y, Av x → Av y → Av (R.prod x y)) (hAvS : ∀ z, Av z → W.Scalar z)
    {Q' Q : Fin V.pieces → R.Reg → L.K} (hS : ∀ a, PieceSupports laws Av (rd a) (Q' a) (Q a)) :
    -- (i)
    (∀ (a : Fin V.pieces) (e : W.Atom), R.prod (Q' a) e.1 = e.1 →
      ∃ e' : W.Atom, R.prod (Q a) e'.1 = e'.1 ∧ ocut R e.1 (rd a) = rcut laws e'.1 (rd a) ∧
        rcut laws e'.1 (rd a) ≠ 0) ∧
    -- (ii)
    (∀ a : Fin V.pieces,
      (R.OBimod laws (Ch.chart a) ∧
      ocomp laws (Ch.chart a) (W.mul (Ch.ty a)) =
        ocomp laws (pieceMul laws (base a)) (otensor laws (Ch.chart a) (Ch.chart a)) ∧
      ocomp laws (Ch.chart a) (W.unit (Ch.ty a)) = pieceCup laws rd a ∧
      ocomp laws (oadj laws (Ch.chart a)) (Ch.chart a) = ocut R (Ch.leftSupp a) (W.proj (Ch.ty a)) ∧
      ocomp laws (Ch.chart a) (oadj laws (Ch.chart a)) = pieceCorner laws rd a) ∧
      ∀ (e : W.Atom) {ρ : W.AtomReading Ch.ty V.spin V.parity e} (_hρ : ρ.Laws)
        {x : R.OMap [] (W.wword (([] ++ [a] ++ []).map Ch.ty))} (_hx : W.NeutralAt e (U := []) x),
        W.NeutralAt e (U := []) (W.midTraceP Ch.ty [] [a] [] (ocut R e.1 (W.unitWord ([a].map Ch.ty))) x) ∧
        ρ.op ([] ++ []) (W.midTraceP Ch.ty [] [a] [] (ocut R e.1 (W.unitWord ([a].map Ch.ty))) x) () () =
          Matrix.trace (ρ.op ([] ++ [a] ++ []) x)) ∧
    -- (iii)
    (∀ k, Av k → ∃ S : Finset {e : W.Atom // R.prod e.1 k = e.1}, k = ∑ e ∈ S, e.1.1) ∧
    (∀ e e' : W.Atom, e ≠ e' → R.prod e.1 e'.1 = 0) ∧
    (W.Split → ∀ (e : W.Atom) (z : R.Reg → L.K), W.Scalar z → ∃ c : L.K, R.prod e.1 z = c • e.1) ∧
    -- (v), (T1) and (T2) from every cut below `k₀`
    (∀ {k₀ k : R.Reg → L.K}, R.MinimalAvail Av k₀ → ∀ {U : List (Fin V.pieces)}, PieceStringRuns laws Av rd k₀ U k →
      ∀ e : W.Atom, R.prod k₀ e.1 = e.1 → ∃ e' : W.Atom, R.prod k e'.1 = e'.1 ∧
        ocut R e.1 (readerWord laws rd U) = rcut laws e'.1 (readerWord laws rd U) ∧
        rcut laws e'.1 (readerWord laws rd U) ≠ 0 ∧ TransportAlong Ch U e e') := by
  have hreach : ∀ (a : Fin V.pieces) (e : W.Atom), ocut R e.1 (rd a) ≠ 0 → W.reach rd a e ≠ none :=
    fun a e hn => LocalCharts.reach_live_of_chart hCh hW snake hb hR hrd a (hri a) (hra a) e hn
  refine ⟨fun a e he => ?_, fun a => ⟨?_, fun e {ρ} hρ {x} hx => ?_⟩, fun k hk => ?_,
    fun e e' h => atom_prod_eq_zero_of_ne h, fun hsp e z hz => hsp z hz e, fun {k₀ k} hk₀ {U} hU e he => ?_⟩
  · -- (i)
    have hl : ocut R e.1 (rd a) ≠ 0 :=
      fun h0 => e.2.2.2.2.1 ((hS a).left_faithful e.1 e.2.1.1 e.2.2.2.1
        (by rw [R.prod_comm_of_central e.2.1.1]; exact he) h0)
    obtain ⟨e', he'⟩ := Option.ne_none_iff_exists'.mp (hreach a e hl)
    obtain ⟨-, heq⟩ := W.reach_some he'
    have hne : rcut laws e'.1 (rd a) ≠ 0 := heq ▸ hl
    refine ⟨e', ?_, heq, hne⟩
    obtain ⟨hQc, hQQ⟩ := hAv (Q a) (hS a).right_avail
    rcases Section15.atom_prod_eq_or (hAvS _ (hS a).right_avail) (star_eq_of_centralIdem laws hQc hQQ) hQQ e'.2
      with h | h
    · exact h
    · exfalso
      apply hne
      rw [← (hS a).right_fix, rcut_rcut hQc e'.2.1.1, h, rcut_zero_left]
  · -- (ii), the chart
    obtain ⟨h1, h2, h3, h4, h5, -⟩ := LocalCharts.chart_laws hCh a
    exact ⟨h1, h2, h3, h4, h5⟩
  · -- (ii), the closure from the right
    have hu := neutralAt_cutUnit hW e ([a].map Ch.ty)
    have hz := neutralAt_midTraceP hW Ch.ty [] [a] [] hu hx
    refine ⟨hz, ?_⟩
    have h1 := AtomReading.op_midTraceP hW hρ [] [a] [] hu hx
    have hone : ρ.op [a] (ocut R e.1 (W.unitWord ([a].map Ch.ty))) = 1 := by
      show opOf [a] (ρ.omega [] [a] (cplx (ocut R e.1 (W.unitWord ([a].map Ch.ty))))) = 1
      rw [AtomReading.omega_unitWord hW hρ [a], ← VerShared.opCoords_one V [a], VerShared.opCoords_eq_opCoordsOf,
        opOf_opCoordsOf]
    have hmid : VerificationData.midOp (V := V) [] [] [a] 1 = 1 := by
      ext i j
      simp [VerificationData.midOp, Matrix.one_apply]
    refine (congrFun (congrFun h1 ()) ()).trans ?_
    erw [hone]
    rw [hmid, one_mul]
    simp [VerShared.mptr, Matrix.trace, VerShared.idxParity, appendEquiv, sgn]
  · -- (iii)
    obtain ⟨hkc, hkk⟩ := hAv k hk
    exact exists_sum_atomsBelow (hAvS k hk) (star_eq_of_centralIdem laws hkc hkk) hkk
  · -- (v)
    obtain ⟨e', ht, he'⟩ := trm_of_runsFrom hAv hmul hAvS hS hreach U k₀ hk₀ hU e he
    have heq := W.trm_some rd e U e' ht
    have hne := ocut_readerWord_ne_zero_of_trm hCh hW snake hR hrd hri hra e U e' ht
    exact ⟨e', he', heq, heq ▸ hne, transport_along_string_core hCh hW snake hR hrd hri hra ht⟩

/-- A central element agreeing on the ranges of the generating types agrees on the range projection of every word of
generating types (balance). -/
theorem projWord_ocut_eq_rcut_of_gens (hW : W.Laws) {Gen : W.T → Prop} {z : R.Reg → L.K} (hz : R.IsCentral z)
    (hgen : ∀ t, Gen t → ocut R z (W.proj t) = rcut laws z (W.proj t)) :
    ∀ U : List W.T, (∀ s ∈ U, Gen s) → ocut R z (W.projWord U) = rcut laws z (W.projWord U)
  | [], _ => (rcut_oid_nil hz).symm
  | t :: U, hU => by
    show ocut R z (ocast R _ _ (otensor laws (W.proj t) (W.projWord U))) =
      rcut laws z (ocast R _ _ (otensor laws (W.proj t) (W.projWord U)))
    rw [ocut_ocast, rcut_ocast, ← otensor_ocut_left laws hz, hgen t (hU t List.mem_cons_self),
      otensor_rcut_left laws hz _ _ (W.leftLinear_projWord hW U),
      projWord_ocut_eq_rcut_of_gens hW hz hgen U (fun s hs => hU s (List.mem_cons_of_mem t hs)), otensor_rcut_right]

/-- **The finite test of clause (CU)** (Lemma 15.72(iii)): a central element whose two actions agree on the lifts of
the generating types lies in `𝒞` as soon as every type is carried into a word of generating types by an injective
bimodule map `f` (`f^* P_U f = P_t`): the two actions are moved across the balanced factors of the word. -/
theorem scalar_of_gens (hW : W.Laws) {Gen : W.T → Prop} {z : R.Reg → L.K} (hz : R.IsCentral z)
    (hgen : ∀ t, Gen t → ocut R z (W.proj t) = rcut laws z (W.proj t))
    (hemb : ∀ t, ∃ U : List W.T, (∀ s ∈ U, Gen s) ∧ ∃ f : R.OMap (W.word t) (W.wword U), R.OBimod laws f ∧
      ocomp laws (oadj laws f) (ocomp laws (W.projWord U) f) = W.proj t) : W.Scalar z := by
  refine ⟨hz, fun t => ?_⟩
  obtain ⟨U, hU, f, hf, hff⟩ := hemb t
  have hP := projWord_ocut_eq_rcut_of_gens hW hz hgen U hU
  have hfa := obimod_oadj laws hf
  have hPf : R.OBimod laws (ocomp laws (W.projWord U) f) := obimod_ocomp (W.obimod_projWord hW U) hf
  rw [← hff, ← ocomp_ocut_right laws hz _ _ hfa.1 hfa.2.1, ocut_ocomp, hP, ← rcut_ocomp hz _ f hf,
    ocomp_rcut hz _ _ hfa.1 hPf]

end SymPlGH.Paper.Section15Steps

