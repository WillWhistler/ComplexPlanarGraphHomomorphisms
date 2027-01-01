module

public import SymPlGH.Paper.Section15StepsTransportCore
public import SymPlGH.Paper.Section15StepsTransportString
public import SymPlGH.Paper.Section15PieceTransport
public import SymPlGH.Paper.Section15PiecesCentreUnit
public import SymPlGH.Evaluation.Odd.Record.ReaderLiveness
public import SymPlGH.Evaluation.Odd.Record.LocalChartReach

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 15.74 ((T1) cuts go to cuts) for every cut below a minimal realisable projection

The pieces carry their two end projections among the realisable central projections (`PieceSupports`:
realisable, fixing the piece at that end, and no nonzero central idempotent below them kills the piece there),
and the realisable central projections lie in the algebra `𝒞` of the cuts (they are scalars of the lifts). A
string `T₁ = U` of pieces *runs from* a minimal realisable projection `k₀` to `k` (`PieceStringRuns`) when, letter by
letter, `k_{i-1} Y_i = Y_i k_i ≠ 0` with `k_i` minimal realisable and `k_n = k`.

* `cut_live_of_le_minimal`, `cut_reach_of_le_minimal`: for one piece `Y` with `k₀ Y = Y k₁ ≠ 0`, every cut
  `e ≤ k₀` cuts `Y` to a nonzero map and reaches a cut `ẽ ≤ k₁`, `e Y = Y ẽ`; every cut `ẽ ≤ k₁` is reached
  from a cut `e ≤ k₀` (`cut_reached_of_le_minimal`).
* `lemma_15_74`: **(T1)**. For every cut `e ≤ k₀` there is exactly one cut `ẽ ≤ k` with `e T₁ = T₁ ẽ ≠ 0`;
  `e ↦ ẽ` is a bijection from the cuts below `k₀` onto the cuts below `k`; and for one piece `Y` and a cut `e`
  below its left end projection, the closure of an operator of the cut piece `e Y = Y ẽ` by the cups of the
  piece from the left is read as the trace of its matrix in the signed coordinates at `e`.

The atom reached through a piece from a live cut comes from the lawful charts (`LocalCharts.reach_live_of_chart`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
  SymPlGH.Evaluation.Odd.Record.RecordDatum.WholeLifts
open SymPlGH.Paper.Section15 (PieceSupports le_left_support le_right_support)
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}
  {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base}

variable (laws) in
/-- **A string of pieces runs from `k₀` to `k`** through minimal realisable projections: letter by letter
`k_{i-1} Y_i = Y_i k_i ≠ 0` with `k_i` minimal realisable, ending at `k`. -/
def PieceStringRuns (Av : (R.Reg → L.K) → Prop) (rd : R.PieceReaders base) :
    (R.Reg → L.K) → List (Fin p) → (R.Reg → L.K) → Prop
  | k₀, [], k => k₀ = k
  | k₀, a :: U, k => ∃ k₁, R.MinimalAvail Av k₁ ∧ ocut R k₀ (rd a) = rcut laws k₁ (rd a) ∧
      rcut laws k₁ (rd a) ≠ 0 ∧ PieceStringRuns Av rd k₁ U k

section OnePiece

variable {Av : (R.Reg → L.K) → Prop} (hAv : ∀ z, Av z → R.IsCentral z ∧ R.prod z z = z)
  (hmul : ∀ x y, Av x → Av y → Av (R.prod x y)) (hAvS : ∀ z, Av z → W.Scalar z)
  {Q' Q : Fin p → R.Reg → L.K} (hS : ∀ a, PieceSupports laws Av (rd a) (Q' a) (Q a))

include hAv hmul hS in
/-- **A cut below a minimal projection live at the left of a piece cuts the piece to a nonzero map.** -/
theorem cut_live_of_le_minimal {a : Fin p} {k₀ : R.Reg → L.K} (hk₀ : R.MinimalAvail Av k₀)
    (hlive : ocut R k₀ (rd a) ≠ 0) (e : W.Atom) (he : R.prod k₀ e.1 = e.1) : ocut R e.1 (rd a) ≠ 0 := by
  have hk₀Q := le_left_support hAv hmul (hS a) hk₀ hlive
  obtain ⟨hk₀c, -⟩ := hAv k₀ hk₀.1
  have heQ : R.prod e.1 (Q' a) = e.1 := by
    rw [R.prod_comm_of_central hk₀c e.1] at he
    calc R.prod e.1 (Q' a) = R.prod (R.prod e.1 k₀) (Q' a) := by rw [he]
      _ = R.prod e.1 (R.prod k₀ (Q' a)) := R.prod_assoc laws _ _ _
      _ = e.1 := by rw [hk₀Q, he]
  exact fun h0 => e.2.2.2.2.1 ((hS a).left_faithful e.1 e.2.1.1 e.2.2.2.1 heQ h0)

include hAv hmul hAvS hS in
/-- **A cut below `k₀` reaches a cut below `k₁` through a piece with `k₀ Y = Y k₁ ≠ 0`.** -/
theorem cut_reach_of_le_minimal (hreach : ∀ (a : Fin p) (e : W.Atom), ocut R e.1 (rd a) ≠ 0 →
      W.reach rd a e ≠ none)
    {a : Fin p} {k₀ k₁ : R.Reg → L.K} (hk₀ : R.MinimalAvail Av k₀) (hk₁ : R.MinimalAvail Av k₁)
    (hY : ocut R k₀ (rd a) = rcut laws k₁ (rd a)) (hne : rcut laws k₁ (rd a) ≠ 0) (e : W.Atom)
    (he : R.prod k₀ e.1 = e.1) : ∃ e' : W.Atom, W.reach rd a e = some e' ∧ R.prod k₁ e'.1 = e'.1 := by
  have hlive := cut_live_of_le_minimal hAv hmul hS hk₀ (hY ▸ hne) e he
  obtain ⟨e', he'⟩ := Option.ne_none_iff_exists'.mp (hreach a e hlive)
  obtain ⟨hl, heq⟩ := W.reach_some he'
  refine ⟨e', he', ?_⟩
  obtain ⟨hk₁c, hk₁k₁⟩ := hAv k₁ hk₁.1
  rcases Section15.atom_prod_eq_or (hAvS k₁ hk₁.1) (star_eq_of_centralIdem laws hk₁c hk₁k₁) hk₁k₁ e'.2 with h | h
  · exact h
  · exfalso
    apply hl
    calc ocut R e.1 (rd a) = ocut R e.1 (ocut R k₀ (rd a)) := by
          rw [ocut_ocut laws, R.prod_comm_of_central e.2.1.1, he]
      _ = rcut laws k₁ (ocut R e.1 (rd a)) := by rw [hY, rcut_ocut laws e.2.1.1]
      _ = rcut laws k₁ (rcut laws e'.1 (rd a)) := by rw [heq]
      _ = 0 := by rw [rcut_rcut e'.2.1.1 hk₁c, R.prod_comm_of_central e'.2.1.1, h, rcut_zero_left]

include hAv hmul hAvS hS in
/-- **Every cut below `k₁` is reached from a cut below `k₀`** through a piece with `k₀ Y = Y k₁ ≠ 0`. -/
theorem cut_reached_of_le_minimal (hW : W.Laws) (hreach : ∀ (a : Fin p) (e : W.Atom), ocut R e.1 (rd a) ≠ 0 →
      W.reach rd a e ≠ none)
    {a : Fin p} {k₀ k₁ : R.Reg → L.K} (hk₀ : R.MinimalAvail Av k₀) (hk₁ : R.MinimalAvail Av k₁)
    (hY : ocut R k₀ (rd a) = rcut laws k₁ (rd a)) (hne : rcut laws k₁ (rd a) ≠ 0) (e' : W.Atom)
    (he' : R.prod k₁ e'.1 = e'.1) : ∃ e : W.Atom, R.prod k₀ e.1 = e.1 ∧ W.reach rd a e = some e' := by
  have hk₁Q := le_right_support hAv hmul (hS a) hk₁ hne
  obtain ⟨hk₁c, -⟩ := hAv k₁ hk₁.1
  obtain ⟨hk₀c, hk₀k₀⟩ := hAv k₀ hk₀.1
  have he'Q : R.prod e'.1 (Q a) = e'.1 := by
    rw [R.prod_comm_of_central hk₁c e'.1] at he'
    calc R.prod e'.1 (Q a) = R.prod (R.prod e'.1 k₁) (Q a) := by rw [he']
      _ = R.prod e'.1 (R.prod k₁ (Q a)) := R.prod_assoc laws _ _ _
      _ = e'.1 := by rw [hk₁Q, he']
  have hr : rcut laws e'.1 (rd a) ≠ 0 :=
    fun h0 => e'.2.2.2.2.1 ((hS a).right_faithful e'.1 e'.2.1.1 e'.2.2.2.1 he'Q h0)
  obtain ⟨e, heq, -⟩ := cut_transport_piece_surjective hW hreach hr
  have hl : ocut R e.1 (rd a) ≠ 0 := heq ▸ hr
  obtain ⟨e'', he''⟩ := Option.ne_none_iff_exists'.mp (hreach a e hl)
  have hee : e' = e'' := reach_target_unique he'' heq
  subst hee
  refine ⟨e, ?_, he''⟩
  rcases Section15.atom_prod_eq_or (hAvS k₀ hk₀.1) (star_eq_of_centralIdem laws hk₀c hk₀k₀) hk₀k₀ e.2 with h | h
  · exact h
  · exfalso
    apply hl
    calc ocut R e.1 (rd a) = rcut laws e'.1 (rcut laws k₁ (rd a)) := by
          rw [heq, rcut_rcut hk₁c e'.2.1.1, he']
      _ = ocut R k₀ (ocut R e.1 (rd a)) := by rw [← hY, rcut_ocut laws hk₀c, ← heq]
      _ = 0 := by rw [ocut_ocut laws, h, ocut_zero_left]

end OnePiece

section Strings

variable {Av : (R.Reg → L.K) → Prop} (hAv : ∀ z, Av z → R.IsCentral z ∧ R.prod z z = z)
  (hmul : ∀ x y, Av x → Av y → Av (R.prod x y)) (hAvS : ∀ z, Av z → W.Scalar z)
  {Q' Q : Fin p → R.Reg → L.K} (hS : ∀ a, PieceSupports laws Av (rd a) (Q' a) (Q a))
  (hW : W.Laws) (hreach : ∀ (a : Fin p) (e : W.Atom), ocut R e.1 (rd a) ≠ 0 → W.reach rd a e ≠ none)

include hAv hmul hAvS hS hreach in
/-- **Along a string from `k₀` to `k` every cut below `k₀` reaches a cut below `k`.** -/
theorem trm_of_runsFrom {k : R.Reg → L.K} :
    ∀ (U : List (Fin p)) (k₀ : R.Reg → L.K), R.MinimalAvail Av k₀ → PieceStringRuns laws Av rd k₀ U k →
      ∀ e : W.Atom, R.prod k₀ e.1 = e.1 → ∃ e' : W.Atom, W.trm rd e U = some e' ∧ R.prod k e'.1 = e'.1
  | [], k₀, _, hU, e, he => ⟨e, rfl, by rw [← show k₀ = k from hU]; exact he⟩
  | a :: U, k₀, hk₀, hU, e, he => by
    obtain ⟨k₁, hk₁, hY, hne, hU'⟩ := hU
    obtain ⟨e₁, hr, he₁⟩ := cut_reach_of_le_minimal hAv hmul hAvS hS hreach hk₀ hk₁ hY hne e he
    obtain ⟨e', ht, he'⟩ := trm_of_runsFrom U k₁ hk₁ hU' e₁ he₁
    exact ⟨e', by rw [trm_cons, hr, Option.bind_some, ht], he'⟩

include hAv hmul hAvS hS hW hreach in
/-- **Along a string from `k₀` to `k` every cut below `k` is reached from a cut below `k₀`.** -/
theorem trm_reached_of_runsFrom {k : R.Reg → L.K} :
    ∀ (U : List (Fin p)) (k₀ : R.Reg → L.K), R.MinimalAvail Av k₀ → PieceStringRuns laws Av rd k₀ U k →
      ∀ e' : W.Atom, R.prod k e'.1 = e'.1 → ∃ e : W.Atom, R.prod k₀ e.1 = e.1 ∧ W.trm rd e U = some e'
  | [], k₀, _, hU, e', he' => ⟨e', by rw [show k₀ = k from hU]; exact he', rfl⟩
  | a :: U, k₀, hk₀, hU, e', he' => by
    obtain ⟨k₁, hk₁, hY, hne, hU'⟩ := hU
    obtain ⟨e₁, he₁, ht⟩ := trm_reached_of_runsFrom U k₁ hk₁ hU' e' he'
    obtain ⟨e, he, hr⟩ := cut_reached_of_le_minimal hAv hmul hAvS hS hW hreach hk₀ hk₁ hY hne e₁ he₁
    exact ⟨e, he, by rw [trm_cons, hr, Option.bind_some, ht]⟩

end Strings

section Printed

open SymPlGH.Evaluation.Odd.Overlap (sgn)

variable {V : VerShared R laws} {base' : Fin V.pieces → Fin R.letters} {rd' : R.PieceReaders base'}
  {Ch : W.LocalCharts rd'}

/-- **Lemma 15.74 ((T1) cuts go to cuts).** Let the pieces carry their two end projections `Q' a`, `Q a` among
the realisable central projections `Av` (closed under products, lying in the algebra `𝒞` of the cuts), let `k₀`
be minimal realisable and let the string `T₁ = U` run from `k₀` to `k`. Then for every cut `e ≤ k₀` there is
exactly one cut `ẽ ≤ k` with `e T₁ = T₁ ẽ ≠ 0`; `e ↦ ẽ` is a bijection from the cuts below `k₀` onto the cuts
below `k`; and for one piece `a` and a cut `e` below its left end projection there is a cut `ẽ` with
`e Y = Y ẽ ≠ 0`, and the closure of an operator of the cut piece, with the vector `x` at `e`, by the cups of the
piece from the left is a vector at `e` of the empty string whose transport to `ẽ` is read, in the coordinates
carried from `e`, as the trace of the matrix of `x` in the signed coordinates `ρ` at `e`. -/
theorem lemma_15_74_core (hCh : Ch.Laws) (hW : W.Laws) (snake : R.Snake) (hb : R.StandardBends)
    (hR : W.ReaderLaws rd') (hrd : ∀ a, R.OBimod laws (rd' a)) (hri : ∀ a, ocomp laws (rd' a) (rd' a) = rd' a)
    (hra : ∀ a, oadj laws (rd' a) = rd' a)
    {Av : (R.Reg → L.K) → Prop} (hAv : ∀ z, Av z → R.IsCentral z ∧ R.prod z z = z)
    (hmul : ∀ x y, Av x → Av y → Av (R.prod x y)) (hAvS : ∀ z, Av z → W.Scalar z)
    {Q' Q : Fin V.pieces → R.Reg → L.K} (hS : ∀ a, PieceSupports laws Av (rd' a) (Q' a) (Q a))
    {k₀ k : R.Reg → L.K} (hk₀ : R.MinimalAvail Av k₀) {U : List (Fin V.pieces)}
    (hU : PieceStringRuns laws Av rd' k₀ U k) :
    (∀ e : W.Atom, R.prod k₀ e.1 = e.1 →
      ∃! e' : W.Atom, R.prod k e'.1 = e'.1 ∧
        ocut R e.1 (readerWord laws rd' U) = rcut laws e'.1 (readerWord laws rd' U) ∧
        rcut laws e'.1 (readerWord laws rd' U) ≠ 0) ∧
    (∃ φ : {e : W.Atom // R.prod k₀ e.1 = e.1} ≃ {e' : W.Atom // R.prod k e'.1 = e'.1},
      ∀ e, ocut R e.1.1 (readerWord laws rd' U) = rcut laws (φ e).1.1 (readerWord laws rd' U) ∧
        rcut laws (φ e).1.1 (readerWord laws rd' U) ≠ 0) ∧
    ∀ (a : Fin V.pieces) (e : W.Atom), R.prod (Q' a) e.1 = e.1 →
      ∃ e' : W.Atom, ocut R e.1 (rd' a) = rcut laws e'.1 (rd' a) ∧ rcut laws e'.1 (rd' a) ≠ 0 ∧
        ∀ {ρ : W.AtomReading Ch.ty V.spin V.parity e} (_hρ : ρ.Laws)
          {x : R.OMap [] (W.wword (([] ++ [a] ++ []).map Ch.ty))} (_hx : W.NeutralAt e (U := []) x),
          W.NeutralAt e (U := []) (W.midTraceP Ch.ty [] [a] [] (ocut R e.1 (W.unitWord ([a].map Ch.ty))) x) ∧
          (carriedReading Ch [a] ρ e').op []
              (tpAlong Ch [a] (U := [])
                (W.midTraceP Ch.ty [] [a] [] (ocut R e.1 (W.unitWord ([a].map Ch.ty))) x)) () () =
            Matrix.trace (ρ.op ([] ++ [a] ++ []) x) := by
  have hreach : ∀ (a : Fin V.pieces) (e : W.Atom), ocut R e.1 (rd' a) ≠ 0 → W.reach rd' a e ≠ none :=
    fun a e hn => LocalCharts.reach_live_of_chart hCh hW snake hb hR hrd a (hri a) (hra a) e hn
  -- the cuts below `k₀` and the cuts they reach
  have hex : ∀ e : W.Atom, R.prod k₀ e.1 = e.1 →
      ∃! e' : W.Atom, R.prod k e'.1 = e'.1 ∧
        ocut R e.1 (readerWord laws rd' U) = rcut laws e'.1 (readerWord laws rd' U) ∧
        rcut laws e'.1 (readerWord laws rd' U) ≠ 0 := by
    intro e he
    obtain ⟨e', ht, he'⟩ := trm_of_runsFrom hAv hmul hAvS hS hreach U k₀ hk₀ hU e he
    have heq := W.trm_some rd' e U e' ht
    have hne := ocut_readerWord_ne_zero_of_trm hCh hW snake hR hrd hri hra e U e' ht
    refine ⟨e', ⟨he', heq, heq ▸ hne⟩, fun e'' ⟨_, heq'', hne''⟩ => ?_⟩
    exact eq_of_rcut_eq hne'' (heq''.symm.trans heq)
  refine ⟨hex, ?_, ?_⟩
  · let f : {e : W.Atom // R.prod k₀ e.1 = e.1} → {e' : W.Atom // R.prod k e'.1 = e'.1} :=
      fun e => ⟨(hex e.1 e.2).exists.choose, (hex e.1 e.2).exists.choose_spec.1⟩
    have hf : ∀ e, ocut R e.1.1 (readerWord laws rd' U) = rcut laws (f e).1.1 (readerWord laws rd' U) ∧
        rcut laws (f e).1.1 (readerWord laws rd' U) ≠ 0 := fun e => (hex e.1 e.2).exists.choose_spec.2
    have hbij : Function.Bijective f := by
      refine ⟨fun e₁ e₂ h12 => ?_, fun e' => ?_⟩
      · have h1 := hf e₁
        have h2 := hf e₂
        rw [h12] at h1
        exact Subtype.ext (eq_of_ocut_eq (h1.1 ▸ h1.2) (h1.1.trans h2.1.symm))
      · obtain ⟨e, he, ht⟩ := trm_reached_of_runsFrom hAv hmul hAvS hS hW hreach U k₀ hk₀ hU e'.1 e'.2
        have heq := W.trm_some rd' e U e'.1 ht
        have hne := ocut_readerWord_ne_zero_of_trm hCh hW snake hR hrd hri hra e U e'.1 ht
        refine ⟨⟨e, he⟩, Subtype.ext ?_⟩
        exact (hex e he).unique (hex e he).exists.choose_spec ⟨e'.2, heq, heq ▸ hne⟩
    exact ⟨Equiv.ofBijective f hbij, hf⟩
  · intro a e he
    have hl : ocut R e.1 (rd' a) ≠ 0 :=
      fun h0 => e.2.2.2.2.1 ((hS a).left_faithful e.1 e.2.1.1 e.2.2.2.1
        (by rw [R.prod_comm_of_central e.2.1.1]; exact he) h0)
    obtain ⟨e', he'⟩ := Option.ne_none_iff_exists'.mp (hreach a e hl)
    obtain ⟨-, heq⟩ := W.reach_some he'
    have hek : W.trm rd' e [a] = some e' := by rw [trm_cons, he', Option.bind_some, trm_nil]
    refine ⟨e', heq, heq ▸ hl, fun {ρ} hρ {x} hx => ?_⟩
    obtain ⟨h1, h2⟩ := closure_left_partial_trace hCh hW snake hR hrd hri hra hek hρ hx
    refine ⟨h1, ?_⟩
    rw [h2]
    simp [VerShared.mptr, Matrix.trace, VerShared.idxParity, appendEquiv, sgn]

end Printed

end SymPlGH.Paper.Section15Steps
