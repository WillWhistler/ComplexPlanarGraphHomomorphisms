module

public import SymPlGH.Paper.Section15StepsTransportCore
public import SymPlGH.Paper.Section15PiecesCentreUnit
public import SymPlGH.Paper.Section15StepsTransportString

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 15.74 ((T1) cuts go to cuts): the bijection along a string

For a string `T₁ = U` of pieces, with every reader that is live at a cut reaching a cut:

* `cut_transport_string_surjective`: every cut `k` at which `T₁` is live on the right is reached from exactly one cut
  `e`, `e T₁ = T₁ k`;
* `cutTransportString`: the rule `e ↦ ẽ` of `cut_transport_string` is a bijection from the cuts at which `T₁` is
  live on the left onto those at which it is live on the right, with `e T₁ = T₁ ẽ ≠ 0`;
* `cutTransportString_below_iff`: when `T₁` runs from a scalar projection `k₀` to a scalar projection `k`
  (`k₀ T₁ = T₁ k`), a live cut `e` lies below `k₀` exactly when `ẽ` lies below `k`; so the bijection carries the
  live cuts below `k₀` onto the live cuts below `k`.
* `closure_left_one_piece`: for one piece `Y` and a cut `e` at which it is live, the closure of an operator of the
  cut piece `e Y = Y ẽ` by the cups of the piece from the left is the trace of its matrix in the signed coordinates
  at `e`.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
  SymPlGH.Evaluation.Odd.Record.RecordDatum.WholeLifts
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}
  {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base}

/-- **(T1), every cut live on the right is reached along a string from exactly one cut** (Lemma 15.74). -/
theorem cut_transport_string_surjective (hW : W.Laws) (hrb : ∀ a, R.OBimod laws (rd a))
    (hreach : ∀ (a : Fin p) (e : W.Atom), ocut R e.1 (rd a) ≠ 0 → W.reach rd a e ≠ none)
    {U : List (Fin p)} {k : W.Atom} (hk : rcut laws k.1 (readerWord laws rd U) ≠ 0) :
    ∃! e : W.Atom, ocut R e.1 (readerWord laws rd U) = rcut laws k.1 (readerWord laws rd U) := by
  obtain ⟨e, he⟩ := exists_atom_ocut_ne_zero hW hk
  have hc : R.IsCentral e.1 := e.2.1.1
  have hlive : ocut R e.1 (readerWord laws rd U) ≠ 0 := fun h0 =>
    he (by rw [← rcut_ocut laws hc, h0, rcut_zero_right])
  obtain ⟨k', ⟨heq, hne⟩, -⟩ := cut_transport_string hrb hreach hlive
  have hkk : k' = k := by
    by_contra hne'
    have h0 : R.prod k'.1 k.1 = 0 := atom_prod_eq_zero_of_ne hne'
    apply he
    rw [← rcut_ocut laws hc, heq, rcut_rcut k'.2.1.1 k.2.1.1, h0, rcut_zero_left]
  subst hkk
  refine ⟨e, heq, fun e' he' => ?_⟩
  by_contra hee
  have h0 : R.prod e.1 e'.1 = 0 := atom_prod_eq_zero_of_ne (Ne.symm hee)
  have hid : R.prod e.1 e.1 = e.1 := e.2.2.2.1
  have e1 : ocut R e.1 (ocut R e'.1 (readerWord laws rd U)) = 0 := by
    rw [ocut_ocut laws, h0, ocut_zero_left]
  have e2 : ocut R e.1 (ocut R e'.1 (readerWord laws rd U)) = ocut R e.1 (readerWord laws rd U) := by
    rw [he', ← heq, ocut_ocut laws, hid]
  exact hne (heq ▸ (e2.symm.trans e1))

/-- **(T1), the bijection along a string** (Lemma 15.74): the rule `e ↦ ẽ`, `e T₁ = T₁ ẽ ≠ 0`, from the cuts at
which the string `T₁ = U` is live on the left onto the cuts at which it is live on the right. -/
def cutTransportString (hW : W.Laws) (hrb : ∀ a, R.OBimod laws (rd a))
    (hreach : ∀ (a : Fin p) (e : W.Atom), ocut R e.1 (rd a) ≠ 0 → W.reach rd a e ≠ none) (U : List (Fin p)) :
    {e : W.Atom // ocut R e.1 (readerWord laws rd U) ≠ 0} ≃
      {k : W.Atom // rcut laws k.1 (readerWord laws rd U) ≠ 0} where
  toFun e := ⟨(cut_transport_string hrb hreach e.2).exists.choose,
    (cut_transport_string hrb hreach e.2).exists.choose_spec.2⟩
  invFun k := ⟨(cut_transport_string_surjective hW hrb hreach k.2).exists.choose, by
    rw [(cut_transport_string_surjective hW hrb hreach k.2).exists.choose_spec]; exact k.2⟩
  left_inv e := by
    apply Subtype.ext
    have h1 := (cut_transport_string hrb hreach e.2).exists.choose_spec
    have hk : rcut laws (cut_transport_string hrb hreach e.2).exists.choose.1 (readerWord laws rd U) ≠ 0 := h1.2
    exact (cut_transport_string_surjective hW hrb hreach hk).unique
      (cut_transport_string_surjective hW hrb hreach hk).exists.choose_spec h1.1
  right_inv k := by
    apply Subtype.ext
    have h1 := (cut_transport_string_surjective hW hrb hreach k.2).exists.choose_spec
    have hl : ocut R (cut_transport_string_surjective hW hrb hreach k.2).exists.choose.1
        (readerWord laws rd U) ≠ 0 := by rw [h1]; exact k.2
    exact (cut_transport_string hrb hreach hl).unique
      (cut_transport_string hrb hreach hl).exists.choose_spec ⟨h1, k.2⟩

theorem cutTransportString_spec (hW : W.Laws) (hrb : ∀ a, R.OBimod laws (rd a))
    (hreach : ∀ (a : Fin p) (e : W.Atom), ocut R e.1 (rd a) ≠ 0 → W.reach rd a e ≠ none) (U : List (Fin p))
    (e : {e : W.Atom // ocut R e.1 (readerWord laws rd U) ≠ 0}) :
    ocut R e.1.1 (readerWord laws rd U) = rcut laws (cutTransportString hW hrb hreach U e).1.1 (readerWord laws rd U) ∧
      rcut laws (cutTransportString hW hrb hreach U e).1.1 (readerWord laws rd U) ≠ 0 :=
  (cut_transport_string hrb hreach e.2).exists.choose_spec

/-- **(T1) between two scalar projections** (Lemma 15.74): when the string `T₁ = U` runs from the scalar projection
`k₀` to the scalar projection `k` (`k₀ T₁ = T₁ k`), a cut `e` with `e T₁ = T₁ ẽ ≠ 0` lies below `k₀` exactly when `ẽ`
lies below `k`. -/
theorem cutTransport_below_iff {k₀ k : R.Reg → L.K} (hk₀ : W.Scalar k₀) (hk₀s : R.star k₀ = k₀)
    (hk₀k₀ : R.prod k₀ k₀ = k₀) (hk : W.Scalar k) (hks : R.star k = k) (hkk : R.prod k k = k)
    {U : List (Fin p)} (hU : ocut R k₀ (readerWord laws rd U) = rcut laws k (readerWord laws rd U))
    {e e' : W.Atom} (hee : ocut R e.1 (readerWord laws rd U) = rcut laws e'.1 (readerWord laws rd U))
    (hne : rcut laws e'.1 (readerWord laws rd U) ≠ 0) :
    R.prod k₀ e.1 = e.1 ↔ R.prod k e'.1 = e'.1 := by
  have hc : R.IsCentral e.1 := e.2.1.1
  have hc' : R.IsCentral e'.1 := e'.2.1.1
  have hck₀ : R.IsCentral k₀ := hk₀.1
  have hck : R.IsCentral k := hk.1
  constructor
  · intro h
    rcases Section15.atom_prod_eq_or hk hks hkk e'.2 with h' | h'
    · exact h'
    · exfalso
      apply hne
      have hcomm : R.prod e'.1 k = R.prod k e'.1 := prod_comm_of_central hc' k
      calc rcut laws e'.1 (readerWord laws rd U) = ocut R e.1 (readerWord laws rd U) := hee.symm
        _ = ocut R e.1 (ocut R k₀ (readerWord laws rd U)) := by
            rw [ocut_ocut laws, prod_comm_of_central hc k₀, h]
        _ = rcut laws k (ocut R e.1 (readerWord laws rd U)) := by rw [hU, rcut_ocut laws hc]
        _ = rcut laws k (rcut laws e'.1 (readerWord laws rd U)) := by rw [hee]
        _ = 0 := by rw [rcut_rcut hc' hck, hcomm, h', rcut_zero_left]
  · intro h
    rcases Section15.atom_prod_eq_or hk₀ hk₀s hk₀k₀ e.2 with h' | h'
    · exact h'
    · exfalso
      apply hne
      calc rcut laws e'.1 (readerWord laws rd U) = rcut laws (R.prod k e'.1) (readerWord laws rd U) := by rw [h]
        _ = rcut laws e'.1 (rcut laws k (readerWord laws rd U)) := by rw [rcut_rcut hck hc']
        _ = rcut laws e'.1 (ocut R k₀ (readerWord laws rd U)) := by rw [hU]
        _ = ocut R k₀ (rcut laws e'.1 (readerWord laws rd U)) := by rw [rcut_ocut laws hck₀]
        _ = ocut R k₀ (ocut R e.1 (readerWord laws rd U)) := by rw [hee]
        _ = 0 := by rw [ocut_ocut laws, h', ocut_zero_left]

section ClosureLeft

open SymPlGH.Evaluation.Odd.Overlap (sgn)

variable {V : VerShared R laws} {base' : Fin V.pieces → Fin R.letters} {rd' : R.PieceReaders base'}
  {Ch : W.LocalCharts rd'}

/-- **(T1), the closure of one piece from the left is the trace** (Lemma 15.74): for one piece `a`, a cut `e`
reaching `k` along it, signed coordinates `ρ` at `e` and an operator of the cut piece with the vector `x` at `e`,
the closure of `x` by the cups of the piece from the left (the counit of its algebra) is a vector at `e` of the
empty string, and its transport to `k` is read, in the coordinates carried from `e`, as the trace of the matrix of
`x` at `e`. -/
theorem closure_left_one_piece (hCh : Ch.Laws) (hW : W.Laws) (snake : R.Snake) (hR : W.ReaderLaws rd')
    (hrd : ∀ a, R.OBimod laws (rd' a)) (hri : ∀ a, ocomp laws (rd' a) (rd' a) = rd' a)
    (hra : ∀ a, oadj laws (rd' a) = rd' a) {a : Fin V.pieces} {e k : W.Atom} (hek : W.trm rd' e [a] = some k)
    {ρ : W.AtomReading Ch.ty V.spin V.parity e} (hρ : ρ.Laws)
    {x : R.OMap [] (W.wword (([] ++ [a] ++ []).map Ch.ty))} (hx : W.NeutralAt e (U := []) x) :
    W.NeutralAt e (U := []) (W.midTraceP Ch.ty [] [a] [] (ocut R e.1 (W.unitWord ([a].map Ch.ty))) x) ∧
    (carriedReading Ch [a] ρ k).op []
        (tpAlong Ch [a] (U := []) (W.midTraceP Ch.ty [] [a] [] (ocut R e.1 (W.unitWord ([a].map Ch.ty))) x)) () () =
      Matrix.trace (ρ.op ([] ++ [a] ++ []) x) := by
  obtain ⟨h1, h2⟩ := closure_left_partial_trace hCh hW snake hR hrd hri hra hek hρ hx
  refine ⟨h1, ?_⟩
  rw [h2]
  simp [VerShared.mptr, Matrix.trace, VerShared.idxParity, appendEquiv, sgn]

end ClosureLeft

end SymPlGH.Paper.Section15Steps
