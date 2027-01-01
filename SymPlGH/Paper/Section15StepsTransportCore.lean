module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeTransport
public import SymPlGH.Evaluation.Odd.Record.PathMul
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLiftsFinite
public import SymPlGH.Evaluation.Odd.Record.Member.MemberReach
public import SymPlGH.Evaluation.Odd.Record.ComponentTransport
public import SymPlGH.Evaluation.Odd.Record.PhaseActionWhole
public import SymPlGH.Evaluation.Odd.Record.PhaseActionAtoms
public import SymPlGH.Evaluation.Odd.Record.Instances.TrivialVacua
public import SymPlGH.Evaluation.Odd.Record.LetterAtoms
public import SymPlGH.Evaluation.Odd.Record.Support.SupportProjections

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemmas 15.71 to 15.73, the generic core in the whole lifts: charts and the passage through a piece

* `LocalCharts.chart_laws`: what the laws of the chart `ch` of a piece say (Lemma 15.71, (15.chartgram);
  Lemma 15.72, (15.chartonto)).
* `piecePassage_unitary`: (T0) of Lemma 15.73: the passage of the lifts through a piece is a unitary
  bimodule map between the two cut products, commuting with the maps of the lifts; `PiecePassageUnitary`,
  `piecePassageUnitary_cut`: the same for the readers cut by a central self-adjoint idempotent.
* `cut_transport_piece`, `cut_transport_string`: (T1) of Lemma 15.74: from a cut at which the readers of a
  piece, or of a string of pieces, are live there is exactly one cut `k` with `e T₁ = T₁ k ≠ 0`
  (for a cut `e` this is (15.leftright) of Lemma 15.72, `ẽ = k`); `cut_transport_piece_injective`: two
  cuts reaching one cut along a piece are equal.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
  SymPlGH.Evaluation.Odd.Record.RecordDatum.WholeLifts
open PlanarCounting.Statement (ExactFieldPresentation)

section Generic

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}
  {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base}

/-- **The laws of the chart of a piece** (Lemma 15.71, (15.chartgram); Lemma 15.72, (15.chartonto)): the
chart `ch` of the piece `a` is a bimodule map from the algebra of its whole type into the operators on
the piece; it respects the product (`ch ∘ m = m_F (ch ⊗ ch)`) and the unit (`ch ∘ u` is the cup of the
piece with its reader); `ch^* ch` is the projection of the whole type cut by the left end projection
of the piece, and `ch ch^*` is the corner of the piece, so `ch` is a unitary isomorphism onto it; and
every lift passes `ch`, crossing the whole type. -/
theorem LocalCharts.chart_laws {Ch : W.LocalCharts rd} (hCh : Ch.Laws) (a : Fin p) :
    R.OBimod laws (Ch.chart a) ∧
    ocomp laws (Ch.chart a) (W.mul (Ch.ty a)) =
      ocomp laws (pieceMul laws (base a)) (otensor laws (Ch.chart a) (Ch.chart a)) ∧
    ocomp laws (Ch.chart a) (W.unit (Ch.ty a)) = pieceCup laws rd a ∧
    ocomp laws (oadj laws (Ch.chart a)) (Ch.chart a) = ocut R (Ch.leftSupp a) (W.proj (Ch.ty a)) ∧
    ocomp laws (Ch.chart a) (oadj laws (Ch.chart a)) = pieceCorner laws rd a ∧
    R.prod (Ch.leftSupp a) (Ch.leftSupp a) = Ch.leftSupp a ∧
    R.prod (Ch.rightSupp a) (Ch.rightSupp a) = Ch.rightSupp a ∧
    ∀ t, ocomp laws (W.passPhys t [base a, R.dual (base a)]) (otensor laws (oid laws (W.word t)) (Ch.chart a)) =
      ocomp laws (otensor laws (Ch.chart a) (oid laws (W.word t))) (W.cross t (Ch.ty a)) :=
  ⟨hCh.obimod_chart a, hCh.chart_mul a, hCh.chart_unit a, hCh.chart_adj_chart a, hCh.chart_chart_adj a,
    hCh.leftSupp_idem a, hCh.rightSupp_idem a, hCh.chart_pass a⟩

/-- **(T0), the passage restricted to a piece** (Lemma 15.73, first assertion), the generic core: for
whole lifts with their laws and readers of pieces passed by every lift (`ReaderLaws`), bimodule maps that
are self-adjoint idempotents, the passage `R_{U,a} = (Θ_a ⊗ 1) r_{b,U}` of a word `U` of lifts through
the piece `a` is a unitary from `U ⊗ Θ_a` onto `Θ_a ⊗ U` (`R^* R = P_U ⊗ Θ_a`, `R R^* = Θ_a ⊗ P_U`),
a bimodule map (it commutes with the two actions), passed by every lift, and it commutes with every
map `f` of the lifts that the letters pass: `R_{U',a} (f ⊗ 1) = (1 ⊗ f) R_{U,a}`. -/
theorem piecePassage_unitary (hW : W.Laws) (hR : W.ReaderLaws rd) (hrd : ∀ a, R.OBimod laws (rd a))
    (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a) (hra : ∀ a, oadj laws (rd a) = rd a) (a : Fin p)
    (U : List W.T) :
    ocomp laws (oadj laws (W.rpass rd a U)) (W.rpass rd a U) = otensor laws (W.projWord U) (rd a) ∧
    ocomp laws (W.rpass rd a U) (oadj laws (W.rpass rd a U)) = otensor laws (rd a) (W.projWord U) ∧
    R.OBimod laws (W.rpass rd a U) ∧ (∀ s, W.PassesMap s (W.rpass rd a U)) ∧
    ∀ {U' : List W.T} (f : R.OMap (W.wword U) (W.wword U')), R.OBimod laws f → W.LettersPass f →
      ocomp laws (W.rpass rd a U') (otensor laws f (oid laws [base a])) =
        ocomp laws (otensor laws (oid laws [base a]) f) (W.rpass rd a U) := by
  refine ⟨LocalCharts.rpass_isom hW hR hrd hri hra a U, LocalCharts.rpass_coisom hW hrd hri hra a U,
    obimod_ocomp (obimod_otensor (hrd a) (obimod_oid laws _)) (W.obimod_passWord hW (base a) U),
    fun s => passes_rpass hW hR hrd s a U, fun {U'} f hf hfp => ?_⟩
  unfold rpass
  rw [← ocomp_assoc, hfp (base a), ocomp_assoc, ocomp_assoc,
    otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _),
    otensor_ocomp_obimod laws _ _ _ _ (hrd a) hf, ocomp_oid_right, ocomp_oid_left laws _ (hrd a).1,
    ocomp_oid_right, ocomp_oid_left laws _ hf.1]

/-- **The passage of the lifts through the pieces is unitary and natural** (the content of (T0)): for
every piece `a` and word `U` of lifts, `R_{U,a}` is a unitary bimodule map from `U ⊗ Θ_a` onto
`Θ_a ⊗ U`, passed by every lift and commuting with the maps of the lifts that the letters pass. -/
def PiecePassageUnitary (W : R.WholeLifts laws) (rd : R.PieceReaders base) : Prop :=
  ∀ (a : Fin p) (U : List W.T),
    ocomp laws (oadj laws (W.rpass rd a U)) (W.rpass rd a U) = otensor laws (W.projWord U) (rd a) ∧
    ocomp laws (W.rpass rd a U) (oadj laws (W.rpass rd a U)) = otensor laws (rd a) (W.projWord U) ∧
    R.OBimod laws (W.rpass rd a U) ∧ (∀ s, W.PassesMap s (W.rpass rd a U)) ∧
    ∀ {U' : List W.T} (f : R.OMap (W.wword U) (W.wword U')), R.OBimod laws f → W.LettersPass f →
      ocomp laws (W.rpass rd a U') (otensor laws f (oid laws [base a])) =
        ocomp laws (otensor laws (oid laws [base a]) f) (W.rpass rd a U)

/-- (T0) for the readers cut by a central self-adjoint idempotent `e`, from the laws of the uncut
readers. -/
theorem piecePassageUnitary_cut (hW : W.Laws) {rd₀ : R.PieceReaders base} {e : R.Reg → L.K}
    (hR : W.ReaderLaws (cutReaders R e rd₀)) (hrd₀ : ∀ a, R.OBimod laws (rd₀ a))
    (hri₀ : ∀ a, ocomp laws (rd₀ a) (rd₀ a) = rd₀ a) (hra₀ : ∀ a, oadj laws (rd₀ a) = rd₀ a)
    (hc : R.IsCentral e) (hcc : R.prod e e = e) (hcs : R.star e = e) :
    PiecePassageUnitary W (cutReaders R e rd₀) := fun a U =>
  piecePassage_unitary hW hR (obimod_cutReaders hc hrd₀) (cutReaders_idem hc hcc hrd₀ hri₀)
    (cutReaders_adj hc hrd₀ hcs hra₀) a U

/-- **(T1) for one piece** (Lemma 15.74), the generic core: for a cut `e` of `𝒞` (an atom of the scalars of
the whole lifts) at which the reader of the piece `a` is live and reaches an atom, there is exactly one
cut `k` with `e Θ_a = Θ_a k ≠ 0`. -/
theorem cut_transport_piece {a : Fin p} {e : W.Atom} (hreach : W.reach rd a e ≠ none) :
    ∃! k : W.Atom, ocut R e.1 (rd a) = rcut laws k.1 (rd a) ∧ rcut laws k.1 (rd a) ≠ 0 := by
  obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.mp hreach
  obtain ⟨hne, heq⟩ := reach_some (W := W) hk
  refine ⟨k, ⟨heq, heq ▸ hne⟩, fun k' ⟨heq', hne'⟩ => ?_⟩
  by_contra hkk
  have hc : R.IsCentral k.1 := k.2.1.1
  have hc' : R.IsCentral k'.1 := k'.2.1.1
  have h0 : R.prod k.1 k'.1 = 0 := atom_prod_eq_zero_of_ne (Ne.symm hkk)
  have hid : R.prod k'.1 k'.1 = k'.1 := k'.2.2.2.1
  have e1 : rcut laws k'.1 (rcut laws k.1 (rd a)) = 0 := by
    rw [rcut_rcut hc hc', h0, rcut_zero_left]
  have e2 : rcut laws k'.1 (rcut laws k.1 (rd a)) = rcut laws k'.1 (rd a) := by
    rw [← heq, heq', rcut_rcut hc' hc', hid]
  exact hne' (e2.symm.trans e1)

/-- **(T1) for a string of pieces** (Lemma 15.74), the generic core: when every reader live at a cut
reaches a cut, then for a string `T₁ = U` of pieces and a cut `e` at which its readers are live there is
exactly one cut `k` with `e T₁ = T₁ k ≠ 0`; it is the cut reached from `e` along `U`. -/
theorem cut_transport_string (hrb : ∀ a, R.OBimod laws (rd a))
    (hreach : ∀ (a : Fin p) (e : W.Atom), ocut R e.1 (rd a) ≠ 0 → W.reach rd a e ≠ none)
    {e : W.Atom} {U : List (Fin p)} (hlive : ocut R e.1 (readerWord laws rd U) ≠ 0) :
    ∃! k : W.Atom, ocut R e.1 (readerWord laws rd U) = rcut laws k.1 (readerWord laws rd U) ∧
      rcut laws k.1 (readerWord laws rd U) ≠ 0 := by
  cases ht : W.trm rd e U with
  | none => exact absurd (ocut_readerWord_of_trm_none hrb hreach e U ht) hlive
  | some k =>
    have heq := trm_some (W := W) rd e U k ht
    refine ⟨k, ⟨heq, heq ▸ hlive⟩, fun k' ⟨heq', hne'⟩ => ?_⟩
    by_contra hkk
    have hc : R.IsCentral k.1 := k.2.1.1
    have hc' : R.IsCentral k'.1 := k'.2.1.1
    have h0 : R.prod k.1 k'.1 = 0 := atom_prod_eq_zero_of_ne (Ne.symm hkk)
    have hid : R.prod k'.1 k'.1 = k'.1 := k'.2.2.2.1
    have e1 : rcut laws k'.1 (rcut laws k.1 (readerWord laws rd U)) = 0 := by
      rw [rcut_rcut hc hc', h0, rcut_zero_left]
    have e2 : rcut laws k'.1 (rcut laws k.1 (readerWord laws rd U)) = rcut laws k'.1 (readerWord laws rd U) := by
      rw [← heq, heq', rcut_rcut hc' hc', hid]
    exact hne' (e2.symm.trans e1)

/-- **(T1), the transport along one piece is injective** (Lemma 15.74): two cuts `e`, `e'` at which the
reader of a piece is live and that reach one cut `k` (`e Θ = Θ k = e' Θ`) are equal. -/
theorem cut_transport_piece_injective {a : Fin p} {e e' k : W.Atom}
    (he : ocut R e.1 (rd a) = rcut laws k.1 (rd a)) (he' : ocut R e'.1 (rd a) = rcut laws k.1 (rd a))
    (hne : rcut laws k.1 (rd a) ≠ 0) : e = e' := by
  by_contra hee
  have h0 : R.prod e'.1 e.1 = 0 := atom_prod_eq_zero_of_ne (Ne.symm hee)
  have hid : R.prod e'.1 e'.1 = e'.1 := e'.2.2.2.1
  have e1 : ocut R e'.1 (ocut R e.1 (rd a)) = 0 := by rw [ocut_ocut laws, h0, ocut_zero_left]
  have e2 : ocut R e'.1 (ocut R e.1 (rd a)) = ocut R e'.1 (rd a) := by
    rw [he, ← he', ocut_ocut laws, hid]
  exact hne (he' ▸ (e2.symm.trans e1))

/-- **The cuts cover every nonzero map**: for whole lifts with their laws, a nonzero map is not killed by
every cut, since the unit is the sum of cuts. -/
theorem exists_atom_ocut_ne_zero (hW : W.Laws) {u v : List (Fin R.letters)} {f : R.OMap u v} (hf : f ≠ 0) :
    ∃ e : W.Atom, ocut R e.1 f ≠ 0 := by
  obtain ⟨S, hS⟩ := exists_sum_atomsBelow (W := W) (scalar_unit (W := W) hW) (star_unit_eq laws)
    (R.prod_unit_left' laws R.unit)
  by_contra h
  push Not at h
  apply hf
  rw [← ocut_unit laws f, hS, ocut_finsum_left]
  exact Finset.sum_eq_zero fun a _ => h a.1

/-- **(T1), the transport along one piece is a bijection** (Lemma 15.74): when every reader live at a cut
reaches a cut, every cut `k` with `Θ k ≠ 0` is reached from exactly one cut `e`, `e Θ = Θ k`; with
`cut_transport_piece` the rule `e ↦ k` is a bijection from the cuts at which the reader is live on the left
onto those at which it is live on the right. -/
theorem cut_transport_piece_surjective (hW : W.Laws)
    (hreach : ∀ (a : Fin p) (e : W.Atom), ocut R e.1 (rd a) ≠ 0 → W.reach rd a e ≠ none)
    {a : Fin p} {k : W.Atom} (hk : rcut laws k.1 (rd a) ≠ 0) :
    ∃! e : W.Atom, ocut R e.1 (rd a) = rcut laws k.1 (rd a) := by
  obtain ⟨e, he⟩ := exists_atom_ocut_ne_zero hW hk
  have hc : R.IsCentral e.1 := e.2.1.1
  have hlive : ocut R e.1 (rd a) ≠ 0 := fun h0 => he (by rw [← rcut_ocut laws hc, h0, rcut_zero_right])
  obtain ⟨k', hk'⟩ := Option.ne_none_iff_exists'.mp (hreach a e hlive)
  obtain ⟨-, heq⟩ := reach_some (W := W) hk'
  have hkk : k' = k := by
    by_contra hne
    have h0 : R.prod k'.1 k.1 = 0 := atom_prod_eq_zero_of_ne hne
    apply he
    rw [← rcut_ocut laws hc, heq, rcut_rcut k'.2.1.1 k.2.1.1, h0, rcut_zero_left]
  subst hkk
  exact ⟨e, heq, fun e' he' => cut_transport_piece_injective he' heq hk⟩

/-- **The central projections of Steps 8 and 9 are the cuts** (Lemma 15.71, Lemma 15.72): a nonzero
self-adjoint idempotent `e` that acts in the same way from the left and from the right on the lift of every
object (`W.Scalar e`) and on which the closed diagrams of the lifts are scalars (every scalar `z` has
`e z = c e`) is a cut, an atom of the scalars of the lifts. -/
theorem isAtom_of_closed_scalar {e : R.Reg → L.K} (hS : W.Scalar e) (hs : R.star e = e)
    (hi : R.prod e e = e) (h0 : e ≠ 0) (hcl : ∀ z, W.Scalar z → ∃ c : L.K, R.prod e z = c • e) :
    W.IsAtom e := by
  refine ⟨hS, hs, hi, h0, fun z hz _ hzz hez => ?_⟩
  obtain ⟨c, hc⟩ := hcl z hz
  have hze : z = c • e := hez.symm.trans hc
  have hcc : (c * c - c) • e = 0 := by
    have h1 : R.prod (c • e) (c • e) = (c * c) • e := by
      funext i
      have := congrFun hi i
      simp only [RecordDatum.prod, Pi.smul_apply, smul_eq_mul] at this ⊢
      rw [← this, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [sub_smul, ← h1, ← hze, hzz, hze, sub_self]
  have hcc' : c * c - c = 0 := by
    by_contra hne
    exact h0 ((smul_eq_zero.mp hcc).resolve_left hne)
  have : c = 0 ∨ c = 1 := by
    have h2 : c * (c - 1) = 0 := by rw [mul_sub, mul_one]; exact hcc'
    rcases mul_eq_zero.mp h2 with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  rcases this with rfl | rfl
  · left; rw [hze, zero_smul]
  · right; rw [hze, one_smul]

end Generic

end SymPlGH.Paper.Section15Steps
