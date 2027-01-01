module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeTransportInverse
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeActionLinear
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLiftsTransport
public import SymPlGH.Evaluation.Odd.Record.ReaderLiveness

/-!
# Lemma 15.75 ((T2) transport along a string), the generic core in the whole lifts

Let the whole lifts `W` with their laws, readers of pieces passed by every lift, bimodule maps that are
self-adjoint idempotents, and charts of the pieces with their laws be given (the snake identities of
the letters holding). A string `T₁` of pieces is a word `Lw`; a cut `e` reaches the cut `k` along it
when `W.trm rd e Lw = some k`, that is `e T₁ = T₁ k ≠ 0` (`cut_transport_string`). The passage of a word
`U` of lifts through the string is the reader passage `R_{U,T₁} = W.rpassWord rd Lw U`.

* `tpAlong`: **the transport along `T₁`**, `tp_{T₁}(g)`, of a map `g` of the lifts at `e`: the inverse
  transport of the library, given piece by piece by the closed formula
  `tp_a(g) = b_a⁻¹ Tr^l(R (g ⊗ Θ_a) R^*)` (`WholeLifts.transportInv`), `b_a` the dimension of the piece.
* `transport_along_string`: **Lemma 15.75**, the core: for every map `g` of the lifts cut by `e`,
  `tp(g)` is a map of the lifts cut by `k` with `R_{U',T₁}(g ⊗ 1) = (1 ⊗ tp(g)) R_{U,T₁}`, and it is the
  only map of the lifts cut by `k` with this equation; `tp` is a bijection from the maps of the lifts at
  `e` onto those at `k`, whose inverse is the transport along the dual direction (`transportPath`, the
  closed formula `b_a⁻¹ Tr^r(R^* (Θ_a ⊗ f) R)` piece by piece); the inverse respects composition,
  adjoints and tensor products, and keeps the lifted maps (every map of the lifts that the letters pass,
  among them the range projections, products, units and crossings of the lifts), so `tp` does too; and
  `tp` is the identity on a map that the letters pass.
* `tpAlong_linear_letters`: `tp` respects sums and scalars and is made letter by letter, each letter by its
  closed formula.
* `piece_tensor_faithful`: (T0) of Lemma 15.73, faithfulness: tensoring with a piece, cut at a cut of either
  end, is faithful on the maps cut there (`PieceTensorFaithful`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
  SymPlGH.Evaluation.Odd.Record.RecordDatum.WholeLifts
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}
  {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base}

/-- **The transport along a string of pieces**, `tp_{T₁}`: the inverse transport piece by piece. -/
abbrev tpAlong (Ch : W.LocalCharts rd) (Lw : List (Fin p)) {U U' : List W.T} (g : R.OMap (W.wword U) (W.wword U')) :
    R.OMap (W.wword U) (W.wword U') :=
  W.transportPathInv Ch Lw g

/-- **(T2): the transport is linear and made letter by letter, each letter by its closed formula**:
`tp(g + g') = tp(g) + tp(g')`, `tp(c g) = c tp(g)`, `tp_{a T}(g) = tp_T(tp_a(g))` and
`tp_a(g) = b_a⁻¹ Tr^l(R (g ⊗ Θ_a) R^*)`. -/
theorem tpAlong_linear_letters (Ch : W.LocalCharts rd) {U U' : List W.T} :
    (∀ (Lw : List (Fin p)) (g g' : R.OMap (W.wword U) (W.wword U')),
      tpAlong Ch Lw (g + g') = tpAlong Ch Lw g + tpAlong Ch Lw g') ∧
    (∀ (Lw : List (Fin p)) (c : L.K) (g : R.OMap (W.wword U) (W.wword U')),
      tpAlong Ch Lw (c • g) = c • tpAlong Ch Lw g) ∧
    (∀ (a : Fin p) (Lw : List (Fin p)) (g : R.OMap (W.wword U) (W.wword U')),
      tpAlong Ch (a :: Lw) g = tpAlong Ch Lw (tpAlong Ch [a] g)) ∧
    ∀ (a : Fin p) (g : R.OMap (W.wword U) (W.wword U')),
      tpAlong Ch [a] g = ((W.dim (Ch.ty a) : L.K)⁻¹) • pieceTrL laws rd a
        (ocomp laws (W.rpass rd a U') (ocomp laws (otensor laws g (rd a)) (oadj laws (W.rpass rd a U)))) :=
  ⟨fun Lw g g' => transportPathInv_add (Ch := Ch) Lw g g',
    fun Lw c g => (transportPathInvL Ch Lw U U').map_smul c g, fun _ _ _ => rfl, fun _ _ => rfl⟩

/-- **The statement of (T2) along a string** `Lw` from the cut `e` to the cut `k`: the equation of the
transport and its uniqueness, the bijection with the transport along the dual direction as its inverse,
the laws of the inverse (composition, adjoints, tensor products) and the lifted maps kept. -/
def TransportAlong (Ch : W.LocalCharts rd) (Lw : List (Fin p)) (e k : W.Atom) : Prop :=
    -- the equation of the transport, and its uniqueness
    (∀ {U U' : List W.T} (g : R.OMap (W.wword U) (W.wword U')), W.NeutralAt e g →
      W.NeutralAt k (tpAlong Ch Lw g) ∧
      ocomp laws (W.rpassWord rd Lw U') (otensor laws g (oid laws (Lw.map base))) =
        ocomp laws (otensor laws (oid laws (Lw.map base)) (tpAlong Ch Lw g)) (W.rpassWord rd Lw U) ∧
      ∀ h : R.OMap (W.wword U) (W.wword U'), W.NeutralAt k h →
        ocomp laws (W.rpassWord rd Lw U') (otensor laws g (oid laws (Lw.map base))) =
          ocomp laws (otensor laws (oid laws (Lw.map base)) h) (W.rpassWord rd Lw U) →
        h = tpAlong Ch Lw g) ∧
    -- a bijection, with the transport along the dual direction as its inverse
    (∀ {U U' : List W.T} (g : R.OMap (W.wword U) (W.wword U')), W.NeutralAt e g →
      W.transportPath Ch Lw (tpAlong Ch Lw g) = g) ∧
    (∀ {U U' : List W.T} (f : R.OMap (W.wword U) (W.wword U')), W.NeutralAt k f →
      W.NeutralAt e (W.transportPath Ch Lw f) ∧ tpAlong Ch Lw (W.transportPath Ch Lw f) = f ∧
      ocomp laws (W.rpassWord rd Lw U') (otensor laws (W.transportPath Ch Lw f) (oid laws (Lw.map base))) =
        ocomp laws (otensor laws (oid laws (Lw.map base)) f) (W.rpassWord rd Lw U)) ∧
    -- the inverse respects composition, adjoints and tensor products
    (∀ {U U' U'' : List W.T} (f : R.OMap (W.wword U) (W.wword U')) (g : R.OMap (W.wword U') (W.wword U'')),
      W.NeutralAt k f → W.NeutralAt k g →
      W.transportPath Ch Lw (ocomp laws g f) = ocomp laws (W.transportPath Ch Lw g) (W.transportPath Ch Lw f)) ∧
    (∀ {U U' : List W.T} (f : R.OMap (W.wword U) (W.wword U')), W.NeutralAt k f →
      W.transportPath Ch Lw (oadj laws f) = oadj laws (W.transportPath Ch Lw f)) ∧
    (∀ {U U' V V' : List W.T} (f : R.OMap (W.wword U) (W.wword U')) (g : R.OMap (W.wword V) (W.wword V')),
      W.NeutralAt k f → W.NeutralAt k g →
      W.transportPath Ch Lw (ocast R (W.wword_append U V).symm (W.wword_append U' V').symm (otensor laws f g)) =
        ocast R (W.wword_append U V).symm (W.wword_append U' V').symm
          (otensor laws (W.transportPath Ch Lw f) (W.transportPath Ch Lw g))) ∧
    -- the lifted maps are kept, and `tp` is the identity on a map that the letters pass
    (∀ {U U' : List W.T} (S : R.OMap (W.wword U) (W.wword U')), W.NeutralMap S → (∀ c, W.LetterPasses c S) →
      W.transportPath Ch Lw (ocut R k.1 S) = ocut R e.1 S ∧ tpAlong Ch Lw (ocut R e.1 S) = ocut R k.1 S) 

/-- **Lemma 15.75** ((T2) transport along a string), the core in the whole lifts. -/
theorem transport_along_string_core {Ch : W.LocalCharts rd} (hCh : Ch.Laws) (hW : W.Laws) (snake : R.Snake)
    (hR : W.ReaderLaws rd) (hrd : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hra : ∀ a, oadj laws (rd a) = rd a) {Lw : List (Fin p)} {e k : W.Atom} (hek : W.trm rd e Lw = some k) :
    TransportAlong Ch Lw e k := by
  have tpk : ∀ {U U' : List W.T} (g : R.OMap (W.wword U) (W.wword U')), W.NeutralAt e g →
      W.NeutralAt k (tpAlong Ch Lw g) := fun g hg =>
    ⟨LocalCharts.neutralMap_transportPathInv hCh hW snake hR hrd hri hra hek hg,
      (transportPathInv_ocut (Ch := Ch) hW hrd Lw hek g hg.1.1).symm.trans
        (congrArg (W.transportPathInv Ch Lw) hg.2)⟩
  have sq : ∀ {U U' : List W.T} (g : R.OMap (W.wword U) (W.wword U')), W.NeutralAt e g →
      ocomp laws (W.rpassWord rd Lw U') (otensor laws g (oid laws (Lw.map base))) =
        ocomp laws (otensor laws (oid laws (Lw.map base)) (tpAlong Ch Lw g)) (W.rpassWord rd Lw U) :=
    fun g hg => LocalCharts.rpassWord_transportPathInv hCh hW snake hR hrd hri hra hek hg
  have back : ∀ {U U' : List W.T} (f : R.OMap (W.wword U) (W.wword U')), W.NeutralAt k f →
      W.NeutralAt e (W.transportPath Ch Lw f) ∧ tpAlong Ch Lw (W.transportPath Ch Lw f) = f ∧
      ocomp laws (W.rpassWord rd Lw U') (otensor laws (W.transportPath Ch Lw f) (oid laws (Lw.map base))) =
        ocomp laws (otensor laws (oid laws (Lw.map base)) f) (W.rpassWord rd Lw U) := fun f hf =>
    ⟨LocalCharts.neutralAt_transportPath hCh hW snake hR hrd hri hra Lw hek hf,
      LocalCharts.transportPathInv_transportPath hCh hW snake hR hrd hri hra hek hf,
      LocalCharts.transportPath_spec hCh hW snake hR hrd hri hra Lw hf.1⟩
  refine ⟨fun g hg => ⟨tpk g hg, sq g hg, fun h hh hsq => ?_⟩,
    fun g hg => LocalCharts.transportPath_transportPathInv hCh hW snake hR hrd hri hra hek hg, back,
    fun f g hf hg => LocalCharts.transportPath_ocomp hCh hW snake hR hrd hri hra hek hf hg,
    fun f hf => LocalCharts.transportPath_oadj hCh hW snake hR hrd hri hra hek hf,
    fun f g hf hg => LocalCharts.transportPath_otensor hCh hW snake hR hrd hri hra hek hf hg,
    fun S hS pS => ?_⟩
  · -- uniqueness: the transport along the dual direction of `h` has the passage of `g`
    obtain ⟨hτ, hinv, hspec⟩ := back h hh
    have hτg : W.transportPath Ch Lw h = g :=
      LocalCharts.transportPath_unique hCh hW snake hR hrd hri hra hek hτ hg (hspec.trans hsq.symm)
    rw [← hinv, hτg]
  · have h1 := LocalCharts.transportPath_ocut_letterPasses hCh hW snake hR hrd hri hra hek hS pS
    refine ⟨h1, ?_⟩
    have hk : W.NeutralAt k (ocut R k.1 S) :=
      ⟨neutralMap_ocut hW k.2.1 hS, (ocut_ocut laws k.1 k.1 S).trans (congrArg (fun z => ocut R z S) k.2.2.2.1)⟩
    rw [← h1]
    exact LocalCharts.transportPathInv_transportPath hCh hW snake hR hrd hri hra hek hk

theorem pieceTrR_zero' (a : Fin p) {X X' : List (Fin R.letters)} :
    pieceTrR laws rd a (0 : R.OMap (X ++ [base a]) (X' ++ [base a])) = 0 := by
  unfold pieceTrR
  rw [otensor_zero_left, ocomp_zero_left, ocast_zero, ocomp_zero_right, ocast_zero]

/-- **The faithfulness of tensoring with a piece** at the cut `e` on its left end and the cut `k` on its
right end: `g ⊗ Θ_a = 0` forces `g = 0` for the maps of the lifts cut by `e`, and `Θ_a ⊗ f = 0` forces
`f = 0` for the bimodule maps cut by `k`. -/
def PieceTensorFaithful (W : R.WholeLifts laws) (rd : R.PieceReaders base) (a : Fin p) (e k : W.Atom) : Prop :=
    (∀ {U U' : List W.T} (g : R.OMap (W.wword U) (W.wword U')), W.NeutralAt e g →
      ocomp laws (otensor laws (oid laws (W.wword U')) (rd a)) (otensor laws g (oid laws [base a])) = 0 → g = 0) ∧
    (∀ {X X' : List (Fin R.letters)} (f : R.OMap X X'), R.OBimod laws f → ocut R k.1 f = f →
      otensor laws (rd a) f = 0 → f = 0) 

/-- **(T0), faithfulness** (Lemma 15.73, second assertion), the core: let the reader of the piece `a` be
live at the cut `e`, reaching the cut `k` (`e Θ_a = Θ_a k ≠ 0`). Tensoring with the piece cut by `e` on its
left end is faithful on the maps of the lifts cut by `e`: `g ⊗ Θ_a = 0` forces `g = 0`; and tensoring with
the piece on the left is faithful on the bimodule maps cut by `k`: `Θ_a ⊗ f = 0` forces `f = 0`. -/
theorem piece_tensor_faithful {Ch : W.LocalCharts rd} (hCh : Ch.Laws) (hW : W.Laws) (snake : R.Snake)
    (hR : W.ReaderLaws rd) (hrd : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hra : ∀ a, oadj laws (rd a) = rd a) {a : Fin p} {e k : W.Atom} (hek : W.reach rd a e = some k) :
    PieceTensorFaithful W rd a e k := by
  refine ⟨fun g hg h0 => ?_, fun f hf hfk h0 => ?_⟩
  · have h := LocalCharts.pieceTrR_reader_atom hCh hW snake hR hrd hek hg
    rw [h0, pieceTrR_zero'] at h
    exact (smul_eq_zero.mp h.symm).resolve_left (LocalCharts.dim_ne_zero hW _)
  · have h := LocalCharts.pieceTrL_otensor_reader_atom hCh hW snake hR hrd hri hra hek hf hfk
    rw [h0, pieceTrL_zero] at h
    exact (smul_eq_zero.mp h.symm).resolve_left (LocalCharts.dim_ne_zero hW _)

end SymPlGH.Paper.Section15Steps
