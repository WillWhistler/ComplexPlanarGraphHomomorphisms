module

public import SymPlGH.Evaluation.Odd.Record.PhaseActionWhole
public import SymPlGH.Evaluation.Odd.Record.PhaseActionLaws
public import SymPlGH.Evaluation.Odd.Record.Atom.AtomSetup
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLiftsTransport
public import SymPlGH.Evaluation.Odd.Record.Cap.CapWindowPush
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeTransportSquare
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeReadingMul
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLiftsAvail

@[expose] public section

attribute [local simp] Function.swap

/-!
# The family of the atoms of the whole lifts

See Section 15.

The charts are those of the readers cut by the corner `c₀` of the action, and the members sit at the atoms below `c₀`.

* `WholeLifts.atomMember`: the member at an atom below `c₀`, the neutral maps of the empty word at the atom being
  scalars by the splitting of the scalar algebra; `WholeLifts.atomMember_passes_words`: its component passes the
  ranges of the neutral projections of the words.
* `WholeLifts.trmBelow`: the atom reached along a word of pieces, among the atoms below a central idempotent closed
  under the paths of the readers; `trmBelow_val`: it is the atom reached by the whole lifts.
* `WholeLifts.ocut_readerWord_of_trm_none`: the readers of a word vanish at an atom from which the word fails, when a
  reader live at an atom reaches an atom.
* `WholeLifts.transportPath_spec_readerWord`: the transport square along a path with the readers on both legs, from
  the square with the identities, the passage through the readers absorbing the readers on its input and its output;
  `WholeLifts.transportPath_gap`: the transports along the paths as the gap equation uses them (Lemma 15.17).
* `WholeLifts.rcut_act_atom`: the action of a state at an atom below a central idempotent passes it on the right, when
  it passes the bimodule maps on the words of pieces; `WholeLifts.ocut_readersAround_cut`: below `c₀`, the cut readers
  around an operator passing `c₀` on the right are the readers around it.
* `WholeLifts.atomFamily`: the members at the atoms below `c₀`, reached along the words of pieces through the readers
  of the charts, with the transports along the paths; `WholeLifts.AtomTransport`: the transport laws between the atoms;
  `WholeLifts.atomFamily_laws`: the laws of the family, the gap law being the gap equation (Section 15).
* `WholeLifts.wordProd_atomMember`: the product of two states at an atom is their word product (Lemma 15.17);
  `WholeLifts.atomMember_actionLaws`: the action laws at an atom (Lemmas 15.17 and 15.24).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace RecordDatum.WholeLifts

variable {W : R.WholeLifts laws}

/-! ## The member at an atom -/

variable (S : VerShared R laws) {rd₀ : R.PieceReaders S.base} (Ch : W.LocalCharts rd₀) (c₀ : R.Reg → L.K)

/-- **The member at an atom** (Lemma 15.16): `atomComp` at an atom below the corner `c₀`, with the scalars of the
empty word given by the splitting of the scalar algebra (`AtomDatum.neutral_nil_eq_smul`). -/
def atomMember (hW : W.Laws) (hsplit : W.Split) (e : W.Atom) (he : R.prod e.1 c₀ = e.1)
    (ρ : W.AtomReading Ch.ty S.spin S.parity e) (hρ : ρ.Laws) : PhaseComp (phaseAction S Ch c₀) :=
  atomComp S Ch c₀ hW e he ρ hρ fun f hf =>
    AtomDatum.neutral_nil_eq_smul (D := ⟨W, hW, S.pieces, Ch.ty, e.1, e.2⟩) hsplit (g := f) hf

/-! ## The atoms reached along a word below a central idempotent -/

variable {S Ch}

/-- The atoms below a central idempotent `h`. -/
abbrev AtomsBelow (W : R.WholeLifts laws) (h : R.Reg → L.K) : Type := {e : W.Atom // R.prod e.1 h = e.1}

variable {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base} {h : R.Reg → L.K}

/-- **The atom reached along a concatenation** is reached from the atom reached along the first part. -/
theorem trm_append_bind (rd : R.PieceReaders base) : ∀ (e : W.Atom) (U U' : List (Fin p)),
    W.trm rd e (U ++ U') = (W.trm rd e U).bind fun k => W.trm rd k U'
  | e, [], U' => rfl
  | e, a :: U, U' => by
    rw [List.cons_append, trm_cons, trm_cons, Option.bind_assoc]
    exact congrArg (Option.bind (W.reach rd a e)) (funext fun k => trm_append_bind rd k U U')

/-- The closure of the atoms below `h` under the paths of the readers. -/
abbrev ClosedBelow (W : R.WholeLifts laws) (rd : R.PieceReaders base) (h : R.Reg → L.K) : Prop :=
  ∀ {Lw : List (Fin p)} {e k : W.Atom}, W.trm rd e Lw = some k → R.prod e.1 h = e.1 → R.prod k.1 h = k.1

/-- **The atom reached along a word**, among the atoms below `h`, when the atoms below `h` are closed under the paths of
the readers. -/
def trmBelow (hclose : ClosedBelow W rd h) (i : AtomsBelow W h) (U : List (Fin p)) : Option (AtomsBelow W h) :=
  match hk : W.trm rd i.1 U with
  | none => none
  | some k => some ⟨k, hclose hk i.2⟩

/-- The transition among the atoms below is the transition of the whole lifts. -/
theorem trmBelow_val (hclose : ClosedBelow W rd h) (i : AtomsBelow W h) (U : List (Fin p)) :
    (trmBelow hclose i U).map Subtype.val = W.trm rd i.1 U := by
  unfold trmBelow
  split
  · next hk => exact hk.symm
  · next k hk => exact hk.symm

/-- A transition among the atoms below to `j` is a transition of the whole lifts to `j`. -/
theorem trmBelow_some (hclose : ClosedBelow W rd h) {i j : AtomsBelow W h} {U : List (Fin p)}
    (hij : trmBelow hclose i U = some j) : W.trm rd i.1 U = some j.1 := by
  rw [← trmBelow_val hclose, hij]
  rfl

/-- A missing transition among the atoms below is a missing transition of the whole lifts. -/
theorem trmBelow_none (hclose : ClosedBelow W rd h) {i : AtomsBelow W h} {U : List (Fin p)}
    (hi : trmBelow hclose i U = none) : W.trm rd i.1 U = none := by
  rw [← trmBelow_val hclose, hi]
  rfl

/-- Options of atoms below are determined by their underlying options. -/
theorem trmBelow_map_injective {o o' : Option (AtomsBelow W h)}
    (h : o.map Subtype.val = o'.map Subtype.val) : o = o' :=
  Option.map_injective Subtype.val_injective h

/-- The transition along the empty word is the identity. -/
theorem trmBelow_nil (hclose : ClosedBelow W rd h) (i : AtomsBelow W h) : trmBelow hclose i [] = some i :=
  trmBelow_map_injective (by rw [trmBelow_val]; rfl)

/-- The transition along `U ++ U'` is the transition along `U`, then along `U'`. -/
theorem trmBelow_append (hclose : ClosedBelow W rd h) (i : AtomsBelow W h) (U U' : List (Fin p)) :
    trmBelow hclose i (U ++ U') = (trmBelow hclose i U).bind fun k => trmBelow hclose k U' := by
  apply trmBelow_map_injective
  rw [trmBelow_val, trm_append_bind, ← trmBelow_val hclose i U, Option.map_bind, Option.bind_map]
  exact congrArg (Option.bind (trmBelow hclose i U)) (funext fun k => (trmBelow_val hclose k U').symm)

/-! ## The readers along a failing word -/

/-- **The readers of a word vanish at an atom from which the word fails** (Lemma 15.17), when a reader live at an atom
reaches an atom. -/
theorem ocut_readerWord_of_trm_none (hrb : ∀ a, R.OBimod laws (rd a))
    (hreach : ∀ (a : Fin p) (e : W.Atom), ocut R e.1 (rd a) ≠ 0 → W.reach rd a e ≠ none) :
    ∀ (e : W.Atom) (U : List (Fin p)), W.trm rd e U = none → ocut R e.1 (readerWord laws rd U) = 0
  | e, [], he => by simp [trm_nil] at he
  | e, a :: U, he => by
    rw [trm_cons, Option.bind_eq_none_iff] at he
    show ocut R e.1 (otensor laws (rd a) (readerWord laws rd U)) = 0
    rw [← otensor_ocut_left laws e.2.1.1]
    cases hr : W.reach rd a e with
    | none =>
      have h0 : ocut R e.1 (rd a) = 0 := by
        by_contra hne
        exact hreach a e hne hr
      rw [h0, otensor_zero_left]
    | some k =>
      have hk := he k hr
      have hs := (W.reach_some hr).2
      rw [hs, otensor_rcut_left laws k.2.1.1 _ _ (obimod_readerWord_of laws hrb U).1,
        ocut_readerWord_of_trm_none hrb hreach k U hk, otensor_zero_right]

/-- The transport along a path follows an equality of the words of whole types. -/
theorem heq_transportPath (Ch : W.LocalCharts rd) (Lw : List (Fin p)) {U U₂ U' U₂' : List W.T} (hU : U = U₂)
    (hU' : U' = U₂') {f : R.OMap (W.wword U) (W.wword U')} {f₂ : R.OMap (W.wword U₂) (W.wword U₂')}
    (hf : HEq f f₂) : HEq (W.transportPath Ch Lw f) (W.transportPath Ch Lw f₂) := by
  subst hU hU'
  cases eq_of_heq hf
  rfl

/-! ## The transport square on the readers -/

section Square

variable (hW : W.Laws) (hrb : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)

include hW hrb hri in
/-- The passage through the readers of a path absorbs the readers on its output. -/
theorem readerWord_rpassWord (Lw : List (Fin p)) (U : List W.T) :
    ocomp laws (otensor laws (readerWord laws rd Lw) (oid laws (W.wword U))) (W.rpassWord rd Lw U) =
      W.rpassWord rd Lw U := by
  rw [rpassWord_eq hW hrb, ocomp_assoc,
    otensor_ocomp_obimod laws _ _ _ _ (obimod_readerWord_of laws hrb Lw) (obimod_oid laws _),
    readerWord_idem_of laws hrb hri, ocomp_oid_right]

include hW hrb hri in
/-- The passage through the readers of a path absorbs the readers on its input. -/
theorem rpassWord_readerWord (hR : W.ReaderLaws rd) (Lw : List (Fin p)) (U : List W.T) :
    ocomp laws (W.rpassWord rd Lw U) (otensor laws (oid laws (W.wword U)) (readerWord laws rd Lw)) =
      W.rpassWord rd Lw U := by
  rw [rpassWord_eq hW hrb, ← ocomp_assoc, passPhysWord_readerWord hW hR hrb U Lw, ocomp_assoc,
    otensor_ocomp_obimod laws _ _ _ _ (obimod_readerWord_of laws hrb Lw) (obimod_oid laws _),
    readerWord_idem_of laws hrb hri, ocomp_oid_right]

include hW hrb hri in
/-- **The transport square on the readers** (Lemma 15.17, `h Y_L = Y_L k`): for a neutral map `f`, the passage through
the readers of a path carries the transport of `f` beside the readers to the readers beside `f`. -/
theorem transportPath_spec_readerWord (hR : W.ReaderLaws rd) (hra : ∀ a, oadj laws (rd a) = rd a) (snake : R.Snake)
    {Ch : W.LocalCharts rd} (hC : Ch.Laws) (Lw : List (Fin p)) {U U' : List W.T}
    {f : R.OMap (W.wword U) (W.wword U')} (hf : W.NeutralMap f) :
    ocomp laws (W.rpassWord rd Lw U') (otensor laws (W.transportPath Ch Lw f) (readerWord laws rd Lw)) =
      ocomp laws (otensor laws (readerWord laws rd Lw) f) (W.rpassWord rd Lw U) := by
  have hΘ := obimod_readerWord_of laws hrb Lw
  have e1 : otensor laws (W.transportPath Ch Lw f) (readerWord laws rd Lw) =
      ocomp laws (otensor laws (W.transportPath Ch Lw f) (oid laws (Lw.map base)))
        (otensor laws (oid laws (W.wword U)) (readerWord laws rd Lw)) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
      ocomp_oid_left laws _ hΘ.1]
  have e2 : otensor laws (readerWord laws rd Lw) f =
      ocomp laws (otensor laws (oid laws (Lw.map base)) f)
        (otensor laws (readerWord laws rd Lw) (oid laws (W.wword U))) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hΘ hf.1, ocomp_oid_left laws _ hΘ.1, ocomp_oid_right]
  rw [e1, ocomp_assoc, LocalCharts.transportPath_spec hC hW snake hR hrb hri hra Lw hf, ← ocomp_assoc,
    rpassWord_readerWord hW hrb hri hR Lw U, e2, ← ocomp_assoc, readerWord_rpassWord hW hrb hri Lw U]

include hW hrb hri in
/-- **The transports along the paths for the gap equation** (Lemma 15.17): along a path from an atom `e` reaching an
atom `k`, the transport of a neutral map at `k` is a neutral map at `e` satisfying the transport square on the readers.
-/
theorem transportPath_gap (hR : W.ReaderLaws rd) (hra : ∀ a, oadj laws (rd a) = rd a) (snake : R.Snake)
    {Ch : W.LocalCharts rd} (hC : Ch.Laws) :
    ∀ (Lw : List (Fin p)) {e k : W.Atom}, W.trm rd e Lw = some k → ∀ {U U' : List W.T}
      {f : R.OMap (W.wword U) (W.wword U')}, W.NeutralMap f → ocut R k.1 f = f →
        W.NeutralMap (W.transportPath Ch Lw f) ∧ ocut R e.1 (W.transportPath Ch Lw f) = W.transportPath Ch Lw f ∧
          ocomp laws (W.rpassWord rd Lw U') (otensor laws (W.transportPath Ch Lw f) (readerWord laws rd Lw)) =
            ocomp laws (otensor laws (readerWord laws rd Lw) f) (W.rpassWord rd Lw U) := by
  intro Lw e k hek U U' f hf hk
  exact ⟨LocalCharts.neutralMap_transportPath hC hW snake hR hrb hri hra Lw hf,
    (transportPath_ocut hW hrb Lw hek f hf.1).symm.trans (congrArg (W.transportPath Ch Lw) hk),
    transportPath_spec_readerWord hW hrb hri hR hra snake hC Lw hf⟩

end Square

/-! ## The action at an atom -/

section Action

variable {Ch : W.LocalCharts rd}
variable (hW : W.Laws) (hC : Ch.Laws) (hrb : ∀ a, R.OBimod laws (rd a))
  (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a) (snake : R.Snake)
  (hlsupp : ∀ (a : Fin p) (e : W.Atom), W.reach rd a e ≠ none → R.prod e.1 (Ch.leftSupp a) = e.1)
  (hreach : ∀ (a : Fin p) (e : W.Atom), ocut R e.1 (rd a) ≠ 0 → W.reach rd a e ≠ none)

include hW hC in
/-- The action of a state cut by an atom is cut by the atom. -/
theorem act_ocut_atom (e : W.Atom) (U : List (Fin p)) {x : R.OMap [] (W.wword (U.map Ch.ty))}
    (hx : ocut R e.1 x = x) : ocut R e.1 (W.act Ch U x) = W.act Ch U x :=
  (act_ocut hW hC U e.2.1.1 x).symm.trans (congrArg (W.act Ch U) hx)

include hW hC hrb snake hri hlsupp hreach in
/-- **(P5) at an atom**: on a word whose readers the atom does not cut to zero, a neutral state at the atom acting as
zero is zero. -/
theorem act_faithful_at (e : W.Atom) (U : List (Fin p)) {x : R.OMap [] (W.wword (U.map Ch.ty))}
    (hx : W.NeutralAt e (U := []) x) (hΘ : ocut R e.1 (readerWord laws rd U) ≠ 0) (h0 : W.act Ch U x = 0) :
    x = 0 := by
  cases hU : W.trm rd e U with
  | none => exact absurd (ocut_readerWord_of_trm_none hrb hreach e U hU) hΘ
  | some k =>
    have hz : W.act Ch U 0 = 0 := (W.actLinW Ch U).map_zero
    have h : ocut R e.1 (W.act Ch U x) = ocut R e.1 (W.act Ch U 0) :=
      (congrArg (ocut R e.1) h0).trans (congrArg (ocut R e.1) hz.symm)
    have h' := act_inj hW hC hrb snake hri hlsupp U hU hx.1 neutralMap_zero h
    exact hx.2.symm.trans (h'.trans (ocut_zero _))

include hW hC hrb snake hri hlsupp hreach in
/-- **The trace of the action at an atom is the counit** (Section 15): on a word whose readers the atom does not cut to
zero, with standard bends. -/
theorem act_trace_at (hra : ∀ a, oadj laws (rd a) = rd a) (hb : R.StandardBends) (e : W.Atom) (U : List (Fin p))
    {x : R.OMap [] (W.wword (U.map Ch.ty))} (hx : W.NeutralAt e (U := []) x)
    (hΘ : ocut R e.1 (readerWord laws rd U) ≠ 0) :
    Matrix.trace (atUnit (R.regAlgebra laws) (W.act Ch U x)) =
      Matrix.trace (atUnit (R.regAlgebra laws) (ocomp laws (oadj laws (W.unitWord (U.map Ch.ty))) x)) := by
  cases hU : W.trm rd e U with
  | none => exact absurd (ocut_readerWord_of_trm_none hrb hreach e U hU) hΘ
  | some k =>
    have hua := obimod_oadj laws (obimod_unitWord hW (U.map Ch.ty))
    have h1 : bendTrace laws (U.map base) (W.act Ch U x) =
        ocut R e.1 (bendTrace laws (U.map base) (W.act Ch U x)) := by
      conv_lhs => rw [← act_ocut_atom hW hC e U hx.2]
      exact bendTrace_ocut laws e.2.1.1 _ _
    have h2 : ocomp laws (oadj laws (W.unitWord (U.map Ch.ty))) x =
        ocut R e.1 (ocomp laws (oadj laws (W.unitWord (U.map Ch.ty))) x) := by
      conv_lhs => rw [← hx.2]
      exact ocomp_ocut_right laws e.2.1.1 _ _ hua.1 hua.2.1
    rw [← trace_bendTrace laws snake hb (U.map base) (W.act Ch U x), h1,
      bendTrace_act hW hC hrb snake hri hra hlsupp U hU hx.1, ← h2]

end Action

/-! ## The family of the atoms -/

/-- **Below the corner, the cut readers around an operator are the readers around it** (Lemma 15.17), the operator
passing the corner `c₀` on the right. -/
theorem ocut_readersAround_cut {c₀ : R.Reg → L.K} (hc₀ : R.IsCentral c₀) (hc₀i : R.prod c₀ c₀ = c₀)
    (hrb : ∀ a, R.OBimod laws (S.reader a)) (hpass : ∀ a, ocut R c₀ (S.reader a) = rcut laws c₀ (S.reader a))
    {e : R.Reg → L.K} (hec : R.IsCentral e) (he : R.prod e c₀ = e) (Lw M Rw : List (Fin S.pieces))
    {B : R.OMap (M.map S.base) (M.map S.base)} (hB : rcut laws c₀ B = B) :
    ocut R e (ocast R (by simp) (by simp) (otensor laws (otensor laws
        (readerWord laws (cutReaders R c₀ S.reader) Lw) B) (readerWord laws (cutReaders R c₀ S.reader) Rw))) =
      ocut R e (S.readersAround Lw M Rw B) := by
  unfold VerShared.readersAround
  rw [ocut_ocast, ocut_ocast, ocut_readersAround_cutReaders hc₀ hc₀i hrb hpass hec he Lw M Rw hB]

/-- **The action of a state at an atom below the corner passes the corner on the right** (Lemma 15.17), the corner
passing the readers: the action absorbs the cut readers of its word on the right, and these pass the corner. -/
theorem rcut_act_atom_cut {c₀ : R.Reg → L.K} {Ch : W.LocalCharts (cutReaders R c₀ S.reader)} (hW : W.Laws)
    (hC : Ch.Laws) (hR : W.ReaderLaws (cutReaders R c₀ S.reader)) (hrb : ∀ a, R.OBimod laws (S.reader a))
    (hri : ∀ a, ocomp laws (S.reader a) (S.reader a) = S.reader a) (snake : R.Snake) (hc₀ : R.IsCentral c₀)
    (hc₀i : R.prod c₀ c₀ = c₀) (hpass : ∀ a, ocut R c₀ (S.reader a) = rcut laws c₀ (S.reader a)) (e : W.Atom)
    (he : R.prod e.1 c₀ = e.1) (U : List (Fin S.pieces)) {x : R.OMap [] (W.wword (U.map Ch.ty))}
    (hx : W.NeutralAt e (U := []) x) : rcut laws c₀ (W.act Ch U x) = W.act Ch U x := by
  cases U with
  | nil =>
    rw [rcut_eq_ocut_of_nil hc₀ (obimod_act hW hC [] hx.1.1), ← act_ocut_atom hW hC e [] hx.2, ocut_ocut laws,
      prod_comm_of_central hc₀, he]
  | cons a U =>
    have h1 := act_readerWord hW hC (obimod_cutReaders hc₀ hrb) hR (cutReaders_idem hc₀ hc₀i hrb hri) snake (a :: U)
      hx.1.1
    have hΘ : rcut laws c₀ (readerWord laws (cutReaders R c₀ S.reader) (a :: U)) =
        readerWord laws (cutReaders R c₀ S.reader) (a :: U) := by
      rw [readerWord_cutReaders_cons hc₀ hc₀i hrb hpass a U, ocut_readerWord_eq_rcut hc₀ hpass, rcut_rcut hc₀ hc₀,
        hc₀i]
    calc rcut laws c₀ (W.act Ch (a :: U) x)
        = rcut laws c₀ (ocomp laws (W.act Ch (a :: U) x) (readerWord laws (cutReaders R c₀ S.reader) (a :: U))) :=
          (congrArg (rcut laws c₀) h1).symm
      _ = ocomp laws (W.act Ch (a :: U) x) (rcut laws c₀ (readerWord laws (cutReaders R c₀ S.reader) (a :: U))) :=
          (ocomp_rcut hc₀ _ _ (obimod_act hW hC _ hx.1.1).1
            (obimod_readerWord_of laws (obimod_cutReaders hc₀ hrb) _)).symm
      _ = W.act Ch (a :: U) x := by rw [hΘ, h1]

variable (S Ch) in
/-- **The members at the atoms below the corner** (Section 15): the member at each atom below `c₀`, the atom reached
along a word of pieces through the readers of the charts, and the transports along the paths of pieces and their
inverses. -/
def atomFamily (hW : W.Laws) (hsplit : W.Split) (hclose : ClosedBelow W rd₀ c₀)
    (ρ : ∀ i : AtomsBelow W c₀, W.AtomReading Ch.ty S.spin S.parity i.1) (hρ : ∀ i, (ρ i).Laws) :
    PhaseFamily (phaseAction S Ch c₀) where
  ι := AtomsBelow W c₀
  F i := atomMember S Ch c₀ hW hsplit i.1 i.2 (ρ i) (hρ i)
  trm := trmBelow hclose
  tau Lw U U' := transportPathL Ch Lw (U.map Ch.ty) (U'.map Ch.ty)
  tauInv Lw U U' := transportPathInvL Ch Lw (U.map Ch.ty) (U'.map Ch.ty)

variable (S Ch) in
/-- **The transport laws between the atoms** (for Lemma 15.23): along a word of pieces from an atom `e`
reaching an atom `k` through the readers of the charts, the inverse transport carries the neutral maps at `e` to
neutral maps and is inverse to the transport on the neutral maps at the two atoms; the transport preserves composition,
tensor product and adjoint of neutral maps at `k` and carries the range projections, the products, the units and the
crossings of the whole types cut at `k` to those cut at `e`. -/
structure AtomTransport : Prop where
  neutral_inv : ∀ {Lw : List (Fin S.pieces)} {e k : W.Atom}, W.trm rd₀ e Lw = some k →
    ∀ {U U' : List W.T} {g : R.OMap (W.wword U) (W.wword U')}, W.NeutralAt e g →
      W.NeutralMap (W.transportPathInv Ch Lw g)
  inv_transport : ∀ {Lw : List (Fin S.pieces)} {e k : W.Atom}, W.trm rd₀ e Lw = some k →
    ∀ {U U' : List W.T} {f : R.OMap (W.wword U) (W.wword U')}, W.NeutralAt k f →
      W.transportPathInv Ch Lw (W.transportPath Ch Lw f) = f
  transport_inv : ∀ {Lw : List (Fin S.pieces)} {e k : W.Atom}, W.trm rd₀ e Lw = some k →
    ∀ {U U' : List W.T} {g : R.OMap (W.wword U) (W.wword U')}, W.NeutralAt e g →
      W.transportPath Ch Lw (W.transportPathInv Ch Lw g) = g
  ocomp : ∀ {Lw : List (Fin S.pieces)} {e k : W.Atom}, W.trm rd₀ e Lw = some k →
    ∀ {U U' U'' : List W.T} {f : R.OMap (W.wword U) (W.wword U')} {g : R.OMap (W.wword U') (W.wword U'')},
      W.NeutralAt k f → W.NeutralAt k g →
        W.transportPath Ch Lw (ocomp laws g f) = ocomp laws (W.transportPath Ch Lw g) (W.transportPath Ch Lw f)
  otensor : ∀ {Lw : List (Fin S.pieces)} {e k : W.Atom}, W.trm rd₀ e Lw = some k →
    ∀ {U U' V₁ V₁' : List W.T} {f : R.OMap (W.wword U) (W.wword U')} {g : R.OMap (W.wword V₁) (W.wword V₁')},
      W.NeutralAt k f → W.NeutralAt k g →
        W.transportPath Ch Lw (ocast R (W.wword_append U V₁).symm (W.wword_append U' V₁').symm (otensor laws f g)) =
          ocast R (W.wword_append U V₁).symm (W.wword_append U' V₁').symm
            (otensor laws (W.transportPath Ch Lw f) (W.transportPath Ch Lw g))
  oadj : ∀ {Lw : List (Fin S.pieces)} {e k : W.Atom}, W.trm rd₀ e Lw = some k →
    ∀ {U U' : List W.T} {f : R.OMap (W.wword U) (W.wword U')}, W.NeutralAt k f →
      W.transportPath Ch Lw (oadj laws f) = oadj laws (W.transportPath Ch Lw f)
  projWord : ∀ {Lw : List (Fin S.pieces)} {e k : W.Atom}, W.trm rd₀ e Lw = some k → ∀ U : List W.T,
    W.transportPath Ch Lw (ocut R k.1 (W.projWord U)) = ocut R e.1 (W.projWord U)
  mul : ∀ {Lw : List (Fin S.pieces)} {e k : W.Atom}, W.trm rd₀ e Lw = some k → ∀ t : W.T,
    W.transportPath Ch Lw (ocut R k.1 (ocast R (wword_pair t t).symm (wword_single t).symm (W.mul t))) =
      ocut R e.1 (ocast R (wword_pair t t).symm (wword_single t).symm (W.mul t))
  unit : ∀ {Lw : List (Fin S.pieces)} {e k : W.Atom}, W.trm rd₀ e Lw = some k → ∀ t : W.T,
    W.transportPath Ch Lw (U := []) (U' := [t]) (ocut R k.1 (ocast R rfl (wword_single t).symm (W.unit t))) =
      ocut R e.1 (ocast R rfl (wword_single t).symm (W.unit t))
  symm : ∀ {Lw : List (Fin S.pieces)} {e k : W.Atom}, W.trm rd₀ e Lw = some k → ∀ t t' : W.T,
    W.transportPath Ch Lw (ocut R k.1 (ocast R (wword_pair t t').symm (wword_pair t' t).symm (W.cross t t'))) =
      ocut R e.1 (ocast R (wword_pair t t').symm (wword_pair t' t).symm (W.cross t t'))

/-- **The laws of the family of the atoms at the cut readers** (Lemmas 15.17 and 15.24 and Theorem 15.20): the charts
being those of the readers cut by `c₀`, a central self-adjoint idempotent passing the readers, from the laws of
the whole lifts, of the charts and of the readers, a live cut reader at an atom reaching an atom, and the transport
laws between the atoms; the gap law is the gap equation (`act_gap`). -/
theorem atomFamily_laws_cut {c₀ : R.Reg → L.K} {Ch : W.LocalCharts (cutReaders R c₀ S.reader)} (hW : W.Laws)
    (hsplit : W.Split) (hclose : ClosedBelow W (cutReaders R c₀ S.reader) c₀)
    (ρ : ∀ i : AtomsBelow W c₀, W.AtomReading Ch.ty S.spin S.parity i.1) (hρ : ∀ i, (ρ i).Laws) (hC : Ch.Laws)
    (hR : W.ReaderLaws (cutReaders R c₀ S.reader)) (hrb : ∀ a, R.OBimod laws (S.reader a))
    (hri : ∀ a, ocomp laws (S.reader a) (S.reader a) = S.reader a) (hra : ∀ a, oadj laws (S.reader a) = S.reader a)
    (snake : R.Snake) (hc₀ : R.IsCentral c₀) (hc₀i : R.prod c₀ c₀ = c₀) (hc₀s : R.star c₀ = c₀)
    (hpass : ∀ a, ocut R c₀ (S.reader a) = rcut laws c₀ (S.reader a))
    (hreach : ∀ (a : Fin S.pieces) (e : W.Atom), ocut R e.1 (cutReaders R c₀ S.reader a) ≠ 0 →
      W.reach (cutReaders R c₀ S.reader) a e ≠ none)
    (hT : AtomTransport S Ch) : (atomFamily S Ch c₀ hW hsplit hclose ρ hρ).Laws where
  trm_nil i := trmBelow_nil hclose i
  trm_append i Lw M := trmBelow_append hclose i Lw M
  trm_some i Lw k hik := by
    have h := W.trm_some (cutReaders R c₀ S.reader) i.1 Lw k.1 (trmBelow_some hclose hik)
    rw [ocut_readerWord_cutReaders hc₀ hc₀i hrb hpass i.2,
      rcut_readerWord_cutReaders hc₀ hc₀i hrb hpass k.1.2.1.1 k.2] at h
    exact h
  trm_none i Lw hi := (ocut_readerWord_cutReaders hc₀ hc₀i hrb hpass i.2 Lw).symm.trans
    (ocut_readerWord_of_trm_none (obimod_cutReaders hc₀ hrb) hreach i.1 Lw (trmBelow_none hclose hi))
  tau_nil _ _ _ := rfl
  tau_append Lw M _ _ f := transportPath_append Ch Lw M f
  tau_mem i Lw k hik _ _ f hf :=
    ⟨(transportPath_gap hW (obimod_cutReaders hc₀ hrb) (cutReaders_idem hc₀ hc₀i hrb hri) hR
        (cutReaders_adj hc₀ hrb hc₀s hra) snake hC Lw (trmBelow_some hclose hik) hf.1 hf.2).1,
      (transportPath_gap hW (obimod_cutReaders hc₀ hrb) (cutReaders_idem hc₀ hc₀i hrb hri) hR
        (cutReaders_adj hc₀ hrb hc₀s hra) snake hC Lw (trmBelow_some hclose hik) hf.1 hf.2).2.1⟩
  tauInv_mem i Lw k hik _ _ g hg :=
    ⟨hT.neutral_inv (trmBelow_some hclose hik) hg,
      (transportPathInv_ocut hW (obimod_cutReaders hc₀ hrb) Lw (trmBelow_some hclose hik) g hg.1.1).symm.trans
        (congrArg (W.transportPathInv Ch Lw) hg.2)⟩
  tauInv_tau i Lw k hik _ _ f hf := hT.inv_transport (trmBelow_some hclose hik) hf
  tau_tauInv i Lw k hik _ _ g hg := hT.transport_inv (trmBelow_some hclose hik) hg
  tau_comp i Lw k hik _ _ _ f g hf hg := hT.ocomp (trmBelow_some hclose hik) hf hg
  tau_tensor i Lw k hik U V₁ U' V₁' f g hf hg := by
    apply eq_of_heq
    refine (heq_transportPath Ch Lw (List.map_append ..) (List.map_append ..)
      (f₂ := ocast R (W.wword_append (U.map Ch.ty) (U'.map Ch.ty)).symm
        (W.wword_append (V₁.map Ch.ty) (V₁'.map Ch.ty)).symm (otensor laws f g))
      ((heq_ocast _ _ _).trans (heq_ocast _ _ _).symm)).trans ?_
    rw [hT.otensor (trmBelow_some hclose hik) hf hg]
    exact (heq_ocast _ _ _).trans (heq_ocast _ _ _).symm
  tau_adj i Lw k hik _ _ f hf := hT.oadj (trmBelow_some hclose hik) hf
  tau_id i Lw k hik U := hT.projWord (trmBelow_some hclose hik) (U.map Ch.ty)
  tau_mul i Lw k hik a := hT.mul (trmBelow_some hclose hik) (Ch.ty a)
  tau_unit i Lw k hik a := hT.unit (trmBelow_some hclose hik) (Ch.ty a)
  tau_symm i Lw k hik a c := hT.symm (trmBelow_some hclose hik) (Ch.ty a) (Ch.ty c)
  act_gap i Lw k hik M Rw x hx :=
    (congrArg (fun y => ocut R i.1.1 (W.act Ch (Lw ++ M ++ Rw) y))
      (placeMidP_eq_otensor Ch.ty Lw M Rw (W.transportPath Ch Lw (U := []) x))).symm.trans
      ((act_gap hW hC (obimod_cutReaders hc₀ hrb) hR (cutReaders_idem hc₀ hc₀i hrb hri) snake
        (transportPath_gap hW (obimod_cutReaders hc₀ hrb) (cutReaders_idem hc₀ hc₀i hrb hri) hR
          (cutReaders_adj hc₀ hrb hc₀s hra) snake hC) Lw M Rw (trmBelow_some hclose hik) hx.1 hx.2).trans
        (ocut_readersAround_cut hc₀ hc₀i hrb hpass i.1.2.1.1 i.2 Lw M Rw
          (rcut_act_atom_cut hW hC hR hrb hri snake hc₀ hc₀i hpass k.1 k.2 M hx)))

/-- **The laws of the family of the atoms** (Lemmas 15.17 and 15.24 and Theorem 15.20), from the laws of the whole
lifts and of the charts of the readers cut by the corner `c₀`, a central self-adjoint idempotent passing the readers,
the laws of the readers, a live reader of the charts at an atom reaching an atom, and the transport laws between
the atoms. -/
theorem atomFamily_laws {c₀ : R.Reg → L.K} (hW : W.Laws) (hsplit : W.Split) (hclose : ClosedBelow W rd₀ c₀)
    (ρ : ∀ i : AtomsBelow W c₀, W.AtomReading Ch.ty S.spin S.parity i.1) (hρ : ∀ i, (ρ i).Laws) (hC : Ch.Laws)
    (hrd : ∀ a, rd₀ a = ocut R c₀ (S.reader a)) (hR : W.ReaderLaws rd₀) (hrb : ∀ a, R.OBimod laws (S.reader a))
    (hri : ∀ a, ocomp laws (S.reader a) (S.reader a) = S.reader a) (hra : ∀ a, oadj laws (S.reader a) = S.reader a)
    (snake : R.Snake) (hc₀ : R.IsCentral c₀) (hc₀i : R.prod c₀ c₀ = c₀) (hc₀s : R.star c₀ = c₀)
    (hpass : ∀ a, ocut R c₀ (S.reader a) = rcut laws c₀ (S.reader a))
    (hreach : ∀ (a : Fin S.pieces) (e : W.Atom), ocut R e.1 (rd₀ a) ≠ 0 → W.reach rd₀ a e ≠ none)
    (hT : AtomTransport S Ch) : (atomFamily S Ch c₀ hW hsplit hclose ρ hρ).Laws := by
  obtain rfl : rd₀ = cutReaders R c₀ S.reader := funext hrd
  exact atomFamily_laws_cut hW hsplit hclose ρ hρ hC hR hrb hri hra snake hc₀ hc₀i hc₀s hpass hreach hT

/-! ## The action laws at an atom -/

section Laws

variable (S Ch) (hW : W.Laws) (hsplit : W.Split) (e : W.Atom) (he : R.prod e.1 c₀ = e.1)
  (ρ : W.AtomReading Ch.ty S.spin S.parity e) (hρ : ρ.Laws)

/-- **A piece carried left at the member of an atom** is the reading of the diagram of the cabled crossings cut by the
atom. -/
theorem moveLeft_atomMember (a : Fin S.pieces) : ∀ U U' : List (Fin S.pieces),
    (PhaseComp.NMor.moveLeft (atomMember S Ch c₀ hW hsplit e he ρ hρ) a U U').1 =
      (Diag.moveLeft (G := readingGens Ch.ty S.spin S.parity) a U U').phys e.1
  | [], _ => rfl
  | b :: U, U' => by
    have ih := moveLeft_atomMember a U U'
    simp only [Diag.moveLeft, Diag.phys, ← ih]
    rfl

/-- **The product of the neutral algebra of a word at the member of an atom** is the reading of the word product
diagram cut by the atom. -/
theorem wordMul_atomMember : ∀ U : List (Fin S.pieces),
    (PhaseComp.NMor.wordMul (atomMember S Ch c₀ hW hsplit e he ρ hρ) U).1 =
      (Diag.wordMul (G := readingGens Ch.ty S.spin S.parity) U).phys e.1
  | [] => rfl
  | a :: U => by
    have ih := wordMul_atomMember U
    have hm := moveLeft_atomMember S Ch c₀ hW hsplit e he ρ hρ a U U
    simp only [Diag.wordMul, Diag.phys, ← ih, ← hm]
    rfl

/-- **The product of two states at an atom is their word product** (Section 15). -/
theorem wordProd_atomMember (U : List (Fin S.pieces)) (p q : (atomMember S Ch c₀ hW hsplit e he ρ hρ).NMor [] U) :
    (PhaseComp.wordProd p q).1 = W.stateMul (U.map Ch.ty) p.1 q.1 := by
  show ocomp laws (PhaseComp.NMor.wordMul (atomMember S Ch c₀ hW hsplit e he ρ hρ) U).1 (p.tensor q).1 = _
  rw [wordMul_atomMember S Ch c₀ hW hsplit e he ρ hρ U]
  exact phys_wordMul_state hW U p.2

/-- **The action laws at an atom** (Lemmas 15.17 and 15.24): the charts being those of the readers cut by the
corner `c₀`, a central self-adjoint idempotent passing the readers, from the laws of the whole lifts, of the charts and
of the readers, standard bends, a live reader of the charts at an atom reaching an atom and the left support of the
chart of a reaching piece; the product of two bimodule states acts as the composite of their actions (`hmul`), and the
state read with the conjugate-transposed operator acts as the adjoint (`hadj`). -/
theorem atomMember_actionLaws (hC : Ch.Laws) (hrd : ∀ a, rd₀ a = ocut R c₀ (S.reader a)) (hR : W.ReaderLaws rd₀)
    (hrb : ∀ a, R.OBimod laws (S.reader a)) (hri : ∀ a, ocomp laws (S.reader a) (S.reader a) = S.reader a)
    (hra : ∀ a, oadj laws (S.reader a) = S.reader a) (snake : R.Snake) (hb : R.StandardBends)
    (hc₀ : R.IsCentral c₀) (hc₀i : R.prod c₀ c₀ = c₀) (hc₀s : R.star c₀ = c₀)
    (hpass : ∀ a, ocut R c₀ (S.reader a) = rcut laws c₀ (S.reader a))
    (hlsupp : ∀ (a : Fin S.pieces) (e : W.Atom), W.reach rd₀ a e ≠ none → R.prod e.1 (Ch.leftSupp a) = e.1)
    (hreach : ∀ (a : Fin S.pieces) (e : W.Atom), ocut R e.1 (rd₀ a) ≠ 0 → W.reach rd₀ a e ≠ none)
    (hmul : ∀ (U : List (Fin S.pieces)) {x y : R.OMap [] (W.wword (U.map Ch.ty))}, R.OBimod laws x →
      R.OBimod laws y → W.act Ch U (W.stateMul (U.map Ch.ty) x y) = ocomp laws (W.act Ch U x) (W.act Ch U y))
    (hadj : ∀ (U : List (Fin S.pieces)) {x y : R.OMap [] (W.wword (U.map Ch.ty))}
      (X : Matrix (WordIdx S.spin U) (WordIdx S.spin U) ℂ), W.NeutralAt e (U := []) x →
      W.NeutralAt e (U := []) y → ρ.omega [] U (cplx x) = VerificationData.opCoordsOf S.parity U X →
      ρ.omega [] U (cplx y) = VerificationData.opCoordsOf S.parity U X.conjTranspose →
        W.act Ch U y = oadj laws (W.act Ch U x)) :
    (atomMember S Ch c₀ hW hsplit e he ρ hρ).ActionLaws := by
  obtain rfl : rd₀ = cutReaders R c₀ S.reader := funext hrd
  have hΘ : ∀ U, ocut R e.1 (readerWord laws (cutReaders R c₀ S.reader) U) = ocut R e.1 (readerWord laws S.reader U) :=
    ocut_readerWord_cutReaders hc₀ hc₀i hrb hpass he
  exact ⟨fun U p q => (congrArg (W.act Ch U) (wordProd_atomMember S Ch c₀ hW hsplit e he ρ hρ U p q)).trans
      (hmul U p.2.1.1 q.2.1.1),
    fun U p q X hp hq => hadj U X p.2 q.2 hp hq,
    fun U p => (congrArg (fun F => ocomp laws F (readerWord laws S.reader U))
        (act_readerWord hW hC (obimod_cutReaders hc₀ hrb) hR (cutReaders_idem hc₀ hc₀i hrb hri) snake U
          p.2.1.1).symm).trans ((ocomp_assoc laws _ _ _).symm.trans
        ((congrArg (ocomp laws (W.act Ch U p.1)) (cutReaders_comp_readerWord hc₀ hrb hri U)).trans
          (act_readerWord hW hC (obimod_cutReaders hc₀ hrb) hR (cutReaders_idem hc₀ hc₀i hrb hri) snake U
            p.2.1.1))),
    fun U p hne h0 => act_faithful_at hW hC (obimod_cutReaders hc₀ hrb) (cutReaders_idem hc₀ hc₀i hrb hri) snake
      hlsupp hreach e U p.2 (fun h => hne ((hΘ U).symm.trans h)) h0,
    fun U p hne => act_trace_at hW hC (obimod_cutReaders hc₀ hrb) (cutReaders_idem hc₀ hc₀i hrb hri) snake hlsupp
      hreach (cutReaders_adj hc₀ hrb hc₀s hra) hb e U p.2 (fun h => hne ((hΘ U).symm.trans h))⟩

end Laws

end RecordDatum.WholeLifts

end SymPlGH.Evaluation.Odd.Record
