module

public import SymPlGH.Paper.Section15StepsTransportAlong
public import SymPlGH.Evaluation.Odd.Record.PathGap
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeCables
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeNeutral
public import SymPlGH.Evaluation.Odd.Record.ClosedPasses
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedAdjointTensor
public import SymPlGH.Evaluation.Odd.Record.GramZero
public import SymPlGH.Evaluation.Odd.Record.Atom.AtomSetup
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCutProduct

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 15.75 ((T2) transport along a string): the transport is the identity along a string that carries
a map passed unchanged

Let the whole lifts `W` with their laws, readers of pieces passed by every lift, bimodule maps that are
self-adjoint idempotents, and charts of the pieces with their laws be given (the snake identities of the
letters holding), and let the field split the scalar algebra (every scalar is a multiple of each atom on it,
clause (CU)). Let `T₁` be a string of pieces, a word `Lw`, along which the cut `e` reaches `e` itself.

* `PassedUnchanged Lw ξ`: a map `ξ` from the empty word into the letters of `T₁` is passed unchanged by every
  lift: `R_{U,T₁} (1_U ⊗ ξ) = ξ ⊗ 1_U` for every word `U` of lifts.
* `scalar_of_passedUnchanged`: for such a `ξ`, a bimodule map into the pieces of `T₁`, the closed map
  `ξ^* ξ` is the cut of the identity by a scalar of the whole lifts.
* `tpAlong_eq_self_of_passedUnchanged`: **the identity clause of Lemma 15.75**: if `ẽ = e` and a map `ξ` from
  `𝒩` into `T₁`, not zero on `e`, commutes with the two actions and is passed unchanged by every lift, then
  the transport along `T₁` is the identity on the maps of the lifts at `e`.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
  SymPlGH.Evaluation.Odd.Record.RecordDatum.WholeLifts
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}
  {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base}

variable (W rd) in
/-- **A map passed unchanged by every lift**: `R_{U,T₁} (1_U ⊗ ξ) = ξ ⊗ 1_U` for every word `U` of lifts,
`R_{U,T₁}` the passage of `U` through the string `T₁ = Lw` of pieces. -/
def PassedUnchanged (Lw : List (Fin p)) (ξ : R.OMap [] (Lw.map base)) : Prop :=
  ∀ U : List W.T, ocomp laws (W.rpassWord rd Lw U) (otensor laws (W.projWord U) ξ) =
    ocast R (u := [] ++ W.wword U) (by simp) rfl (otensor laws ξ (W.projWord U))

theorem oadj_ocast_cast {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v') (f : R.OMap u v) :
    oadj laws (ocast R hu hv f) = ocast R hv hu (oadj laws f) := by
  subst hu hv; rfl

theorem ocomp_ocast_cast {u v w u' w' : List (Fin R.letters)} (hu : u = u') (hw : w = w') (g : R.OMap v w)
    (f : R.OMap u v) :
    ocomp laws (ocast R rfl hw g) (ocast R hu rfl f) = ocast R hu hw (ocomp laws g f) := by
  subst hu hw; rfl

/-- **The closed square of a map passed unchanged commutes with every word of lifts**: for a bimodule map
`ξ` into the pieces of `T₁` that every lift passes unchanged, `1_U ⊗ ξ^* ξ = ξ^* ξ ⊗ 1_U`, because the
passage is isometric on `U ⊗ T₁`. -/
theorem otensor_gram_passedUnchanged (hW : W.Laws) (hR : W.ReaderLaws rd) (hrd : ∀ a, R.OBimod laws (rd a))
    {Lw : List (Fin p)} {ξ : R.OMap [] (Lw.map base)} (hξ : R.OBimod laws ξ)
    (hξT : ocomp laws (readerWord laws rd Lw) ξ = ξ) (hp : PassedUnchanged W rd Lw ξ) (U : List W.T) :
    otensor laws (W.projWord U) (ocomp laws (oadj laws ξ) ξ) =
      ocast R (u := [] ++ W.wword U) (v := [] ++ W.wword U) (by simp) (by simp)
        (otensor laws (ocomp laws (oadj laws ξ) ξ) (W.projWord U)) := by
  have hπ := obimod_projWord hW U
  have hΘ := obimod_readerWord_of laws hrd Lw
  set Y := otensor laws (W.projWord U) ξ with hYdef
  set P := W.passPhysWord U (Lw.map base) with hPdef
  set A := otensor laws (readerWord laws rd Lw) (oid laws (W.wword U)) with hAdef
  -- `Y` lies in the pieces and in the range of `U`
  have hY1 : ocomp laws (otensor laws (oid laws (W.wword U)) (readerWord laws rd Lw)) Y = Y := by
    rw [hYdef, otensor_ocomp_obimod laws _ _ _ _ hπ hΘ, ocomp_oid_left laws _ hπ.1, hξT]
  have hY2 : ocomp laws (otensor laws (W.projWord U) (oid laws (Lw.map base))) Y = Y := by
    rw [hYdef, otensor_ocomp_obimod laws _ _ _ _ hπ (obimod_oid laws _), projWord_idem hW,
      ocomp_oid_left laws _ hξ.1]
  -- the passage through the readers agrees with the cabled passage on `Y`
  have hPY : ocomp laws P Y = ocomp laws A (ocomp laws P Y) := by
    conv_lhs => rw [← hY1]
    rw [ocomp_assoc, hPdef, passPhysWord_readerWord hW hR hrd U Lw, ← ocomp_assoc]
  have hRY : ocomp laws (W.rpassWord rd Lw U) Y = ocomp laws P Y := by
    rw [rpassWord_eq hW hrd, ← ocomp_assoc, ← hAdef, ← hPdef, ← hPY]
  -- the cabled passage is isometric on the range of `U`
  have hPPY : ocomp laws (oadj laws P) (ocomp laws P Y) = Y := by
    conv_lhs => rw [← hY2]
    rw [ocomp_assoc laws P, ocomp_assoc, hPdef, passPhysWord_isom_proj hW U (Lw.map base), hY2]
  have hYY : ocomp laws (oadj laws Y) Y =
      ocomp laws (oadj laws (ocomp laws (W.rpassWord rd Lw U) Y)) (ocomp laws (W.rpassWord rd Lw U) Y) := by
    rw [hRY, oadj_ocomp, ← ocomp_assoc, hPPY]
  have hL : ocomp laws (oadj laws Y) Y = otensor laws (W.projWord U) (ocomp laws (oadj laws ξ) ξ) := by
    rw [hYdef, oadj_otensor laws _ _ hπ.2.2 hξ.2.1, oadj_projWord hW,
      otensor_ocomp_obimod laws _ _ _ _ hπ (obimod_oadj laws hξ), projWord_idem hW]
  have hC : ocomp laws (oadj laws (ocomp laws (W.rpassWord rd Lw U) Y)) (ocomp laws (W.rpassWord rd Lw U) Y) =
      ocast R (u := [] ++ W.wword U) (v := [] ++ W.wword U) (by simp) (by simp)
        (otensor laws (ocomp laws (oadj laws ξ) ξ) (W.projWord U)) := by
    rw [hYdef, hp U, oadj_ocast_cast, ocomp_ocast_cast, oadj_otensor laws _ _ hξ.2.2 hπ.2.1, oadj_projWord hW,
      otensor_ocomp_obimod laws _ _ _ _ hξ hπ, projWord_idem hW]
  rw [← hL, hYY, hC]

theorem heq_ocut_words {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v') (z : R.Reg → L.K)
    {f : R.OMap u v} {g : R.OMap u' v'} (h : HEq f g) : HEq (ocut R z f) (ocut R z g) := by
  subst hu hv; cases eq_of_heq h; rfl

theorem heq_projWord_single (hW : W.Laws) (t : W.T) : HEq (W.projWord [t]) (W.proj t) := by
  refine (heq_ocast _ _ _).trans ?_
  exact (heq_of_eq (otensor_oid_nil laws _ (hW.obimod_proj t).1)).trans (heq_ocast _ _ _)

/-- **The closed square of a map passed unchanged is a scalar**: for a bimodule map `ξ` into the pieces of
`T₁` that every lift passes unchanged, `ξ^* ξ` is the cut of the identity by a central element whose two
actions agree on every whole lift. -/
theorem scalar_of_passedUnchanged (hW : W.Laws) (hR : W.ReaderLaws rd) (hrd : ∀ a, R.OBimod laws (rd a))
    {Lw : List (Fin p)} {ξ : R.OMap [] (Lw.map base)} (hξ : R.OBimod laws ξ)
    (hξT : ocomp laws (readerWord laws rd Lw) ξ = ξ) (hp : PassedUnchanged W rd Lw ξ) :
    ∃ x, W.Scalar x ∧ ocomp laws (oadj laws ξ) ξ = ocut R x (oid laws []) := by
  have hg : R.OBimod laws (ocomp laws (oadj laws ξ) ξ) := obimod_ocomp (obimod_oadj laws hξ) hξ
  obtain ⟨x, hxc, hx⟩ := toReg_mem_centralMul laws _ hg
  have hfx := closed_eq_ocut laws hg hxc hx
  refine ⟨x, ⟨hxc, fun t => ?_⟩, hfx⟩
  have hK := otensor_gram_passedUnchanged hW hR hrd hξ hξT hp [t]
  rw [hfx] at hK
  have hπ := obimod_projWord hW [t]
  have hw : W.word t = W.wword [t] := by simp [WholeLifts.wword]
  have hpw := heq_projWord_single hW t
  have e1 : HEq (rcut laws x (W.proj t)) (otensor laws (W.projWord [t]) (ocut R x (oid laws []))) :=
    (heq_ocast _ _ _).trans (heq_otensor hw hw rfl rfl hpw.symm HEq.rfl)
  have e2 : HEq (ocut R x (W.proj t)) (otensor laws (ocut R x (oid laws [])) (W.projWord [t])) := by
    rw [otensor_ocut_left laws hxc, oid_nil_otensor laws _ hπ.1]
    exact heq_ocut_words hw hw x hpw.symm
  exact eq_of_heq (e2.trans (((heq_ocast _ _ _).symm.trans (heq_of_eq hK).symm).trans e1.symm))

theorem ocomp_projWord_of_neutral (hW : W.Laws) {U U' : List W.T} {f : R.OMap (W.wword U) (W.wword U')}
    (hf : W.NeutralMap f) : ocomp laws f (W.projWord U) = f := by
  conv_lhs => rw [← hf.2.1]
  rw [← ocomp_assoc, ← ocomp_assoc, projWord_idem hW, hf.2.1]

theorem projWord_ocomp_of_neutral (hW : W.Laws) {U U' : List W.T} {f : R.OMap (W.wword U) (W.wword U')}
    (hf : W.NeutralMap f) : ocomp laws (W.projWord U') f = f := by
  conv_lhs => rw [← hf.2.1]
  rw [ocomp_assoc, projWord_idem hW, hf.2.1]

/-- **Lemma 15.75, the identity clause**: let the cut `e` reach `e` itself along the string `T₁ = Lw`
(`ẽ = e`), and let `ξ` be a map from `𝒩` into `T₁` (a bimodule map from the empty word into the pieces
of `T₁`), not zero on `e`, that every lift passes unchanged. Then the transport along `T₁` is the
identity on the maps of the lifts at `e`. -/
theorem tpAlong_eq_self_of_passedUnchanged {Ch : W.LocalCharts rd} (hCh : Ch.Laws) (hW : W.Laws)
    (snake : R.Snake) (hR : W.ReaderLaws rd) (hrd : ∀ a, R.OBimod laws (rd a))
    (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a) (hra : ∀ a, oadj laws (rd a) = rd a) (hsplit : W.Split)
    {Lw : List (Fin p)} {e : W.Atom} (hee : W.trm rd e Lw = some e) {ξ : R.OMap [] (Lw.map base)}
    (hξ : R.OBimod laws ξ) (hξT : ocomp laws (readerWord laws rd Lw) ξ = ξ) (hp : PassedUnchanged W rd Lw ξ)
    (hξe : ocut R e.1 ξ ≠ 0) {U U' : List W.T} (g : R.OMap (W.wword U) (W.wword U')) (hg : W.NeutralAt e g) :
    tpAlong Ch Lw g = g := by
  obtain ⟨x, hxS, hfx⟩ := scalar_of_passedUnchanged hW hR hrd hξ hξT hp
  obtain ⟨c, hc⟩ := hsplit x hxS e
  have he := e.2
  -- the number `c` is not zero
  have hc0 : c ≠ 0 := by
    intro hc0
    rw [hc0, zero_smul] at hc
    have h1 : ocut R e.1 (ocomp laws (oadj laws ξ) ξ) = 0 := by
      rw [hfx, ocut_ocut laws, hc, ocut_zero_left]
    have hob : R.OBimod laws (ocut R e.1 (oadj laws ξ)) := obimod_ocut he.1.1 (obimod_oadj laws hξ)
    have h2 : ocomp laws (oadj laws (ocut R e.1 ξ)) (ocut R e.1 ξ) = ocut R e.1 (ocomp laws (oadj laws ξ) ξ) := by
      rw [oadj_ocut laws he.1.1 ξ hξ.2.1, he.2.1, ocomp_ocut_right laws he.1.1 _ _ hob.1 hob.2.1,
        ← ocut_ocomp, ocut_ocut laws, he.2.2.1]
    exact hξe (eq_zero_of_oadj_ocomp_eq_zero (obimod_ocut he.1.1 hξ).1 (h2.trans h1))
  -- the transport of `g`
  obtain ⟨h1, -⟩ := transport_along_string_core hCh hW snake hR hrd hri hra hee
  obtain ⟨hτ, hsq, -⟩ := h1 g hg
  set τ := tpAlong Ch Lw g with hτdef
  have hπ := obimod_projWord hW U
  have hπ' := obimod_projWord hW U'
  set E := ocomp laws (otensor laws (oid laws (Lw.map base)) τ)
    (ocomp laws (W.rpassWord rd Lw U) (otensor laws (W.projWord U) ξ)) with hE
  have hEτ : HEq E (otensor laws ξ τ) := by
    rw [hE, hp U]
    refine (heq_ocomp (by simp) rfl rfl HEq.rfl (heq_ocast _ _ _)).trans (heq_of_eq ?_)
    rw [otensor_ocomp_obimod laws _ _ _ _ hξ hτ.1.1, ocomp_oid_left laws _ hξ.1,
      ocomp_projWord_of_neutral hW hτ.1]
  have hsplitg : otensor laws g ξ = ocomp laws (otensor laws (W.projWord U') ξ) (otensor laws g (oid laws [])) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hg.1.1 hξ, projWord_ocomp_of_neutral hW hg.1, ocomp_oid_right]
  have hEg : HEq E (otensor laws ξ g) := by
    have e1 : E = ocomp laws (ocomp laws (W.rpassWord rd Lw U') (otensor laws (W.projWord U') ξ))
        (otensor laws g (oid laws [])) := by
      rw [hE, ocomp_assoc, ← hsq, ← ocomp_assoc, otensor_ocomp_obimod laws _ _ _ _ hπ (obimod_oid laws _),
        ocomp_projWord_of_neutral hW hg.1, ocomp_oid_left laws _ hξ.1, hsplitg, ocomp_assoc]
    rw [e1, hp U']
    refine (heq_ocomp (by simp) (by simp) rfl (heq_ocast _ _ _)
      ((heq_of_eq (otensor_oid_nil laws _ hg.1.1.1)).trans (heq_ocast _ _ _))).trans ?_
    refine (heq_ocomp rfl rfl rfl HEq.rfl (heq_of_eq (oid_nil_otensor laws g hg.1.1.1)).symm).trans
      (heq_of_eq ?_)
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) hπ', ocomp_oid_right,
      projWord_ocomp_of_neutral hW hg.1]
  have hT : otensor laws ξ τ = otensor laws ξ g := eq_of_heq (hEτ.symm.trans hEg)
  -- apply `ξ^* ⊗ 1`
  have hcap : ∀ f : R.OMap (W.wword U) (W.wword U'), R.OBimod laws f →
      ocomp laws (otensor laws (oadj laws ξ) (oid laws (W.wword U'))) (otensor laws ξ f) = ocut R x f := by
    intro f hf
    rw [otensor_ocomp_obimod laws _ _ _ _ hξ (obimod_oid laws _), ocomp_oid_left laws _ hf.1, hfx,
      otensor_ocut_left laws hxS.1, oid_nil_otensor laws _ hf.1]
  have hx' : ocut R x τ = ocut R x g := by
    rw [← hcap τ hτ.1.1, ← hcap g hg.1.1, hT]
  have hcut : ∀ f : R.OMap (W.wword U) (W.wword U'), ocut R e.1 f = f → ocut R e.1 (ocut R x f) = c • f := by
    intro f hf
    rw [ocut_ocut laws, hc, AtomDatum.ocut_smul_left', hf]
  have := hcut τ hτ.2
  rw [hx', hcut g hg.2] at this
  exact (smul_right_injective _ hc0 this).symm

end SymPlGH.Paper.Section15Steps
