module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapDeletion
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeActionLinear

@[expose] public section

attribute [local simp] Function.swap

/-!
# Contracting a genuine cap against a neutral state

Lemma 15.23 (on matching supports the cup and its adjoint give the positive projection up to a
scalar; the cap contracts its positions with its block spinor), read at an atom of the scalar algebra of the whole
lifts with the transport along the surviving word.

For a genuine cap on `[b, a]` between the surviving words `Lw` and `Rw` the physical cap is `J = Θ_L ⊗ σ ⊗ Θ_R`
(`capJ`). At an atom `e` from which `Lw` reaches the atom `k` where the Gram of the cup is `a₀`:

* `J^† J = a₀ Θ_{Lw Rw}` (`WholeLifts.capJ_adj_capJ`);
* `J J^† = a₀ act(z̃)`, `z̃` the placement between units of the transport along `Lw` of the normalized density
  `z = a₀⁻¹ k bend(σσ^†)` of the cap (`WholeLifts.capJ_capJ_adj`);
* `J act(y) = act(ι y) J` for every exterior state `y`, `ι y` its placement with the unit on the cap
  (`WholeLifts.capJ_act`);
* `z` is idempotent and of trace one at `k` (`WholeLifts.capDensity_stateMul`, `WholeLifts.capDensity_counit`);
* `J^† act(x) J = a₀ act(x')`, `x'` the middle trace of `x` against `z̃` (`WholeLifts.capJ_adj_act`); hence a density
  that is `c` times the action of a neutral state `x` at `e` contracts to `c a₀` times the action of `x'`, again
  neutral at `e` (`WholeLifts.capPrefix_step`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
variable {p : ℕ} {base : Fin p → Fin R.letters}

variable (laws) in
/-- **The physical cap of a genuine cap** between the surviving words `Lw` and `Rw`: `J = Θ_L ⊗ σ ⊗ Θ_R`. -/
def capJ (rd : R.PieceReaders base) (b a : Fin p) (hba : base a = R.dual (base b)) (Lw Rw : List (Fin p)) :
    R.OMap ((Lw ++ Rw).map base) ((Lw ++ [b, a] ++ Rw).map base) :=
  ocast R (by simp) (by simp)
    (otensor laws (otensor laws (readerWord laws rd Lw) (capState laws rd b a hba)) (readerWord laws rd Rw))

/-- The adjoint of a cast map composed with the cast map is the cast of the adjoint composed with
    the map. -/
theorem oadj_ocast_ocomp {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v') (f : R.OMap u v) :
    ocomp laws (oadj laws (ocast R hu hv f)) (ocast R hu hv f) = ocast R hu hu (ocomp laws (oadj laws f) f) := by
  subst hu hv
  rfl

/-- A cast map composed with the adjoint of the cast map is the cast of the map composed with its
    adjoint. -/
theorem ocast_ocomp_oadj {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v') (f : R.OMap u v) :
    ocomp laws (ocast R hu hv f) (oadj laws (ocast R hu hv f)) = ocast R hv hv (ocomp laws f (oadj laws f)) := by
  subst hu hv
  rfl

/-! ### Products under the cut by an atom -/

/-- Maps with equal cuts give equal cuts after composing on the right. -/
theorem ocut_ocomp_congr_left {u v w : List (Fin R.letters)} {z : R.Reg → L.K} {W₁ W₂ : R.OMap v w}
    (h : ocut R z W₁ = ocut R z W₂) (Y : R.OMap u v) : ocut R z (ocomp laws W₁ Y) = ocut R z (ocomp laws W₂ Y) := by
  rw [ocut_ocomp, h, ← ocut_ocomp]

/-- Maps with equal cuts give equal cuts after composing with a bimodule map on the left, for a central cut. -/
theorem ocut_ocomp_congr_right {u v w : List (Fin R.letters)} {z : R.Reg → L.K} (hz : R.IsCentral z)
    {X : R.OMap v w} (hX : R.OBimod laws X) {W₁ W₂ : R.OMap u v} (h : ocut R z W₁ = ocut R z W₂) :
    ocut R z (ocomp laws X W₁) = ocut R z (ocomp laws X W₂) := by
  rw [← ocomp_ocut_right laws hz _ _ hX.1 hX.2.1, h, ocomp_ocut_right laws hz _ _ hX.1 hX.2.1]

namespace WholeLifts

variable {W : R.WholeLifts laws} {rd : R.PieceReaders base}

/-! ### The cap against its adjoint -/

section Contraction

variable (hrb : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
  (hra : ∀ a, oadj laws (rd a) = rd a)

include hrb hri hra in
/-- **`J^† J = a₀ Θ`** at an atom `e` from which the surviving word before the cap reaches the atom `k` where the Gram
of the cap is `a₀`. -/
theorem capJ_adj_capJ (b a : Fin p) (hba : base a = R.dual (base b)) (e k : W.Atom) (Lw Rw : List (Fin p))
    (hek : W.trm rd e Lw = some k) (a₀ : L.K)
    (hgram : ocut R k.1 (ocomp laws (oadj laws (capState laws rd b a hba)) (capState laws rd b a hba)) =
      a₀ • ocut R k.1 (oid laws [])) :
    ocut R e.1 (ocomp laws (oadj laws (capJ laws rd b a hba Lw Rw)) (capJ laws rd b a hba Lw Rw)) =
      a₀ • ocut R e.1 (readerWord laws rd (Lw ++ Rw)) := by
  have hΘL := obimod_readerWord_of laws hrb Lw
  have hΘR := obimod_readerWord_of laws hrb Rw
  have hσ := obimod_capState hrb b a hba
  have he1 : R.IsCentral e.1 := e.2.1.1
  have hk1 : R.IsCentral k.1 := k.2.1.1
  have hX : R.OBimod laws (ocomp laws (oadj laws (capState laws rd b a hba)) (capState laws rd b a hba)) :=
    obimod_ocomp (obimod_oadj laws hσ) hσ
  unfold capJ
  rw [oadj_ocast_ocomp, oadj_otensor laws _ _ (obimod_otensor hΘL hσ).2.2 hΘR.2.1,
    oadj_otensor laws _ _ hΘL.2.2 hσ.2.1, oadj_readerWord_of hrb hra, oadj_readerWord_of hrb hra,
    otensor_ocomp_obimod laws _ _ _ _ (obimod_otensor hΘL hσ) hΘR,
    otensor_ocomp_obimod laws _ _ _ _ hΘL (obimod_oadj laws hσ),
    readerWord_idem_of laws hrb hri, readerWord_idem_of laws hrb hri,
    ocut_ocast, ← otensor_ocut_left laws he1, ← otensor_ocut_left laws he1, W.trm_some rd e Lw k hek,
    otensor_rcut_left laws hk1 _ _ hX.1, hgram, otensor_smul_right, otensor_smul_left, ocast_smul,
    ← otensor_rcut_left laws hk1 _ _ (obimod_oid laws []).1, ← W.trm_some rd e Lw k hek,
    otensor_ocut_left laws he1, otensor_ocut_left laws he1, ← ocut_ocast]
  congr 2
  exact eq_of_heq ((heq_ocast _ _ _).trans ((heq_otensor (List.append_nil _) (List.append_nil _) rfl rfl
    ((heq_of_eq (otensor_oid_nil laws _ hΘL.1)).trans (heq_ocast _ _ _)) HEq.rfl).trans
    (readerWord_append (laws := laws) rd Lw Rw).symm))

end Contraction

/-! ### The normalized density of a cap -/

variable (W) in
/-- **The density of a cap, normalized at an atom**: `z = a₀⁻¹ k bend_M(σσ^†)`. -/
def capDensity (Ch : W.LocalCharts rd) (b a : Fin p) (hba : base a = R.dual (base b)) (k : W.Atom) (a₀ : L.K) :
    R.OMap [] (W.wword ([b, a].map Ch.ty)) :=
  a₀⁻¹ • ocut R k.1 (W.bend Ch [b, a] (ocomp laws (capState laws rd b a hba) (oadj laws (capState laws rd b a hba))))

/-- The cut at an atom fixes the cap density at that atom. -/
theorem capDensity_ocut (Ch : W.LocalCharts rd) (b a : Fin p) (hba : base a = R.dual (base b)) (k : W.Atom)
    (a₀ : L.K) : ocut R k.1 (W.capDensity Ch b a hba k a₀) = W.capDensity Ch b a hba k a₀ := by
  unfold capDensity
  rw [ocut_smul, ocut_ocut laws, k.2.2.2.1]

section Density

variable {Ch : W.LocalCharts rd} (hW : W.Laws) (hC : Ch.Laws) (hRd : W.ReaderLaws rd)
  (hrb : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
  (hra : ∀ a, oadj laws (rd a) = rd a) (snake : R.Snake) (hw3 : W3Facts Ch)

include hrb hri hra in
/-- The genuine cup of the cap times its adjoint is fixed by the readers. -/
theorem readerWord_capState_adj (b a : Fin p) (hba : base a = R.dual (base b)) :
    ocomp laws (readerWord laws rd [b, a])
        (ocomp laws (ocomp laws (capState laws rd b a hba) (oadj laws (capState laws rd b a hba)))
          (readerWord laws rd [b, a])) =
      ocomp laws (capState laws rd b a hba) (oadj laws (capState laws rd b a hba)) := by
  have h := congrArg (oadj laws) (readerWord_capState hrb hri b a hba)
  rw [oadj_ocomp, oadj_readerWord_of hrb hra] at h
  simp only [ocomp_assoc]
  rw [readerWord_capState hrb hri b a hba, ← ocomp_assoc, h]

include hW hRd hrb hri hra hw3 in
/-- **The normalized density of a cap is neutral**: the bend of `σσ^†`, a reader-fixed bimodule map that every whole
type passes, cut by the atom and scaled. -/
theorem capDensity_neutral (b a : Fin p) (hba : base a = R.dual (base b)) (k : W.Atom) (a₀ : L.K) :
    W.NeutralMap (U := []) (W.capDensity Ch b a hba k a₀) := by
  have hσ := obimod_capState hrb b a hba
  have hB : R.OBimod laws (ocomp laws (capState laws rd b a hba) (oadj laws (capState laws rd b a hba))) :=
    obimod_ocomp hσ (obimod_oadj laws hσ)
  unfold capDensity
  exact neutralMap_smul _ (neutralMap_ocut hW k.2.1 (hw3.neutralMap_bend [b, a] hB
    (readerWord_capState_adj hrb hri hra b a hba) (fun t => passPhys_capState_density hW hRd hrb t b a hba)))

include hW hC hRd hrb hri hra snake hw3 in
/-- **`J J^† = a₀ act(z̃)`** at an atom `e` from which the surviving word before the cap reaches the atom `k`: the
placed transport `z̃ = u_L ⊗ τ_L z ⊗ u_R` of the normalized density `z` of the cap acts as `J J^† / a₀`, by the gap
law of the action. -/
theorem capJ_capJ_adj (b a : Fin p) (hba : base a = R.dual (base b)) (e k : W.Atom) (Lw Rw : List (Fin p))
    (hek : W.trm rd e Lw = some k) (a₀ : L.K) (ha₀ : a₀ ≠ 0) :
    ocut R e.1 (ocomp laws (capJ laws rd b a hba Lw Rw) (oadj laws (capJ laws rd b a hba Lw Rw))) =
      a₀ • ocut R e.1 (W.act Ch (Lw ++ [b, a] ++ Rw)
        (W.placeMidP Ch.ty Lw [b, a] Rw (transportPath Ch Lw (U := []) (W.capDensity Ch b a hba k a₀)))) := by
  have hz := capDensity_neutral hW hRd hrb hri hra hw3 b a hba k a₀
  have hΘL := obimod_readerWord_of laws hrb Lw
  have hΘR := obimod_readerWord_of laws hrb Rw
  have hσ := obimod_capState hrb b a hba
  have hB : R.OBimod laws (ocomp laws (capState laws rd b a hba) (oadj laws (capState laws rd b a hba))) :=
    obimod_ocomp hσ (obimod_oadj laws hσ)
  have he1 : R.IsCentral e.1 := e.2.1.1
  have hk1 : R.IsCentral k.1 := k.2.1.1
  have hact : W.act Ch [b, a] (W.capDensity Ch b a hba k a₀) =
      a₀⁻¹ • ocut R k.1 (ocomp laws (capState laws rd b a hba) (oadj laws (capState laws rd b a hba))) := by
    unfold capDensity
    rw [act_smul, act_bend_ocut hW hC hRd hrb snake [b, a] hk1 hB (readerWord_capState_adj hrb hri hra b a hba)]
  rw [hw3.act_gap Lw [b, a] Rw hek hz (capDensity_ocut Ch b a hba k a₀), hact, otensor_smul_right,
    otensor_smul_left, ocast_smul, ocut_smul, smul_smul, mul_inv_cancel₀ ha₀, one_smul]
  unfold capJ
  rw [ocast_ocomp_oadj, oadj_otensor laws _ _ (obimod_otensor hΘL hσ).2.2 hΘR.2.1,
    oadj_otensor laws _ _ hΘL.2.2 hσ.2.1, oadj_readerWord_of hrb hra, oadj_readerWord_of hrb hra,
    otensor_ocomp_obimod laws _ _ _ _ (obimod_otensor hΘL (obimod_oadj laws hσ)) hΘR,
    otensor_ocomp_obimod laws _ _ _ _ hΘL hσ,
    readerWord_idem_of laws hrb hri, readerWord_idem_of laws hrb hri]
  rw [ocut_ocast, ocut_ocast, ← otensor_ocut_left laws he1, ← otensor_ocut_left laws he1,
    ← otensor_ocut_left laws he1, ← otensor_ocut_left laws he1, W.trm_some rd e Lw k hek,
    otensor_rcut_left laws hk1 _ _ hB.1, otensor_rcut_left laws hk1 _ _ (obimod_ocut hk1 hB).1,
    ocut_ocut laws, k.2.2.2.1]

include hW hRd hrb hri hw3 in
/-- **`J act(y) = act(ι y) J`** for every exterior state `y`: the exterior gap law at the genuine cup, which every
whole word passes. -/
theorem capJ_act (b a : Fin p) (hba : base a = R.dual (base b)) (Lw Rw : List (Fin p))
    {y : R.OMap [] (W.wword ((Lw ++ Rw).map Ch.ty))} (hy : R.OBimod laws y) :
    ocomp laws (W.act Ch (Lw ++ [b, a] ++ Rw) (W.placeExtP Ch.ty Lw [b, a] Rw y)) (capJ laws rd b a hba Lw Rw) =
      ocomp laws (capJ laws rd b a hba Lw Rw) (W.act Ch (Lw ++ Rw) y) :=
  hw3.act_placeExt_comm Lw [b, a] Rw (obimod_capState hrb b a hba) (passCap_eq hW hRd hrb hri b a hba) hy

include hW hC hRd hrb hri hra snake in
/-- **The action of the normalized density of a cap** on the cap: `act z = a₀⁻¹ k σσ^†`. -/
theorem act_capDensity (b a : Fin p) (hba : base a = R.dual (base b)) (k : W.Atom) (a₀ : L.K) :
    W.act Ch [b, a] (W.capDensity Ch b a hba k a₀) =
      a₀⁻¹ • ocut R k.1 (ocomp laws (capState laws rd b a hba) (oadj laws (capState laws rd b a hba))) := by
  have hσ := obimod_capState hrb b a hba
  have hB : R.OBimod laws (ocomp laws (capState laws rd b a hba) (oadj laws (capState laws rd b a hba))) :=
    obimod_ocomp hσ (obimod_oadj laws hσ)
  unfold capDensity
  rw [act_smul, act_bend_ocut hW hC hRd hrb snake [b, a] k.2.1.1 hB (readerWord_capState_adj hrb hri hra b a hba)]

end Density

/-! ### The contraction of a neutral state -/

section Contract

variable {Ch : W.LocalCharts rd} (hW : W.Laws) (hC : Ch.Laws) (hRd : W.ReaderLaws rd)
  (hrb : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
  (hra : ∀ a, oadj laws (rd a) = rd a) (snake : R.Snake) (hb : R.StandardBends)
  (hlsupp : ∀ (a : Fin p) (e : W.Atom), W.reach rd a e ≠ none → R.prod e.1 (Ch.leftSupp a) = e.1)
  (hT : TransportFacts Ch) (hw3 : W3Facts Ch) {z : R.Reg → L.K} (hrf : ReadingFacts Ch z)

omit hW hC hRd hrb hri hra snake hb hlsupp hT hw3 hrf in
/-- The square of the cut density `k σσ^†` is `a₀` times it. -/
theorem ocomp_ocut_capState_density (hrb : ∀ a, R.OBimod laws (rd a)) (b a : Fin p) (hba : base a = R.dual (base b))
    (k : W.Atom) (a₀ : L.K)
    (hgram : ocut R k.1 (ocomp laws (oadj laws (capState laws rd b a hba)) (capState laws rd b a hba)) =
      a₀ • ocut R k.1 (oid laws [])) :
    ocomp laws (ocut R k.1 (ocomp laws (capState laws rd b a hba) (oadj laws (capState laws rd b a hba))))
        (ocut R k.1 (ocomp laws (capState laws rd b a hba) (oadj laws (capState laws rd b a hba)))) =
      a₀ • ocut R k.1 (ocomp laws (capState laws rd b a hba) (oadj laws (capState laws rd b a hba))) := by
  have hσ := obimod_capState hrb b a hba
  have hσa := obimod_oadj laws hσ
  have hk1 : R.IsCentral k.1 := k.2.1.1
  have hB : R.OBimod laws (ocomp laws (capState laws rd b a hba) (oadj laws (capState laws rd b a hba))) :=
    obimod_ocomp hσ hσa
  have e1 : ocomp laws (ocomp laws (capState laws rd b a hba) (oadj laws (capState laws rd b a hba)))
      (ocomp laws (capState laws rd b a hba) (oadj laws (capState laws rd b a hba))) =
      ocomp laws (capState laws rd b a hba)
        (ocomp laws (ocomp laws (oadj laws (capState laws rd b a hba)) (capState laws rd b a hba))
          (oadj laws (capState laws rd b a hba))) := by
    simp only [ocomp_assoc]
  have e2 : ocut R k.1 (ocomp laws (capState laws rd b a hba)
        (ocomp laws (ocomp laws (oadj laws (capState laws rd b a hba)) (capState laws rd b a hba))
          (oadj laws (capState laws rd b a hba)))) =
      a₀ • ocut R k.1 (ocomp laws (capState laws rd b a hba) (oadj laws (capState laws rd b a hba))) := by
    rw [← ocomp_ocut_right laws hk1 _ _ hσ.1 hσ.2.1, ocut_ocomp, hgram, ocomp_smul_left, ocomp_smul_right,
      ← ocut_ocomp, ocomp_oid_left laws _ hσa.1, ocomp_ocut_right laws hk1 _ _ hσ.1 hσ.2.1]
  rw [← ocut_ocomp, ocomp_ocut_right laws hk1 _ _ hB.1 hB.2.1, ocut_ocut laws, k.2.2.2.1, e1, e2]

include hW hC hRd hrb hri hra snake hlsupp hw3 hrf in
/-- **The normalized density of a cap is idempotent** at the atom it returns to. -/
theorem capDensity_stateMul (b a : Fin p) (hba : base a = R.dual (base b)) (k : W.Atom)
    (hret : W.trm rd k [b, a] = some k) (a₀ : L.K) (ha₀ : a₀ ≠ 0)
    (hgram : ocut R k.1 (ocomp laws (oadj laws (capState laws rd b a hba)) (capState laws rd b a hba)) =
      a₀ • ocut R k.1 (oid laws [])) :
    W.stateMul _ (W.capDensity Ch b a hba k a₀) (W.capDensity Ch b a hba k a₀) = W.capDensity Ch b a hba k a₀ := by
  have hzN : W.NeutralAt k (U := []) (W.capDensity Ch b a hba k a₀) :=
    ⟨capDensity_neutral hW hRd hrb hri hra hw3 b a hba k a₀, capDensity_ocut Ch b a hba k a₀⟩
  have hzzN := hrf.neutralAt_stateMul k hzN hzN
  have h1 : ocut R k.1 (W.act Ch [b, a] (W.stateMul _ (W.capDensity Ch b a hba k a₀) (W.capDensity Ch b a hba k a₀))) =
      ocut R k.1 (W.act Ch [b, a] (W.capDensity Ch b a hba k a₀)) := by
    rw [hw3.act_stateMul [b, a] hret hzN hzN, act_capDensity hW hC hRd hrb hri hra snake, ocomp_smul_left,
      ocomp_smul_right, ocomp_ocut_capState_density hrb b a hba k a₀ hgram, smul_smul, smul_smul,
      show a₀⁻¹ * a₀⁻¹ * a₀ = a₀⁻¹ by field_simp]
  have h2 := act_inj hW hC hrb snake hri hlsupp [b, a] hret hzzN.1 hzN.1 h1
  exact hzzN.2.symm.trans (h2.trans hzN.2)

include hW hC hRd hrb hri hra snake hb hlsupp hw3 in
/-- **The normalized density of a cap has trace one** at the atom it returns to: `u^† z = 1_k`. -/
theorem capDensity_counit (b a : Fin p) (hba : base a = R.dual (base b)) (k : W.Atom)
    (hret : W.trm rd k [b, a] = some k) (a₀ : L.K) (ha₀ : a₀ ≠ 0)
    (hgram : ocut R k.1 (ocomp laws (oadj laws (capState laws rd b a hba)) (capState laws rd b a hba)) =
      a₀ • ocut R k.1 (oid laws [])) :
    ocomp laws (oadj laws (W.unitWord ([b, a].map Ch.ty))) (W.capDensity Ch b a hba k a₀) =
      ocut R k.1 (oid laws []) := by
  have hσ := obimod_capState hrb b a hba
  have hk1 : R.IsCentral k.1 := k.2.1.1
  have hzN := capDensity_neutral hW hRd hrb hri hra hw3 b a hba k a₀
  have hua := obimod_oadj laws (obimod_unitWord hW ([b, a].map Ch.ty))
  have h := bendTrace_act hW hC hrb snake hri hra hlsupp [b, a] hret hzN
  rw [act_capDensity hW hC hRd hrb hri hra snake, bendTrace_smul, bendTrace_ocut laws hk1,
    ← oadj_ocomp_self_eq_bendTrace laws snake hb _ hσ, ocut_smul, ocut_ocut laws, k.2.2.2.1, hgram, smul_smul,
    inv_mul_cancel₀ ha₀, one_smul, ← ocomp_ocut_right laws hk1 _ _ hua.1 hua.2.1, capDensity_ocut] at h
  exact h.symm

include hrb hri in
/-- The readers of the surviving word fix the cap on its input. -/
theorem capJ_readerWord (b a : Fin p) (hba : base a = R.dual (base b)) (Lw Rw : List (Fin p)) :
    ocomp laws (capJ laws rd b a hba Lw Rw) (readerWord laws rd (Lw ++ Rw)) = capJ laws rd b a hba Lw Rw := by
  have hΘL := obimod_readerWord_of laws hrb Lw
  have hΘR := obimod_readerWord_of laws hrb Rw
  have hσ := obimod_capState hrb b a hba
  have hR : ocast R (u := (Lw ++ Rw).map base) (v := (Lw ++ Rw).map base)
      (u' := (Lw.map base ++ []) ++ Rw.map base) (v' := (Lw.map base ++ []) ++ Rw.map base) (by simp) (by simp)
      (readerWord laws rd (Lw ++ Rw)) =
      otensor laws (otensor laws (readerWord laws rd Lw) (oid laws [])) (readerWord laws rd Rw) :=
    eq_of_heq ((heq_ocast _ _ _).trans ((readerWord_append (laws := laws) rd Lw Rw).trans
      (heq_otensor (List.append_nil _).symm (List.append_nil _).symm rfl rfl
        ((heq_ocast _ _ _).symm.trans (heq_of_eq (otensor_oid_nil laws _ hΘL.1)).symm) HEq.rfl)))
  have hcast : ∀ {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v') (X : R.OMap u v)
      (Y : R.OMap u' u'),
      ocomp laws (ocast R hu hv X) Y = ocast R hu hv (ocomp laws X (ocast R hu.symm hu.symm Y)) := by
    intro u v u' v' hu hv X Y
    subst hu hv
    rfl
  unfold capJ
  rw [hcast, hR, otensor_ocomp_obimod laws _ _ _ _ (obimod_otensor hΘL (obimod_oid laws [])) hΘR,
    otensor_ocomp_obimod laws _ _ _ _ hΘL hσ, readerWord_idem_of laws hrb hri, readerWord_idem_of laws hrb hri,
    ocomp_oid_right]

include hrb hri hra in
/-- The readers of the surviving word fix the adjoint of the cap on its output. -/
theorem readerWord_capJ_adj (b a : Fin p) (hba : base a = R.dual (base b)) (Lw Rw : List (Fin p)) :
    ocomp laws (readerWord laws rd (Lw ++ Rw)) (oadj laws (capJ laws rd b a hba Lw Rw)) =
      oadj laws (capJ laws rd b a hba Lw Rw) := by
  have h := congrArg (oadj laws) (capJ_readerWord hrb hri b a hba Lw Rw)
  rwa [oadj_ocomp, oadj_readerWord_of hrb hra] at h

include hW hC hRd hrb hri hra snake hb hlsupp hT hw3 hrf in
/-- **`J^† act(x) J = a₀ act(x')`** at an atom `e` from which the word with the cap and the word without it are live,
`x'` the middle trace of `x` against the placed transported density of the cap: by `J J^† = a₀ act(z̃)`,
`J act(y) = act(ι y) J`, `J^† J = a₀` and the compression `z̃ x z̃ = (ι x') z̃` of the reading. -/
theorem capJ_adj_act (b a : Fin p) (hba : base a = R.dual (base b)) (e k f f' : W.Atom) (Lw Rw : List (Fin p))
    (hez : R.prod e.1 z = e.1) (hek : W.trm rd e Lw = some k) (hret : W.trm rd k [b, a] = some k)
    (hlive : W.trm rd e (Lw ++ [b, a] ++ Rw) = some f) (hlive' : W.trm rd e (Lw ++ Rw) = some f')
    (a₀ : L.K) (ha₀ : a₀ ≠ 0)
    (hgram : ocut R k.1 (ocomp laws (oadj laws (capState laws rd b a hba)) (capState laws rd b a hba)) =
      a₀ • ocut R k.1 (oid laws []))
    {x : R.OMap [] (W.wword ((Lw ++ [b, a] ++ Rw).map Ch.ty))} (hx : W.NeutralAt e (U := []) x) :
    ocut R e.1 (ocomp laws (oadj laws (capJ laws rd b a hba Lw Rw))
        (ocomp laws (W.act Ch (Lw ++ [b, a] ++ Rw) x) (capJ laws rd b a hba Lw Rw))) =
      a₀ • ocut R e.1 (W.act Ch (Lw ++ Rw) (W.midTraceP Ch.ty Lw [b, a] Rw
        (transportPath Ch Lw (U := []) (W.capDensity Ch b a hba k a₀)) x)) := by
  have he1 : R.IsCentral e.1 := e.2.1.1
  have hσ := obimod_capState hrb b a hba
  have hΘ := obimod_readerWord_of laws hrb (Lw ++ Rw)
  have hJ : R.OBimod laws (capJ laws rd b a hba Lw Rw) := obimod_ocast _ _ (obimod_otensor (obimod_otensor
    (obimod_readerWord_of laws hrb Lw) hσ) (obimod_readerWord_of laws hrb Rw))
  have hJt := obimod_oadj laws hJ
  -- the transported density: neutral at `e`, idempotent, of trace one
  have hzN : W.NeutralAt k (U := []) (W.capDensity Ch b a hba k a₀) :=
    ⟨capDensity_neutral hW hRd hrb hri hra hw3 b a hba k a₀, capDensity_ocut Ch b a hba k a₀⟩
  obtain ⟨hyN, hye, -⟩ := hT.spec Lw hek hzN.1 hzN.2
  have hy : W.NeutralAt e (U := []) (transportPath Ch Lw (U := []) (W.capDensity Ch b a hba k a₀)) := ⟨hyN, hye⟩
  have hyy : W.stateMul _ (transportPath Ch Lw (U := []) (W.capDensity Ch b a hba k a₀))
      (transportPath Ch Lw (U := []) (W.capDensity Ch b a hba k a₀)) =
      transportPath Ch Lw (U := []) (W.capDensity Ch b a hba k a₀) := by
    rw [← hrf.transport_stateMul Lw hek hzN hzN,
      capDensity_stateMul hW hC hRd hrb hri hra snake hlsupp hw3 hrf b a hba k hret a₀ ha₀ hgram]
  have hyt : ocomp laws (oadj laws (W.unitWord ([b, a].map Ch.ty)))
      (transportPath Ch Lw (U := []) (W.capDensity Ch b a hba k a₀)) = ocut R e.1 (oid laws []) := by
    rw [hrf.transport_counit Lw hek hzN,
      capDensity_counit hW hC hRd hrb hri hra snake hb hlsupp hw3 b a hba k hret a₀ ha₀ hgram,
      hrf.transport_cut Lw hek]
  have hcomp := hrf.compress e hez Lw [b, a] Rw hy hyy hyt hx
  have hztN := hrf.neutralAt_placeMid e Lw [b, a] Rw hy
  have hx'N := hrf.neutralAt_midTrace e Lw [b, a] Rw hy hx
  have hixN := hrf.neutralAt_placeExt e Lw [b, a] Rw hx'N
  have hztxN := hrf.neutralAt_stateMul e hztN hx
  have hAx := obimod_act hW hC (Lw ++ [b, a] ++ Rw) hx.1.1
  have hAix := obimod_act hW hC (Lw ++ [b, a] ++ Rw) hixN.1.1
  have hAx' := obimod_act hW hC (Lw ++ Rw) hx'N.1.1
  -- the facts at `e`
  have F1 := capJ_adj_capJ hrb hri hra b a hba e k Lw Rw hek a₀ hgram
  have F2 := capJ_capJ_adj hW hC hRd hrb hri hra snake hw3 b a hba e k Lw Rw hek a₀ ha₀
  have F3 := capJ_act hW hRd hrb hri hw3 b a hba Lw Rw hx'N.1.1
  have F4a := hw3.act_stateMul (Lw ++ [b, a] ++ Rw) hlive hztxN hztN
  have F4b := hw3.act_stateMul (Lw ++ [b, a] ++ Rw) hlive hztN hx
  have F4c := hw3.act_stateMul (Lw ++ [b, a] ++ Rw) hlive hixN hztN
  have hJΘ := capJ_readerWord hrb hri b a hba Lw Rw
  have hΘJt := readerWord_capJ_adj hrb hri hra b a hba Lw Rw
  rw [← ocut_smul] at F1 F2
  set J := capJ laws rd b a hba Lw Rw with hJdef
  set y := transportPath Ch Lw (U := []) (W.capDensity Ch b a hba k a₀) with hydef
  set zt := W.placeMidP Ch.ty Lw [b, a] Rw y with hztdef
  set x' := W.midTraceP Ch.ty Lw [b, a] Rw y x with hx'def
  set ix := W.placeExtP Ch.ty Lw [b, a] Rw x' with hixdef
  -- the cap is fixed by the placed density on both sides
  have L2 : ocut R e.1 J = ocut R e.1 (ocomp laws (W.act Ch (Lw ++ [b, a] ++ Rw) zt) J) := by
    have h1 : ocut R e.1 (ocomp laws J (ocomp laws (oadj laws J) J)) = a₀ • ocut R e.1 J := by
      rw [ocut_ocomp_congr_right he1 hJ F1, ocomp_smul_right, ocut_smul, hJΘ]
    have h2 : ocut R e.1 (ocomp laws J (ocomp laws (oadj laws J) J)) =
        a₀ • ocut R e.1 (ocomp laws (W.act Ch (Lw ++ [b, a] ++ Rw) zt) J) := by
      rw [ocomp_assoc, ocut_ocomp_congr_left F2, ocomp_smul_left, ocut_smul]
    exact smul_right_injective _ ha₀ (h1.symm.trans h2)
  have L1 : ocut R e.1 (oadj laws J) =
      ocut R e.1 (ocomp laws (oadj laws J) (W.act Ch (Lw ++ [b, a] ++ Rw) zt)) := by
    have h1 : ocut R e.1 (ocomp laws (ocomp laws (oadj laws J) J) (oadj laws J)) =
        a₀ • ocut R e.1 (oadj laws J) := by
      rw [ocut_ocomp_congr_left F1, ocomp_smul_left, ocut_smul, hΘJt]
    have h2 : ocut R e.1 (ocomp laws (ocomp laws (oadj laws J) J) (oadj laws J)) =
        a₀ • ocut R e.1 (ocomp laws (oadj laws J) (W.act Ch (Lw ++ [b, a] ++ Rw) zt)) := by
      rw [← ocomp_assoc, ocut_ocomp_congr_right he1 hJt F2, ocomp_smul_right, ocut_smul]
    exact smul_right_injective _ ha₀ (h1.symm.trans h2)
  -- the product of the actions of the placed density, the state and the placed density
  have hprod1 : ocut R e.1 (W.act Ch (Lw ++ [b, a] ++ Rw) (W.stateMul _ (W.stateMul _ zt x) zt)) =
      ocut R e.1 (ocomp laws (ocomp laws (W.act Ch (Lw ++ [b, a] ++ Rw) zt) (W.act Ch (Lw ++ [b, a] ++ Rw) x))
        (W.act Ch (Lw ++ [b, a] ++ Rw) zt)) := by
    rw [F4a, ocut_ocomp, F4b, ← ocut_ocomp]
  have hprod : ocut R e.1 (ocomp laws (W.act Ch (Lw ++ [b, a] ++ Rw) zt)
      (ocomp laws (W.act Ch (Lw ++ [b, a] ++ Rw) x) (W.act Ch (Lw ++ [b, a] ++ Rw) zt))) =
      ocut R e.1 (ocomp laws (W.act Ch (Lw ++ [b, a] ++ Rw) ix) (W.act Ch (Lw ++ [b, a] ++ Rw) zt)) := by
    rw [ocomp_assoc, ← hprod1, hcomp, F4c]
  -- the readers fix the action of the middle trace
  have hΘA : ocut R e.1 (ocomp laws (readerWord laws rd (Lw ++ Rw)) (W.act Ch (Lw ++ Rw) x')) =
      ocut R e.1 (W.act Ch (Lw ++ Rw) x') := by
    have h6 : ocut R e.1 (ocomp laws (readerWord laws rd (Lw ++ Rw))
        (ocomp laws (W.act Ch (Lw ++ Rw) x') (readerWord laws rd (Lw ++ Rw)))) =
        ocut R e.1 (W.act Ch (Lw ++ Rw) x') := by
      rw [← act_bend hW hC hRd hrb snake (Lw ++ Rw) hAx', ← act_ocut hW hC _ he1,
        bend_act_live hW hC hrb snake hri hlsupp (Lw ++ Rw) hlive' hx'N.1, act_ocut hW hC _ he1]
    rw [← h6, ocut_ocomp_congr_right he1 hΘ h6.symm, ocomp_assoc, readerWord_idem_of laws hrb hri]
  calc _ = ocut R e.1 (ocomp laws (oadj laws J) (ocomp laws (W.act Ch (Lw ++ [b, a] ++ Rw) x)
        (ocomp laws (W.act Ch (Lw ++ [b, a] ++ Rw) zt) J))) :=
        ocut_ocomp_congr_right he1 hJt (ocut_ocomp_congr_right he1 hAx L2)
    _ = ocut R e.1 (ocomp laws (ocomp laws (oadj laws J) (W.act Ch (Lw ++ [b, a] ++ Rw) zt))
        (ocomp laws (W.act Ch (Lw ++ [b, a] ++ Rw) x) (ocomp laws (W.act Ch (Lw ++ [b, a] ++ Rw) zt) J))) :=
        ocut_ocomp_congr_left L1 _
    _ = ocut R e.1 (ocomp laws (oadj laws J) (ocomp laws (ocomp laws (W.act Ch (Lw ++ [b, a] ++ Rw) zt)
        (ocomp laws (W.act Ch (Lw ++ [b, a] ++ Rw) x) (W.act Ch (Lw ++ [b, a] ++ Rw) zt))) J)) := by
        simp only [ocomp_assoc]
    _ = ocut R e.1 (ocomp laws (oadj laws J) (ocomp laws (ocomp laws (W.act Ch (Lw ++ [b, a] ++ Rw) ix)
        (W.act Ch (Lw ++ [b, a] ++ Rw) zt)) J)) :=
        ocut_ocomp_congr_right he1 hJt (ocut_ocomp_congr_left hprod _)
    _ = ocut R e.1 (ocomp laws (oadj laws J) (ocomp laws (W.act Ch (Lw ++ [b, a] ++ Rw) ix)
        (ocomp laws (W.act Ch (Lw ++ [b, a] ++ Rw) zt) J))) := by
        rw [ocomp_assoc laws (W.act Ch (Lw ++ [b, a] ++ Rw) ix)]
    _ = ocut R e.1 (ocomp laws (oadj laws J) (ocomp laws (W.act Ch (Lw ++ [b, a] ++ Rw) ix) J)) :=
        ocut_ocomp_congr_right he1 hJt (ocut_ocomp_congr_right he1 hAix L2.symm)
    _ = ocut R e.1 (ocomp laws (ocomp laws (oadj laws J) J) (W.act Ch (Lw ++ Rw) x')) := by
        rw [F3, ocomp_assoc]
    _ = a₀ • ocut R e.1 (ocomp laws (readerWord laws rd (Lw ++ Rw)) (W.act Ch (Lw ++ Rw) x')) := by
        rw [ocut_ocomp_congr_left F1, ocomp_smul_left, ocut_smul]
    _ = _ := by rw [hΘA]

include hW hC hRd hrb hri hra snake hb hlsupp hT hw3 hrf in
/-- **One cap of a prefix**: if the density `D` on the word with the cap is, at `e`, `c` times the action of a neutral
state `x` at `e`, then contracting the cap gives, at `e`, `c a₀` times the action of the middle trace `x'` of `x`
against the placed transported density of the cap, and `x'` is neutral at `e`. -/
theorem capPrefix_step (b a : Fin p) (hba : base a = R.dual (base b)) (e k f f' : W.Atom) (Lw Rw : List (Fin p))
    (hez : R.prod e.1 z = e.1) (hek : W.trm rd e Lw = some k) (hret : W.trm rd k [b, a] = some k)
    (hlive : W.trm rd e (Lw ++ [b, a] ++ Rw) = some f) (hlive' : W.trm rd e (Lw ++ Rw) = some f')
    (a₀ : L.K) (ha₀ : a₀ ≠ 0)
    (hgram : ocut R k.1 (ocomp laws (oadj laws (capState laws rd b a hba)) (capState laws rd b a hba)) =
      a₀ • ocut R k.1 (oid laws []))
    (D : R.OMap ((Lw ++ [b, a] ++ Rw).map base) ((Lw ++ [b, a] ++ Rw).map base)) (c : L.K)
    {x : R.OMap [] (W.wword ((Lw ++ [b, a] ++ Rw).map Ch.ty))} (hx : W.NeutralAt e (U := []) x)
    (hD : ocut R e.1 D = c • ocut R e.1 (W.act Ch (Lw ++ [b, a] ++ Rw) x)) :
    ocut R e.1 (ocomp laws (oadj laws (capJ laws rd b a hba Lw Rw)) (ocomp laws D (capJ laws rd b a hba Lw Rw))) =
        (c * a₀) • ocut R e.1 (W.act Ch (Lw ++ Rw) (W.midTraceP Ch.ty Lw [b, a] Rw
          (transportPath Ch Lw (U := []) (W.capDensity Ch b a hba k a₀)) x)) ∧
      W.NeutralAt e (U := []) (W.midTraceP Ch.ty Lw [b, a] Rw
        (transportPath Ch Lw (U := []) (W.capDensity Ch b a hba k a₀)) x) := by
  have he1 : R.IsCentral e.1 := e.2.1.1
  have hσ := obimod_capState hrb b a hba
  have hJ : R.OBimod laws (capJ laws rd b a hba Lw Rw) := obimod_ocast _ _ (obimod_otensor (obimod_otensor
    (obimod_readerWord_of laws hrb Lw) hσ) (obimod_readerWord_of laws hrb Rw))
  have hJt := obimod_oadj laws hJ
  have hzN : W.NeutralAt k (U := []) (W.capDensity Ch b a hba k a₀) :=
    ⟨capDensity_neutral hW hRd hrb hri hra hw3 b a hba k a₀, capDensity_ocut Ch b a hba k a₀⟩
  obtain ⟨hyN, hye, -⟩ := hT.spec Lw hek hzN.1 hzN.2
  refine ⟨?_, hrf.neutralAt_midTrace e Lw [b, a] Rw ⟨hyN, hye⟩ hx⟩
  have h1 : ocut R e.1 (ocomp laws D (capJ laws rd b a hba Lw Rw)) =
      ocut R e.1 (c • ocomp laws (W.act Ch (Lw ++ [b, a] ++ Rw) x) (capJ laws rd b a hba Lw Rw)) := by
    rw [ocut_ocomp, hD, ocomp_smul_left, ← ocut_ocomp, ocut_smul]
  rw [ocut_ocomp_congr_right he1 hJt h1, ocomp_smul_right, ocut_smul,
    capJ_adj_act hW hC hRd hrb hri hra snake hb hlsupp hT hw3 hrf b a hba e k f f' Lw Rw hez hek hret hlive hlive' a₀
      ha₀ hgram hx, smul_smul]

end Contract

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
