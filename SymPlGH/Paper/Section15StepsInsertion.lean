module

public import SymPlGH.Paper.Section15StepsTransportString
public import SymPlGH.Evaluation.Odd.Record.Cap.CapContraction
public import SymPlGH.Paper.OddWeightPieceActions
public import SymPlGH.Evaluation.Odd.Record.OpenEndPass

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 15.76 ((T3) insertion): the matrix of an inserted system of arcs

Let `T = T₁ T_I T₂` be a string of pieces, `e` a cut with `e T₁ = T₁ k ≠ 0`, and `arc` a map from the unit
into the physical word of `T_I`, fixed by the projections of its pieces and passed unchanged by every word
of lifts (equation (15.arcpass)), with `arc^* arc = ϰ k` at the cut `k` reached after `T₁`. Put
`J = 1_{T₁} ⊗ arc ⊗ 1_{T₂}` (the projections of the pieces of `T₁` and `T₂` on both sides) and, for an
operator `X` of `T₁ T₂`, `ins(X) = J X J^*`. Let `z = ϰ⁻¹ k bend(arc arc^*)` be the vector at `k` of the
projection `E_arc = ϰ⁻¹ arc arc^*`, so that `φφ^*`, the matrix of `E_arc` in the coordinates carried along
`T₁`, is the matrix of `z` in those coordinates.

* `insJ_insJ_adj`: `J J^* = ϰ ch(u ⊗ τ z ⊗ u)` at `e`, the action of the placed transport of `z`.
* `insJ_act`: `J ch(y) = ch(ι y) J` for every vector `y` of `T₁ T₂`, `ι y` its placement with the unit on
  `T_I`.
* `insertion_matrix`: **Lemma 15.76**: for an operator `X = ch(x)` of `T₁ T₂` with the vector `x` at `e`,
  the vector of `ins(X)` at `e` is `ϰ` times the product of the placement of `x` and the placed transport of
  `z`, and the matrix of `ins(X)` at `e` is `ϰ` times the matrix of `ω(X)` placed around the gap times
  `1 ⊗ φφ^* ⊗ 1`, that is `ϰ φφ^* ⊗ ω(X)` carried to the order of the points.
* `insertion_arcs`: **Lemma 15.76** for a nonzero product of labelled arcs (`OddWeight.ArcSystem`): the
  equation (15.arcpass) for every word of lifts (`arcSystem_rpassWord`, from `OddWeight.arcSystem_passes`),
  the projection `arc arc^*` passed by every lift (`arcSystem_passPhys_adj`), and the matrix of `ins(X)`.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
  SymPlGH.Evaluation.Odd.Record.RecordDatum.WholeLifts
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}
  {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base}

variable (laws rd) in
/-- **The inserted arcs between the projections of `T₁` and `T₂`**: `J = Θ_{T₁} ⊗ arc ⊗ Θ_{T₂}`. -/
def insJ {M : List (Fin p)} (s : R.OMap [] (M.map base)) (Lw Rw : List (Fin p)) :
    R.OMap ((Lw ++ Rw).map base) ((Lw ++ M ++ Rw).map base) :=
  ocast R (by simp) (by simp) (otensor laws (otensor laws (readerWord laws rd Lw) s) (readerWord laws rd Rw))

variable (W) in
/-- **The vector of the projection of the arcs at `k`**: `z = ϰ⁻¹ k bend(arc arc^*)`. -/
def arcDensity (Ch : W.LocalCharts rd) {M : List (Fin p)} (s : R.OMap [] (M.map base)) (k : W.Atom) (κ : L.K) :
    R.OMap [] (W.wword (M.map Ch.ty)) :=
  κ⁻¹ • ocut R k.1 (W.bend Ch M (ocomp laws s (oadj laws s)))

theorem arcDensity_ocut (Ch : W.LocalCharts rd) {M : List (Fin p)} (s : R.OMap [] (M.map base)) (k : W.Atom)
    (κ : L.K) : ocut R k.1 (arcDensity W Ch s k κ) = arcDensity W Ch s k κ := by
  unfold arcDensity
  rw [ocut_smul, ocut_ocut laws, k.2.2.2.1]

/-- A bimodule endomorphism passed by a lift (through its range projection) is passed through its
identity. -/
theorem passPhys_oid_of_passes (hW : W.Laws) (t : W.T) {w : List (Fin R.letters)} {B : R.OMap w w}
    (hB : R.OBimod laws B) (pB : W.PassesMap t B) :
    ocomp laws (W.passPhys t w) (otensor laws (oid laws (W.word t)) B) =
      ocomp laws (otensor laws B (oid laws (W.word t))) (W.passPhys t w) := by
  have hP := hW.obimod_proj t
  have e1 : ocomp laws (otensor laws (W.proj t) (oid laws w)) (otensor laws (oid laws (W.word t)) B) =
      otensor laws (W.proj t) B := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
      ocomp_oid_left laws _ hB.1]
  have e2 : ocomp laws (otensor laws B (oid laws (W.word t))) (otensor laws (oid laws w) (W.proj t)) =
      otensor laws B (W.proj t) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
      ocomp_oid_left laws _ hP.1]
  have h1 : ocomp laws (W.passPhys t w) (otensor laws (W.proj t) B) =
      ocomp laws (W.passPhys t w) (otensor laws (oid laws (W.word t)) B) := by
    rw [← e1, ocomp_assoc, passPhys_proj hW t w]
  have h2 : ocomp laws (otensor laws B (W.proj t)) (W.passPhys t w) =
      ocomp laws (otensor laws B (oid laws (W.word t))) (W.passPhys t w) := by
    rw [← e2, ← ocomp_assoc, passPhys_range hW t w]
  rw [← h1, pB, h2]

/-- **The projection of a system of labelled arcs is passed by every lift**: for a system of arcs `arc`
(`OddWeight.ArcSystem`), `arc arc^*` is passed by every lift through its identity. -/
theorem arcSystem_passPhys_adj {rd : R.PieceReaders base} (hW : W.Laws) (hRd : W.ReaderLaws rd)
    (hrb : ∀ a, R.OBimod laws (rd a)) {M : List (Fin p)} {s : R.OMap [] (M.map base)}
    (hA : SymPlGH.Paper.OddWeight.ArcSystem W rd s) (t : W.T) :
    ocomp laws (W.passPhys t (M.map base)) (otensor laws (oid laws (W.word t)) (ocomp laws s (oadj laws s))) =
      ocomp laws (otensor laws (ocomp laws s (oadj laws s)) (oid laws (W.word t))) (W.passPhys t (M.map base)) := by
  obtain ⟨hs, ps⟩ := SymPlGH.Paper.OddWeight.arcSystem_passes hW hRd hrb hA
  have hsa := obimod_oadj laws hs
  exact passPhys_oid_of_passes hW t (obimod_ocomp hs hsa)
    (passes_ocomp hW hs hsa (ps t) (passes_oadj hW hs (ps t)))

/-- The passage of a word of lifts through a nonempty physical word absorbs the range projection of the
word of lifts on its input. -/
theorem passPhysWord_proj_in (hW : W.Laws) (U : List W.T) (c : Fin R.letters) (w0 : List (Fin R.letters)) :
    ocomp laws (W.passPhysWord U (c :: w0)) (otensor laws (W.projWord U) (oid laws (c :: w0))) =
      W.passPhysWord U (c :: w0) := by
  apply eq_of_heq
  refine (heq_ocomp rfl rfl rfl (W.heq_passPhysWord_cons U c w0) HEq.rfl).trans ?_
  rw [← ocomp_assoc, passFirst_proj_in hW]
  exact (W.heq_passPhysWord_cons U c w0).symm

/-- **Equation (15.arcpass) for words of lifts**: every word of lifts passes unchanged a system of labelled
arcs with at least one end, fixed by the projections of its pieces: `R_{U,T_I} (1 ⊗ arc) = arc ⊗ 1`. -/
theorem arcSystem_rpassWord {rd : R.PieceReaders base} (hW : W.Laws) (hRd : W.ReaderLaws rd)
    (hrb : ∀ a, R.OBimod laws (rd a)) {M : List (Fin p)} (hM : M ≠ []) {s : R.OMap [] (M.map base)}
    (hA : SymPlGH.Paper.OddWeight.ArcSystem W rd s) (hΘs : ocomp laws (readerWord laws rd M) s = s)
    (U : List W.T) :
    ocomp laws (W.rpassWord rd M U)
      (ocast R (List.append_nil _) rfl (otensor laws (oid laws (W.wword U)) s)) = otensor laws s (W.projWord U) := by
  obtain ⟨hs, ps⟩ := SymPlGH.Paper.OddWeight.arcSystem_passes hW hRd hrb hA
  have hπ := obimod_projWord hW U
  have hΘ := obimod_readerWord_of laws hrb M
  obtain ⟨c, w0, hcw⟩ : ∃ c w0, M.map base = c :: w0 := by
    cases M with
    | nil => exact absurd rfl hM
    | cons a M' => exact ⟨base a, M'.map base, rfl⟩
  have K : ocomp laws (W.passPhysWord U (M.map base))
      (ocast R (List.append_nil _) rfl (otensor laws (oid laws (W.wword U)) s)) = otensor laws s (W.projWord U) := by
    have hab : ocomp laws (W.passPhysWord U (M.map base))
        (otensor laws (W.projWord U) (oid laws (M.map base))) = W.passPhysWord U (M.map base) := by
      have := passPhysWord_proj_in hW U c w0
      rw [← hcw] at this
      exact this
    have e1 : ocomp laws (otensor laws (W.projWord U) (oid laws (M.map base)))
        (otensor laws (oid laws (W.wword U)) s) = otensor laws (W.projWord U) s := by
      rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
        ocomp_oid_left laws _ hs.1]
    have hnat := passPhysWord_natural hW hs ps U
    apply eq_of_heq
    rw [← hab, ← ocomp_assoc]
    refine (heq_ocomp (by simp) rfl rfl HEq.rfl ((heq_ocomp (by simp) rfl rfl HEq.rfl (heq_ocast _ _ _)).trans
      (heq_of_eq e1))).trans ?_
    rw [hnat]
    refine (heq_ocomp (by simp) (by simp) rfl HEq.rfl (heq_ocast _ _ _)).trans ?_
    rw [ocomp_oid_right]
  rw [rpassWord_eq hW hrb M U, ← ocomp_assoc, K, otensor_ocomp_obimod laws _ _ _ _ hs (obimod_oid laws _), hΘs,
    ocomp_oid_left laws _ (leftLinear_projWord hW U)]

section Insert

variable {Ch : W.LocalCharts rd} (hW : W.Laws) (hC : Ch.Laws) (hRd : W.ReaderLaws rd)
  (hrb : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
  (hra : ∀ a, oadj laws (rd a) = rd a) (snake : R.Snake)

include hW hC hRd hrb hri hra snake

/-- `arc arc^*` is fixed by the projections of the pieces of `T_I`. -/
theorem readerWord_arc_adj {M : List (Fin p)} {s : R.OMap [] (M.map base)}
    (hΘs : ocomp laws (readerWord laws rd M) s = s) :
    ocomp laws (readerWord laws rd M) (ocomp laws (ocomp laws s (oadj laws s)) (readerWord laws rd M)) =
      ocomp laws s (oadj laws s) := by
  have h := congrArg (oadj laws) hΘs
  rw [oadj_ocomp, oadj_readerWord_of hrb hra] at h
  simp only [ocomp_assoc]
  rw [hΘs, ← ocomp_assoc, h]

/-- The vector of the projection of the arcs is a map of the lifts. -/
theorem arcDensity_neutral {M : List (Fin p)} {s : R.OMap [] (M.map base)} (hs : R.OBimod laws s)
    (hΘs : ocomp laws (readerWord laws rd M) s = s)
    (hpass : ∀ t : W.T, ocomp laws (W.passPhys t (M.map base)) (otensor laws (oid laws (W.word t))
      (ocomp laws s (oadj laws s))) = ocomp laws (otensor laws (ocomp laws s (oadj laws s)) (oid laws (W.word t)))
        (W.passPhys t (M.map base))) (k : W.Atom) (κ : L.K) :
    W.NeutralAt k (U := []) (arcDensity W Ch s k κ) := by
  have hB : R.OBimod laws (ocomp laws s (oadj laws s)) := obimod_ocomp hs (obimod_oadj laws hs)
  have hw3 := w3Facts_of hW hC hRd hrb hri hra snake
  refine ⟨?_, ?_⟩
  · unfold arcDensity
    exact neutralMap_smul _ (neutralMap_ocut hW k.2.1 (hw3.neutralMap_bend M hB
      (readerWord_arc_adj hW hC hRd hrb hri hra snake hΘs) hpass))
  · exact arcDensity_ocut Ch s k κ

/-- **`J J^* = ϰ ch(u ⊗ τ z ⊗ u)`** at `e`. -/
theorem insJ_insJ_adj {M : List (Fin p)} {s : R.OMap [] (M.map base)} (hs : R.OBimod laws s)
    (hΘs : ocomp laws (readerWord laws rd M) s = s)
    (hpass : ∀ t : W.T, ocomp laws (W.passPhys t (M.map base)) (otensor laws (oid laws (W.word t))
      (ocomp laws s (oadj laws s))) = ocomp laws (otensor laws (ocomp laws s (oadj laws s)) (oid laws (W.word t)))
        (W.passPhys t (M.map base)))
    (e k : W.Atom) (Lw Rw : List (Fin p)) (hek : W.trm rd e Lw = some k) (κ : L.K) (hκ : κ ≠ 0) :
    ocut R e.1 (ocomp laws (insJ laws rd s Lw Rw) (oadj laws (insJ laws rd s Lw Rw))) =
      κ • ocut R e.1 (W.act Ch (Lw ++ M ++ Rw)
        (W.placeMidP Ch.ty Lw M Rw (transportPath Ch Lw (U := []) (arcDensity W Ch s k κ)))) := by
  have hw3 := w3Facts_of hW hC hRd hrb hri hra snake
  have hz := arcDensity_neutral hW hC hRd hrb hri hra snake hs hΘs hpass k κ
  have hΘL := obimod_readerWord_of laws hrb Lw
  have hΘR := obimod_readerWord_of laws hrb Rw
  have hB : R.OBimod laws (ocomp laws s (oadj laws s)) := obimod_ocomp hs (obimod_oadj laws hs)
  have he1 : R.IsCentral e.1 := e.2.1.1
  have hk1 : R.IsCentral k.1 := k.2.1.1
  have hact : W.act Ch M (arcDensity W Ch s k κ) = κ⁻¹ • ocut R k.1 (ocomp laws s (oadj laws s)) := by
    unfold arcDensity
    rw [WholeLifts.act_smul, act_bend_ocut hW hC hRd hrb snake M hk1 hB (readerWord_arc_adj hW hC hRd hrb hri hra snake hΘs)]
  rw [hw3.act_gap Lw M Rw hek hz.1 hz.2, hact, otensor_smul_right,
    otensor_smul_left, ocast_smul, ocut_smul, smul_smul, mul_inv_cancel₀ hκ, one_smul]
  unfold insJ
  rw [ocast_ocomp_oadj, oadj_otensor laws _ _ (obimod_otensor hΘL hs).2.2 hΘR.2.1,
    oadj_otensor laws _ _ hΘL.2.2 hs.2.1, oadj_readerWord_of hrb hra, oadj_readerWord_of hrb hra,
    otensor_ocomp_obimod laws _ _ _ _ (obimod_otensor hΘL (obimod_oadj laws hs)) hΘR,
    otensor_ocomp_obimod laws _ _ _ _ hΘL hs,
    readerWord_idem_of laws hrb hri, readerWord_idem_of laws hrb hri]
  rw [ocut_ocast, ocut_ocast, ← otensor_ocut_left laws he1, ← otensor_ocut_left laws he1,
    ← otensor_ocut_left laws he1, ← otensor_ocut_left laws he1, W.trm_some rd e Lw k hek,
    otensor_rcut_left laws hk1 _ _ hB.1, otensor_rcut_left laws hk1 _ _ (obimod_ocut hk1 hB).1,
    ocut_ocut laws, k.2.2.2.1]

/-- **`J ch(y) = ch(ι y) J`** for every vector `y` of `T₁ T₂`: the exterior gap law at the arcs, which every
word of lifts passes unchanged. -/
theorem insJ_act {M : List (Fin p)} {s : R.OMap [] (M.map base)} (hs : R.OBimod laws s)
    (hsp : ∀ U : List W.T, ocomp laws (W.rpassWord rd M U)
      (ocast R (List.append_nil _) rfl (otensor laws (oid laws (W.wword U)) s)) = otensor laws s (W.projWord U))
    (Lw Rw : List (Fin p)) {y : R.OMap [] (W.wword ((Lw ++ Rw).map Ch.ty))} (hy : R.OBimod laws y) :
    ocomp laws (W.act Ch (Lw ++ M ++ Rw) (W.placeExtP Ch.ty Lw M Rw y)) (insJ laws rd s Lw Rw) =
      ocomp laws (insJ laws rd s Lw Rw) (W.act Ch (Lw ++ Rw) y) :=
  (w3Facts_of hW hC hRd hrb hri hra snake).act_placeExt_comm Lw M Rw hs hsp hy

/-- **The insertion `ins(X) = J X J^*`** (Lemma 15.76): for an operator `X = ch(x)` of `T₁ T₂` with the
vector `x` at `e`, `ins(X)` cut by `e` is `ϰ` times the action of the product of the placement `ι x` of `x`
(the unit on `T_I`) and the placed transport `u ⊗ τ z ⊗ u` of the vector `z` of `E_arc` at `k`. -/
theorem insertion_vector {M : List (Fin p)} {s : R.OMap [] (M.map base)} (hs : R.OBimod laws s)
    (hΘs : ocomp laws (readerWord laws rd M) s = s)
    (hpass : ∀ t : W.T, ocomp laws (W.passPhys t (M.map base)) (otensor laws (oid laws (W.word t))
      (ocomp laws s (oadj laws s))) = ocomp laws (otensor laws (ocomp laws s (oadj laws s)) (oid laws (W.word t)))
        (W.passPhys t (M.map base)))
    (hsp : ∀ U : List W.T, ocomp laws (W.rpassWord rd M U)
      (ocast R (List.append_nil _) rfl (otensor laws (oid laws (W.wword U)) s)) = otensor laws s (W.projWord U))
    {e k : W.Atom} {Lw Rw : List (Fin p)} (hek : W.trm rd e Lw = some k) {κ : L.K} (hκ : κ ≠ 0)
    {x : R.OMap [] (W.wword ((Lw ++ Rw).map Ch.ty))} (hx : W.NeutralAt e (U := []) x) :
    W.NeutralAt e (U := []) (W.stateMul _ (W.placeExtP Ch.ty Lw M Rw x)
      (W.placeMidP Ch.ty Lw M Rw (transportPath Ch Lw (U := []) (arcDensity W Ch s k κ)))) ∧
    ocut R e.1 (ocomp laws (insJ laws rd s Lw Rw)
        (ocomp laws (W.act Ch (Lw ++ Rw) x) (oadj laws (insJ laws rd s Lw Rw)))) =
      κ • ocut R e.1 (W.act Ch (Lw ++ M ++ Rw) (W.stateMul _ (W.placeExtP Ch.ty Lw M Rw x)
        (W.placeMidP Ch.ty Lw M Rw (transportPath Ch Lw (U := []) (arcDensity W Ch s k κ))))) := by
  have hz := arcDensity_neutral hW hC hRd hrb hri hra snake hs hΘs hpass k κ
  obtain ⟨-, -, hBack, -⟩ := transport_along_string_core hC hW snake hRd hrb hri hra hek
  have hτ := (hBack (U := []) _ hz).1
  have hzt : W.NeutralAt e (U := []) (W.placeMidP Ch.ty Lw M Rw (transportPath Ch Lw (U := []) (arcDensity W Ch s k κ))) := by
    rw [placeMidP_eq_cut hW Ch.ty Lw M Rw hτ]
    exact neutralAt_otensor_states hW Ch.ty (Lw ++ M) Rw
      (neutralAt_otensor_states hW Ch.ty Lw M (neutralAt_cutUnit hW e (Lw.map Ch.ty)) hτ)
      (neutralAt_cutUnit hW e (Rw.map Ch.ty))
  have hix := neutralAt_placeExtP hW Ch.ty Lw M Rw (e := e) hx
  refine ⟨neutralAt_stateMulW hW hix hzt, ?_⟩
  have hAix := obimod_act hW hC (Lw ++ M ++ Rw) hix.1.1
  have e1 := insJ_insJ_adj hW hC hRd hrb hri hra snake hs hΘs hpass e k Lw Rw hek κ hκ
  rw [← ocut_smul] at e1
  have he1 : R.IsCentral e.1 := e.2.1.1
  rw [act_stateMul hW hC _ hix.1.1 hzt.1.1, ← ocut_smul, ← ocomp_smul_right, ocomp_assoc,
    ← insJ_act hW hC hRd hrb hri hra snake hs hsp Lw Rw hx.1.1, ← ocomp_assoc]
  exact ocut_ocomp_congr_right he1 hAix e1

end Insert

/-- **Lemma 15.76** ((T3) insertion, the matrix): let `ρ` be signed coordinates at `e`, `e T₁ = T₁ k ≠ 0`,
and `arc` as above. For an operator `X = ch(x)` of `T₁ T₂` with the vector `x` at `e`, the vector of
`ins(X) = J X J^*` at `e` is `ϰ y` with `y = ι x · (u ⊗ τ z ⊗ u)`, and the matrix of `y` at `e` is
`ω(X)` placed around the gap times `1 ⊗ φφ^* ⊗ 1`, where `φφ^*` is the matrix of `z` (the vector of
`E_arc = ϰ⁻¹ arc arc^*`) in the coordinates carried from `e` along `T₁`: the matrix of `ins(X)` is `ϰ`
times `φφ^* ⊗ ω(X)`, carried to the order of the points. -/
theorem insertion_matrix {V : VerShared R laws} {base : Fin V.pieces → Fin R.letters} {rd : R.PieceReaders base}
    {Ch : W.LocalCharts rd} (hW : W.Laws) (hC : Ch.Laws) (hRd : W.ReaderLaws rd)
    (hrb : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hra : ∀ a, oadj laws (rd a) = rd a) (snake : R.Snake)
    {M : List (Fin V.pieces)} {s : R.OMap [] (M.map base)} (hs : R.OBimod laws s)
    (hΘs : ocomp laws (readerWord laws rd M) s = s)
    (hpass : ∀ t : W.T, ocomp laws (W.passPhys t (M.map base)) (otensor laws (oid laws (W.word t))
      (ocomp laws s (oadj laws s))) = ocomp laws (otensor laws (ocomp laws s (oadj laws s)) (oid laws (W.word t)))
        (W.passPhys t (M.map base)))
    (hsp : ∀ U : List W.T, ocomp laws (W.rpassWord rd M U)
      (ocast R (List.append_nil _) rfl (otensor laws (oid laws (W.wword U)) s)) = otensor laws s (W.projWord U))
    {e k : W.Atom} {Lw Rw : List (Fin V.pieces)} (hek : W.trm rd e Lw = some k) {κ : L.K} (hκ : κ ≠ 0)
    {ρ : W.AtomReading Ch.ty V.spin V.parity e} (hρ : ρ.Laws)
    {x : R.OMap [] (W.wword ((Lw ++ Rw).map Ch.ty))} (hx : W.NeutralAt e (U := []) x) :
    W.NeutralAt e (U := []) (W.stateMul _ (W.placeExtP Ch.ty Lw M Rw x)
      (W.placeMidP Ch.ty Lw M Rw (transportPath Ch Lw (U := []) (arcDensity W Ch s k κ)))) ∧
    ocut R e.1 (ocomp laws (insJ laws rd s Lw Rw)
        (ocomp laws (W.act Ch (Lw ++ Rw) x) (oadj laws (insJ laws rd s Lw Rw)))) =
      κ • ocut R e.1 (W.act Ch (Lw ++ M ++ Rw) (W.stateMul _ (W.placeExtP Ch.ty Lw M Rw x)
        (W.placeMidP Ch.ty Lw M Rw (transportPath Ch Lw (U := []) (arcDensity W Ch s k κ))))) ∧
    ρ.op (Lw ++ M ++ Rw) (W.stateMul _ (W.placeExtP Ch.ty Lw M Rw x)
        (W.placeMidP Ch.ty Lw M Rw (transportPath Ch Lw (U := []) (arcDensity W Ch s k κ)))) =
      VerificationData.gapOp Lw Rw M (ρ.op (Lw ++ Rw) x) 1 *
        VerificationData.midOp Lw Rw M ((carriedReading Ch Lw ρ k).op M (arcDensity W Ch s k κ)) := by
  obtain ⟨hy, hins⟩ := insertion_vector hW hC hRd hrb hri hra snake hs hΘs hpass hsp hek hκ hx
  refine ⟨hy, hins, ?_⟩
  have hz := arcDensity_neutral hW hC hRd hrb hri hra snake hs hΘs hpass k κ
  obtain ⟨-, -, hBack, -⟩ := transport_along_string_core hC hW snake hRd hrb hri hra hek
  have hτ := (hBack (U := []) _ hz).1
  have hzt : W.NeutralAt e (U := []) (W.placeMidP Ch.ty Lw M Rw (transportPath Ch Lw (U := []) (arcDensity W Ch s k κ))) := by
    rw [placeMidP_eq_cut hW Ch.ty Lw M Rw hτ]
    exact neutralAt_otensor_states hW Ch.ty (Lw ++ M) Rw
      (neutralAt_otensor_states hW Ch.ty Lw M (neutralAt_cutUnit hW e (Lw.map Ch.ty)) hτ)
      (neutralAt_cutUnit hW e (Rw.map Ch.ty))
  have hix := neutralAt_placeExtP hW Ch.ty Lw M Rw (e := e) hx
  rw [AtomReading.op_stateMul hW hρ _ hix hzt, AtomReading.op_placeExtP hW hρ Lw M Rw hx,
    AtomReading.op_placeMidP hW hρ Lw M Rw hτ, carriedReading_op (Lw := Lw) ρ k M]

/-- **Lemma 15.76** ((T3) insertion) for a nonzero product of labelled arcs: `arc` a system of labelled
arcs (`OddWeight.ArcSystem`) with its ends at the points of `T_I`, fixed by the projections of its pieces.
Every word of lifts passes `arc` unchanged (15.arcpass); and for every operator `X = ch(x)` of `T₁ T₂` with
the vector `x` at `e`, `ins(X) = J X J^*` is `ϰ` times the action of `ι x · (u ⊗ τ z ⊗ u)`, whose matrix at
`e` is `ω(X)` placed around the gap times `1 ⊗ φφ^* ⊗ 1`, `φφ^*` the matrix of the vector `z` of
`E_arc = ϰ⁻¹ arc arc^*` in the coordinates carried along `T₁`. -/
theorem insertion_arcs {V : VerShared R laws} {base : Fin V.pieces → Fin R.letters} {rd : R.PieceReaders base}
    {Ch : W.LocalCharts rd} (hW : W.Laws) (hC : Ch.Laws) (hRd : W.ReaderLaws rd)
    (hrb : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hra : ∀ a, oadj laws (rd a) = rd a) (snake : R.Snake)
    {M : List (Fin V.pieces)} (hM : M ≠ []) {s : R.OMap [] (M.map base)}
    (hA : SymPlGH.Paper.OddWeight.ArcSystem W rd s) (hΘs : ocomp laws (readerWord laws rd M) s = s)
    {e k : W.Atom} {Lw Rw : List (Fin V.pieces)} (hek : W.trm rd e Lw = some k) {κ : L.K} (hκ : κ ≠ 0)
    {ρ : W.AtomReading Ch.ty V.spin V.parity e} (hρ : ρ.Laws)
    {x : R.OMap [] (W.wword ((Lw ++ Rw).map Ch.ty))} (hx : W.NeutralAt e (U := []) x) :
    (∀ U : List W.T, ocomp laws (W.rpassWord rd M U)
      (ocast R (List.append_nil _) rfl (otensor laws (oid laws (W.wword U)) s)) = otensor laws s (W.projWord U)) ∧
    W.NeutralAt e (U := []) (W.stateMul _ (W.placeExtP Ch.ty Lw M Rw x)
      (W.placeMidP Ch.ty Lw M Rw (transportPath Ch Lw (U := []) (arcDensity W Ch s k κ)))) ∧
    ocut R e.1 (ocomp laws (insJ laws rd s Lw Rw)
        (ocomp laws (W.act Ch (Lw ++ Rw) x) (oadj laws (insJ laws rd s Lw Rw)))) =
      κ • ocut R e.1 (W.act Ch (Lw ++ M ++ Rw) (W.stateMul _ (W.placeExtP Ch.ty Lw M Rw x)
        (W.placeMidP Ch.ty Lw M Rw (transportPath Ch Lw (U := []) (arcDensity W Ch s k κ))))) ∧
    ρ.op (Lw ++ M ++ Rw) (W.stateMul _ (W.placeExtP Ch.ty Lw M Rw x)
        (W.placeMidP Ch.ty Lw M Rw (transportPath Ch Lw (U := []) (arcDensity W Ch s k κ)))) =
      VerificationData.gapOp Lw Rw M (ρ.op (Lw ++ Rw) x) 1 *
        VerificationData.midOp Lw Rw M ((carriedReading Ch Lw ρ k).op M (arcDensity W Ch s k κ)) := by
  have hs := (SymPlGH.Paper.OddWeight.arcSystem_passes hW hRd hrb hA).1
  have hsp := arcSystem_rpassWord hW hRd hrb hM hA hΘs
  exact ⟨hsp, insertion_matrix hW hC hRd hrb hri hra snake hs hΘs (arcSystem_passPhys_adj hW hRd hrb hA) hsp
    hek hκ hρ hx⟩

end SymPlGH.Paper.Section15Steps
