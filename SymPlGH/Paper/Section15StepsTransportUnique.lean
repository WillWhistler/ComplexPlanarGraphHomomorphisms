module

public import SymPlGH.Paper.Section15StepsTransportCarried
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeTransportInverse
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeCables
public import SymPlGH.Evaluation.Odd.Record.PathGap
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeChartLaws
public import SymPlGH.Evaluation.Odd.Record.PhysicalActionUnit
public import SymPlGH.Evaluation.Odd.Record.Bent.BentNeutralAct
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeDictTable
public import SymPlGH.Evaluation.Odd.Record.ReaderLiveness

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 15.75 (T2a): the transport is the only map of bimodules with its equation

Let `e T₁ = T₁ k ≠ 0` along a string `T₁` of pieces (`W.trm rd e Lw = some k`), and let `g` be a map of the lifts
from `X♮` to `X′♮` cut by `e`.

* `rpassWord_proj_comm`: the passage of a word of lifts through the readers of a string commutes with the range
  projection of the word.
* `rpassWord_faithful`: **tensoring with the string is faithful on the maps of bimodules out of the lift, cut at the
  end of the string**: if a map of bimodules `D` from `X♮` (it absorbs the range projection of `X`), cut by `k`,
  satisfies `(1_{T₁} ⊗ D) R_{X,T₁} = 0` on `e X♮ ⊗ T₁`, then `D = 0`.
* `tpAlong_unique_bimod`: **uniqueness as printed**: `tp_{T₁}(g)` is the only map of bimodules `h` from `k X♮` to
  `k X′♮` with `R_{X′,T₁} (g ⊗ 1) = (1 ⊗ h) R_{X,T₁}` on `e X♮ ⊗ T₁`; no commutation with the passages of the lifts
  is asked of `h`.
* `lemma_15_75_T2a`: **(T2a)**: the transport `tp_{T₁}(g)` is a map of the lifts cut by `k` satisfying the equation,
  the only map of bimodules from `k X♮` to `k X′♮` that satisfies it on `e X♮ ⊗ T₁`, and it is realisable when `g`
  is.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
  SymPlGH.Evaluation.Odd.Record.RecordDatum.WholeLifts
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}
  {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base}

/-- The passage of a word of lifts through the readers of a string commutes with the range projection of
the word. -/
theorem rpassWord_proj_comm (hW : W.Laws) (hrd : ∀ a, R.OBimod laws (rd a)) (I : List (Fin p)) (B : List W.T) :
    ocomp laws (W.rpassWord rd I B) (otensor laws (W.projWord B) (oid laws (I.map base))) =
      ocomp laws (otensor laws (oid laws (I.map base)) (W.projWord B)) (W.rpassWord rd I B) := by
  have hπ := obimod_projWord hW B
  have hΘ := obimod_readerWord_of laws hrd I
  have c : ocomp laws (otensor laws (oid laws (I.map base)) (W.projWord B))
      (otensor laws (readerWord laws rd I) (oid laws (W.wword B))) =
      ocomp laws (otensor laws (readerWord laws rd I) (oid laws (W.wword B)))
        (otensor laws (oid laws (I.map base)) (W.projWord B)) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hΘ hπ, ocomp_oid_left laws _ hΘ.1, ocomp_oid_right,
      otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
      ocomp_oid_left laws _ hπ.1]
  rw [rpassWord_eq hW hrd, ← ocomp_assoc, passPhysWord_proj hW B (I.map base), ocomp_assoc, ← c, ← ocomp_assoc]

/-- The cut is additive in the map: `z (f - g) = z f - z g`. -/
theorem ocut_sub_map {u v : List (Fin R.letters)} (z : R.Reg → L.K) (f g : R.OMap u v) :
    ocut R z (f - g) = ocut R z f - ocut R z g := by
  ext i j
  simp only [ocut, leftMul, Matrix.of_apply, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

section Core

variable {Ch : W.LocalCharts rd} (hCh : Ch.Laws) (hW : W.Laws) (snake : R.Snake) (hR : W.ReaderLaws rd)
  (hrd : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
  (hra : ∀ a, oadj laws (rd a) = rd a)

include hCh hW snake hR hrd hri hra

/-- **Tensoring with a string is faithful** on the maps of bimodules out of the lift cut at its end: for
`e T₁ = T₁ k ≠ 0` and a map of bimodules `D` from `X♮` cut by `k`, `(1 ⊗ D) R_{X,T₁} = 0` on `e X♮ ⊗ T₁`
forces `D = 0`. -/
theorem rpassWord_faithful : ∀ (Lw : List (Fin p)) {e k : W.Atom}, W.trm rd e Lw = some k →
    ∀ {U U' : List W.T} {D : R.OMap (W.wword U) (W.wword U')}, R.OBimod laws D → ocut R k.1 D = D →
      ocomp laws D (W.projWord U) = D →
      ocut R e.1 (ocomp laws (otensor laws (oid laws (Lw.map base)) D) (W.rpassWord rd Lw U)) = 0 → D = 0
  | [], e, k, hek, U, U', D, hD, hDk, _, h0 => by
    rw [trm_nil, Option.some.injEq] at hek
    subst hek
    have hX : HEq (ocomp laws (otensor laws (oid laws (([] : List (Fin p)).map base)) D) (W.rpassWord rd [] U)) D := by
      show HEq (ocomp laws (otensor laws (oid laws []) D) (W.rpassWord rd [] U)) D
      rw [oid_nil_otensor laws D hD.1]
      refine (heq_ocomp (List.append_nil _) rfl rfl HEq.rfl (heq_ocast _ _ _)).trans ?_
      rw [ocomp_oid_right]
    have h1 := heq_ocut (R := R) e.1 (List.append_nil _) rfl hX
    rw [h0, hDk] at h1
    have h2 : HEq (0 : R.OMap (W.wword U ++ ([] : List (Fin p)).map base) (([] : List (Fin p)).map base ++ W.wword U'))
        (0 : R.OMap (W.wword U) (W.wword U')) := by
      have hu : W.wword U ++ ([] : List (Fin p)).map base = W.wword U := List.append_nil _
      rw [hu]
    exact (eq_of_heq (h2.symm.trans h1)).symm
  | a :: Lr, e, k, hek, U, U', D, hD, hDk, hDP, h0 => by
    rw [trm_cons] at hek
    obtain ⟨k', hk', hrest⟩ := Option.bind_eq_some_iff.mp hek
    have hb := LocalCharts.dim_ne_zero hW (Ch.ty a)
    have hR'L := LocalCharts.obimod_rpassWord hW hrd Lr U
    set Y := ocomp laws (otensor laws (oid laws (Lr.map base)) D) (W.rpassWord rd Lr U) with hYdef
    have hY : R.OBimod laws Y := obimod_ocomp (obimod_otensor (obimod_oid laws _) hD) hR'L
    set Pa := ocast R (u' := W.wword U ++ ([base a] ++ Lr.map base)) (v' := [base a] ++ (W.wword U ++ Lr.map base))
      (by simp) (by simp) (otensor laws (W.rpass rd a U) (oid laws (Lr.map base))) with hPadef
    -- the passage through `a :: Lr` is the passage through `a` followed by that through `Lr`
    have hX : ocomp laws (otensor laws (oid laws ((a :: Lr).map base)) D) (W.rpassWord rd (a :: Lr) U) =
        ocomp laws (otensor laws (oid laws [base a]) Y) Pa := by
      apply eq_of_heq
      refine (heq_ocomp rfl rfl rfl HEq.rfl (heq_rpassWord_cons rd a Lr U)).trans ?_
      rw [ocomp_assoc, hYdef, otensor_oid_ocomp _ _ _ (obimod_otensor (obimod_oid laws _) hD)]
      have hT : HEq (otensor laws (oid laws ((a :: Lr).map base)) D)
          (otensor laws (oid laws [base a]) (otensor laws (oid laws (Lr.map base)) D)) :=
        (heq_otensor rfl rfl rfl rfl (heq_oid_append [base a] (Lr.map base)) HEq.rfl).trans
          (RecordDatum.heq_otensor_assoc _ _ _)
      exact heq_ocomp rfl rfl rfl (heq_ocomp rfl rfl rfl hT HEq.rfl) HEq.rfl
    rw [hX] at h0
    -- remove the passage through the first piece by its coisometry
    have hco : ocomp laws Pa (oadj laws Pa) = otensor laws (rd a) (otensor laws (W.projWord U) (oid laws (Lr.map base))) :=
      eq_of_heq (LocalCharts.rpass_cons_coisom hW hrd hri hra a Lr U)
    have hYP : ocomp laws Y (otensor laws (W.projWord U) (oid laws (Lr.map base))) = Y := by
      rw [hYdef, ← ocomp_assoc, rpassWord_proj_comm hW hrd Lr U, ocomp_assoc,
        ← otensor_oid_ocomp _ _ _ hD, hDP]
    have h1 : ocut R e.1 (otensor laws (rd a) Y) = 0 := by
      have := congrArg (fun T => ocomp laws T (oadj laws Pa)) h0
      simp only [ocomp_zero_left] at this
      rw [← ocut_ocomp, ← ocomp_assoc, hco, otensor_ocomp_obimod laws _ _ _ _ (hrd a) hY,
        ocomp_oid_left laws _ (hrd a).1, hYP] at this
      exact this
    -- move the cut through the first piece and close its reader on the left
    have h2 : otensor laws (rd a) (ocut R k'.1 Y) = 0 := by
      rw [← otensor_ocut_left laws e.2.1.1, (W.reach_some hk').2,
        otensor_rcut_left laws k'.2.1.1 _ _ hY.1] at h1
      exact h1
    have hcY : ocut R k'.1 (ocut R k'.1 Y) = ocut R k'.1 Y := ocut_ocut_atom k' Y
    have h3 := congrArg (pieceTrL laws rd a) h2
    rw [LocalCharts.pieceTrL_otensor_reader_atom hCh hW snake hR hrd hri hra hk'
      (obimod_ocut k'.2.1.1 hY) hcY, pieceTrL_zero] at h3
    have h4 : ocut R k'.1 Y = 0 := (smul_eq_zero.mp h3).resolve_left (by exact_mod_cast hb)
    exact rpassWord_faithful Lr hrest hD hDk hDP h4

/-- **The uniqueness of the transport as printed** (Lemma 15.75 (T2a)): for a map `g` of the lifts cut by
`e`, the transport `tp_{T₁}(g)` is the only map of bimodules `h` from `k X♮` to `k X′♮` with
`R_{X′,T₁} (g ⊗ 1) = (1 ⊗ h) R_{X,T₁}` on `e X♮ ⊗ T₁`. -/
theorem tpAlong_unique_bimod {Lw : List (Fin p)} {e k : W.Atom} (hek : W.trm rd e Lw = some k)
    {U U' : List W.T} {g : R.OMap (W.wword U) (W.wword U')} (hg : W.NeutralAt e g)
    {h : R.OMap (W.wword U) (W.wword U')} (hh : R.OBimod laws h) (hhk : ocut R k.1 h = h)
    (hhP : ocomp laws h (W.projWord U) = h)
    (heq : ocut R e.1 (ocomp laws (W.rpassWord rd Lw U') (otensor laws g (oid laws (Lw.map base)))) =
      ocut R e.1 (ocomp laws (otensor laws (oid laws (Lw.map base)) h) (W.rpassWord rd Lw U))) :
    h = tpAlong Ch Lw g := by
  obtain ⟨hEq, -⟩ := transport_along_string_core hCh hW snake hR hrd hri hra hek
  obtain ⟨htk, hsq, -⟩ := hEq g hg
  have hD : R.OBimod laws (h - tpAlong Ch Lw g) := obimod_sub' hh htk.1.1
  have hDk : ocut R k.1 (h - tpAlong Ch Lw g) = h - tpAlong Ch Lw g := by
    rw [ocut_sub_map, hhk, htk.2]
  have hDP : ocomp laws (h - tpAlong Ch Lw g) (W.projWord U) = h - tpAlong Ch Lw g := by
    rw [ocomp_sub_left', hhP, ocomp_projWord_of_neutral hW htk.1]
  have h0 : ocut R e.1 (ocomp laws (otensor laws (oid laws (Lw.map base)) (h - tpAlong Ch Lw g))
      (W.rpassWord rd Lw U)) = 0 := by
    rw [otensor_sub_right', ocomp_sub_left', ocut_sub_map, ← heq, hsq, sub_self]
  exact sub_eq_zero.mp (rpassWord_faithful hCh hW snake hR hrd hri hra Lw hek hD hDk hDP h0)

/-- **Lemma 15.75 (T2a)**: for every map `g` of the lifts from `X♮` to `X′♮` cut by `e`, the transport
`tp_{T₁}(g)` is a map of the lifts cut by `k` with `R_{X′,T₁}(g ⊗ 1) = (1 ⊗ tp_{T₁}(g)) R_{X,T₁}`; it is the only
map of bimodules from `k X♮` to `k X′♮` with this equation on `e X♮ ⊗ T₁`; and it is realisable when `g` is. -/
theorem lemma_15_75_T2a {q : ℕ} {CL : RecordCodeLegs R laws q} {X : LegGens R q} (hA : W.Actual CL X Ch)
    {Lw : List (Fin p)} {e k : W.Atom} (hek : W.trm rd e Lw = some k) {U U' : List W.T}
    (g : R.OMap (W.wword U) (W.wword U')) (hg : W.NeutralAt e g) :
    W.NeutralAt k (tpAlong Ch Lw g) ∧
    ocomp laws (W.rpassWord rd Lw U') (otensor laws g (oid laws (Lw.map base))) =
      ocomp laws (otensor laws (oid laws (Lw.map base)) (tpAlong Ch Lw g)) (W.rpassWord rd Lw U) ∧
    (∀ h : R.OMap (W.wword U) (W.wword U'), R.OBimod laws h → ocut R k.1 h = h →
      ocomp laws h (W.projWord U) = h →
      ocut R e.1 (ocomp laws (W.rpassWord rd Lw U') (otensor laws g (oid laws (Lw.map base)))) =
        ocut R e.1 (ocomp laws (otensor laws (oid laws (Lw.map base)) h) (W.rpassWord rd Lw U)) →
      h = tpAlong Ch Lw g) ∧
    (g ∈ W.actSpan CL X e.1 U U' → tpAlong Ch Lw g ∈ W.actSpan CL X k.1 U U') := by
  obtain ⟨hEq, -⟩ := transport_along_string_core hCh hW snake hR hrd hri hra hek
  obtain ⟨htk, hsq, -⟩ := hEq g hg
  exact ⟨htk, hsq, fun h hh hhk hhP heq => tpAlong_unique_bimod hCh hW snake hR hrd hri hra hek hg hh hhk hhP heq,
    (tpAlong_realisable hCh hW snake hR hrd hri hra hA hek).1 g⟩

end Core

end SymPlGH.Paper.Section15Steps
