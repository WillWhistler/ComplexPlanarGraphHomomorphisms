module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreSegAssembly
public import SymPlGH.Even.Direct.RouteCore.RouteCoreDirs

/-!
# The offsets of the visits of a walk and the labels of the readings of a core

Section 14, Lemmas 14.36 and 14.37. A node reached by the walk of a text, or by the walk of an
island core, reads the oracle at offsets inside those of the root: its word nodes are among the word nodes of the root
(`RowVisits.off_bound`, `CoreReachedAt.off_bound`, `coreReached_off_le`). The places of the readings of a core
(`CoreReadPlaces`) pass to labels agreeing with theirs on the domain (`CoreReadPlaces.congr_labels`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Record.Direct (CExpr)
open EvenProg (rootAt)

section Rows

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n}
  {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ} {code : R.Perms ↪ Fin d} {act : H → R.Perms → R.Perms}
  {inProgram outP : CExpr S → H} {ws : SymPlGH.Record.Direct.WordProgram}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  {Z : Type} {AL : Z → LiftSelAlg n readers R.Perms H mv}
  {HoutL : (z : Z) → CExpr S → List (Fin d) → ℕ → H → (AL z).Sel → (AL z).Sel}
  {carries : Fin S.coupons → Bool} {island : CExpr S → Bool}

/-- **A node reached by the walk reads the oracle at offsets inside those of the root.** -/
theorem RowVisits.off_bound {v₀ v : RowVisit S H Z (fun z => (AL z).Sel) d}
    (hv : RowVisits code act inProgram outP ws AL HoutL carries island v₀ v) :
    v₀.off ≤ v.off ∧ v.off + nWord v.node ≤ v₀.off + nWord v₀.node := by
  induction hv with
  | root => exact ⟨le_rfl, le_rfl⟩
  | compL _ hn _ ih =>
      rw [hn] at ih
      simp only [RowVisit.compL, nWord] at ih ⊢
      omega
  | compR _ hn _ ih =>
      rw [hn] at ih
      simp only [RowVisit.compR, nWord] at ih ⊢
      omega
  | tensorL _ hn ih =>
      rw [hn] at ih
      simp only [RowVisit.tensorL, nWord] at ih ⊢
      omega
  | tensorR _ hn ih =>
      rw [hn] at ih
      simp only [RowVisit.tensorR, nWord] at ih ⊢
      omega

end Rows

section Cores

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {N q : ℕ}
  {Wk : CoreWalk R S H d mv (Fin N → Fin q)} {Ev : CoreEval Wk M hsize Λ val}
  {ok : H → Fin M.blocks → Prop} {D : (Fin N → Fin q) → Prop} {localL stripL leafL : ℕ → Bool} {nC : ℕ}
  {carries : Fin S.coupons → Bool} {turnsL turnsProgram : CExpr S → ℕ → H → (Fin N → Fin q) → List (Fin d)}

/-- **A visit reached by the walk of a core reads the oracle at offsets inside those of its root.** -/
theorem CoreReachedAt.off_bound {p₀ p : CoreVisit.Of Wk × ℕ × ℕ}
    (h : CoreReachedAt Wk Ev leafL nC carries p₀ p) :
    p₀.1.row.off ≤ p.1.row.off ∧ p.1.row.off + nWord p.1.row.node ≤ p₀.1.row.off + nWord p₀.1.row.node := by
  unfold CoreReachedAt at h
  induction h with
  | root => exact ⟨le_rfl, le_rfl⟩
  | compL _ hn _ ih =>
      rw [hn] at ih
      simp only [CoreVisit.atCL, CoreVisit.armCL, RowVisit.compL, nWord] at ih ⊢
      omega
  | compR _ hn _ ih =>
      rw [hn] at ih
      simp only [CoreVisit.atCR, CoreVisit.armCR, RowVisit.compR, nWord] at ih ⊢
      omega
  | tensorL _ hn ih =>
      rw [hn] at ih
      simp only [CoreVisit.atTL, CoreVisit.armTL, RowVisit.tensorL, nWord] at ih ⊢
      omega
  | tensorR _ hn ih =>
      rw [hn] at ih
      simp only [CoreVisit.atTR, CoreVisit.armTR, RowVisit.tensorR, nWord] at ih ⊢
      omega

/-- **A visit reached by the walk of an island core reached by the walk of the text reads the oracle at offsets
inside those of the root of the text.** -/
theorem coreReached_off_le {island : CExpr S → Bool} {v₀ vR : RowVisit S H (Fin N → Fin q) (fun z => (Wk.AL z).Sel) d}
    (hv : RowVisits Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL carries island v₀ vR) {cl U : CExpr S}
    (hn : vR.node = .comp cl U) {t β : ℕ} {p : CoreVisit.Of Wk × ℕ × ℕ} {carriesC : Fin S.coupons → Bool}
    (h : CoreReachedAt Wk Ev leafL nC carriesC (CoreVisit.armCR Wk (EvenProg.rowCoreVisit Wk vR) cl U, t, β) p) :
    p.1.row.off + nWord p.1.row.node ≤ v₀.off + nWord v₀.node := by
  have h1 := (CoreReachedAt.off_bound h).2
  have h2 := (RowVisits.off_bound hv).2
  rw [hn] at h2
  simp only [CoreVisit.armCR, EvenProg.rowCoreVisit, RowVisit.compR, nWord] at h1 h2
  omega

/-- **The places of the readings of a core at labels agreeing on the domain** (Lemma 14.36). -/
theorem CoreReadPlaces.congr_labels {Δ Θ : Type} {r Kmax Omax : ℕ} {ξ : ℕ → CoreShape Kmax Omax} {posR : ℕ → ℕ}
    {posD : ℕ → Fin M.blocks → ℕ} {tokOfBlock : ℕ → ℕ} {readL : List Δ} {valsR : Δ → List (Fin r)}
    {labR labR' : Δ → (Fin N → Fin q) → Fin r} {dirL : List Θ} {labD labD' : Θ → (Fin N → Fin q) → Fin r}
    {hdir : coreDirN Ev.P + 1 ≤ r} {p₀ : CoreVisit.Of Wk × ℕ × ℕ}
    (HP : CoreReadPlaces Wk Ev ok D localL stripL leafL nC carries turnsL turnsProgram ξ posR posD tokOfBlock readL valsR
      labR dirL labD hdir p₀)
    (hR : ∀ dsc z, D z → labR' dsc z = labR dsc z) (hD : ∀ dsc z, D z → labD' dsc z = labD dsc z) :
    CoreReadPlaces Wk Ev ok D localL stripL leafL nC carries turnsL turnsProgram ξ posR posD tokOfBlock readL valsR
      labR' dirL labD' hdir p₀ where
  hposLeaf w tv st hR' hk := by
    obtain ⟨dsc, h1, h2, h3⟩ := HP.hposLeaf w tv st hR' hk
    exact ⟨dsc, h1, h2, fun z hz => by rw [hR dsc z hz]; exact h3 z hz⟩
  hposLocal w tv st f g hR' hn hk := by
    obtain ⟨dsc, h1, h2, h3⟩ := HP.hposLocal w tv st f g hR' hn hk
    exact ⟨dsc, h1, h2, fun z hz => by rw [hR dsc z hz]; exact h3 z hz⟩
  hposD w tv st f g hR' hn hk col := by
    obtain ⟨dsc, h1, h2⟩ := HP.hposD w tv st f g hR' hn hk col
    refine ⟨dsc, h1, fun z hz => ?_⟩
    have hz' := hz
    obtain ⟨-, e2, -⟩ := hz'
    rw [hD dsc z e2]
    exact h2 z hz

end Cores

end SymPlGH.Evaluation.Odd.Record
