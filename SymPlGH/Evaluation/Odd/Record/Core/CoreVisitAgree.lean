module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreSegAssembly
public import SymPlGH.Evaluation.Odd.Record.Core.CoreSupportClosed
public import SymPlGH.Evaluation.Odd.Record.Row.RowOutputs
public import SymPlGH.Evaluation.Odd.Record.Row.RowWalkCongruence

/-!
# The input selections kept by the move by `1`, and the walk of a core on a domain

Lemma 14.36, read in the labelled frame of Section 14.

* Along the walk of the text the input selection of a reached node is kept by the move by `1` at the left lift of its
  input, on a domain where the outputs of the first arms of the composites keep the re-lift and the moves at the arms
  of the tensor products hold (`RowVisitsAt.move_one`).
* Two visits of the walk of a core agreeing on a domain `D` (the same node, offset, lift, codes, label and twists, and
  the same input and output selected words at the tuples of `D`, `CoreVisit.AgreeOn`) have arms agreeing on `D`
  (`CoreVisit.agreeOn_arms`), and the visits reached from them agree on `D` (`coreReachedAt_agreeOn`); the places and
  the shapes of the readings of a core read the visits only on `D`, so they hold at agreeing roots
  (`CoreReadPlaces.congr_agreeOn`, `CoreReadShapes.congr_agreeOn`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr)

section MoveOne

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]
  {readers : Fin n → ℕ} {d : ℕ} {code : R.Perms ↪ Fin d} {act : H → R.Perms → R.Perms} {inProgram outP : CExpr S → H}
  {ws : SymPlGH.Record.Direct.WordProgram}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  {Z : Type} {AL : Z → LiftSelAlg n readers R.Perms H mv}
  {HoutL : (z : Z) → CExpr S → List (Fin d) → ℕ → H → (AL z).Sel → (AL z).Sel}
  {carries : Fin S.coupons → Bool} {island : CExpr S → Bool}

/-- **The input selection of a reached node is kept by the move by `1` at the left lift of its input** (Section 14),
on a domain `D`: at the root; along the first arm of a composite, whose input is that of the composite; along
the second arm, where the output of the first arm keeps the re-lift (`RowVisit.CompRelift`); along the first arm of a
tensor product, whose input is moved at its left lift, when a move by `1` after a move at one lift is the first move;
and along the second arm, whose input is the rest of the input moved by `1` (`RowVisit.TensorMoves`). -/
theorem RowVisitsAt.move_one {v₀ v : RowVisit S H Z (fun z => (AL z).Sel) d} {q : ℕ}
    (hv : RowVisitsAt code act inProgram outP ws AL HoutL carries island v₀ v q) (D : Z → Prop)
    (hinC : ∀ f g : CExpr S, inProgram (.comp f g) = inProgram f)
    (hmm : ∀ z (a : R.Perms) (l : H) (x : (AL z).Sel), (AL z).move 1 l ((AL z).move a l x) = (AL z).move a l x)
    (h0 : ∀ z, D z → (AL z).move 1 (permLift (inProgram v₀.node) v₀.ρ) (v₀.σ z) = v₀.σ z)
    (hc : ∀ w q', RowVisitsAt code act inProgram outP ws AL HoutL carries island v₀ w q' → ∀ f g, w.node = .comp f g →
      (island (.comp f g) || occReadNode carries f g) = false → ∀ z, D z →
        w.CompRelift readers code act inProgram outP ws AL HoutL f g z)
    (ht : ∀ w q', RowVisitsAt code act inProgram outP ws AL HoutL carries island v₀ w q' → ∀ f g, w.node = .tensor f g →
      ∀ z, D z → w.TensorMoves readers code act inProgram outP ws AL f g z) :
    ∀ z, D z → (AL z).move 1 (permLift (inProgram v.node) v.ρ) (v.σ z) = v.σ z := by
  induction hv with
  | root => exact h0
  | @compL w f g _ _ hn _ ih =>
      intro z hz
      show (AL z).move 1 (permLift (inProgram f) w.ρ) (w.σ z) = w.σ z
      rw [← hinC f g, ← hn]
      exact ih z hz
  | @compR w f g q' hw hn hi _ =>
      intro z hz
      exact hc w q' hw f g hn hi z hz
  | tensorL _ _ _ =>
      intro z _
      exact hmm z _ _ _
  | @tensorR w f g q' hw hn ih =>
      intro z hz
      have h1 := (ht w q' hw f g hn z hz).2
      rw [← hn, ih z hz] at h1
      exact h1.symm

end MoveOne


section Agree

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {N q : ℕ}
  {Wk : CoreWalk R S H d mv (Fin N → Fin q)} {Ev : CoreEval Wk M hsize Λ val}
  {ok : H → Fin M.blocks → Prop} {D : (Fin N → Fin q) → Prop} {localL stripL leafL : ℕ → Bool} {nC : ℕ}
  {carries : Fin S.coupons → Bool} {turnsL turnsProgram : CExpr S → ℕ → H → (Fin N → Fin q) → List (Fin d)}

variable (D) in
/-- **Two visits of the walk of a core agreeing on a domain**: the same node, offset, right lift, codes, label and
twists, and the same input and output selected words at the tuples of the domain. -/
def CoreVisit.AgreeOn (w w' : CoreVisit.Of Wk) : Prop :=
  w.row.node = w'.row.node ∧ w.row.off = w'.row.off ∧ w.row.ρ = w'.row.ρ ∧ w.row.y = w'.row.y ∧ w.s = w'.s ∧
    w.tw = w'.tw ∧ ∀ z, D z → w.row.σ z = w'.row.σ z ∧ w.sv z = w'.sv z

/-- **The arms of visits agreeing on a domain agree on it.** -/
theorem CoreVisit.agreeOn_arms {w w' : CoreVisit.Of Wk} (h : CoreVisit.AgreeOn D w w') (f g : CExpr S) :
    CoreVisit.AgreeOn D (CoreVisit.armCL Wk w f g) (CoreVisit.armCL Wk w' f g) ∧
      CoreVisit.AgreeOn D (CoreVisit.armCR Wk w f g) (CoreVisit.armCR Wk w' f g) ∧
      CoreVisit.AgreeOn D (CoreVisit.armTL Wk w f g) (CoreVisit.armTL Wk w' f g) ∧
      CoreVisit.AgreeOn D (CoreVisit.armTR Wk w f g) (CoreVisit.armTR Wk w' f g) := by
  obtain ⟨⟨nd, o, ρ, y, σ⟩, s, tw, sv⟩ := w
  obtain ⟨⟨nd', o', ρ', y', σ'⟩, s', tw', sv'⟩ := w'
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  dsimp only at h1 h2 h3 h4 h5 h6 h7
  subst h1 h2 h3 h4 h5 h6
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, fun z hz => h7 z hz⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun z hz => ⟨?_, (h7 z hz).2⟩⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun z hz => ⟨?_, ?_⟩⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun z hz => ⟨?_, ?_⟩⟩⟩
  · exact congrArg (fun t => outOL Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws (Wk.AL z) (Wk.HoutL z) f
      ((y z).take (nVars f)) o ρ ((Wk.AL z).move 1 (permLift (Wk.inProgram f) ρ) t)) (h7 z hz).1
  · exact congrArg (fun t => (Wk.AL z).move (topCL Wk.code Wk.act Wk.inProgram Wk.outP g ((y z).drop (nVars f)) ρ *
      Wk.act (permTwist (Wk.inProgram g) (Wk.outP g) ρ) 1) (permLift (Wk.inProgram f) (permLift (Wk.outP g) ρ))
        ((Wk.AL z).take (inLen Wk.ws f) t)) (h7 z hz).1
  · exact congrArg ((Wk.AL z).take (outLenC Wk.ws f)) (h7 z hz).2
  · exact congrArg ((Wk.AL z).drop (inLen Wk.ws f)) (h7 z hz).1
  · exact congrArg ((Wk.AL z).drop (outLenC Wk.ws f)) (h7 z hz).2

/-- **The visits reached from roots agreeing on a domain agree on it**: every visit reached from the second root,
with its first token and the index of its first definition, is matched by an agreeing one reached from the first. -/
theorem coreReachedAt_agreeOn {p₀ p₀' p : CoreVisit.Of Wk × ℕ × ℕ} (h₀ : CoreVisit.AgreeOn D p₀.1 p₀'.1)
    (h₁ : p₀.2.1 = p₀'.2.1) (h₂ : p₀.2.2 = p₀'.2.2) (hR : CoreReachedAt Wk Ev leafL nC carries p₀' p) :
    ∃ w, CoreReachedAt Wk Ev leafL nC carries p₀ (w, p.2.1, p.2.2) ∧ CoreVisit.AgreeOn D w p.1 := by
  unfold CoreReachedAt at hR
  induction hR with
  | root => exact ⟨p₀.1, by rw [← h₁, ← h₂]; exact WalkVisits.root, h₀⟩
  | @compL v f g _ hn hi ih =>
      obtain ⟨w, hw, ha⟩ := ih
      have hn' : w.row.node = .comp f g := ha.1.trans hn
      exact ⟨CoreVisit.armCL Wk w f g, WalkVisits.compL (v := (w, v.2.1, v.2.2)) hw hn' hi,
        (CoreVisit.agreeOn_arms ha f g).1⟩
  | @compR v f g _ hn hi ih =>
      obtain ⟨w, hw, ha⟩ := ih
      have hn' : w.row.node = .comp f g := ha.1.trans hn
      exact ⟨CoreVisit.armCR Wk w f g, WalkVisits.compR (v := (w, v.2.1, v.2.2)) hw hn' hi,
        (CoreVisit.agreeOn_arms ha f g).2.1⟩
  | @tensorL v f g _ hn ih =>
      obtain ⟨w, hw, ha⟩ := ih
      have hn' : w.row.node = .tensor f g := ha.1.trans hn
      exact ⟨CoreVisit.armTL Wk w f g, WalkVisits.tensorL (v := (w, v.2.1, v.2.2)) hw hn',
        (CoreVisit.agreeOn_arms ha f g).2.2.1⟩
  | @tensorR v f g _ hn ih =>
      obtain ⟨w, hw, ha⟩ := ih
      have hn' : w.row.node = .tensor f g := ha.1.trans hn
      exact ⟨CoreVisit.armTR Wk w f g, WalkVisits.tensorR (v := (w, v.2.1, v.2.2)) hw hn',
        (CoreVisit.agreeOn_arms ha f g).2.2.2⟩

/-- **The places of the readings of a core hold at a root agreeing on the domain.** -/
theorem CoreReadPlaces.congr_agreeOn {Δ Θ : Type} {r Kmax Omax : ℕ} {ξ : ℕ → CoreShape Kmax Omax} {posR : ℕ → ℕ}
    {posD : ℕ → Fin M.blocks → ℕ} {tokOfBlock : ℕ → ℕ} {readL : List Δ} {valsR : Δ → List (Fin r)}
    {labR : Δ → (Fin N → Fin q) → Fin r} {dirL : List Θ} {labD : Θ → (Fin N → Fin q) → Fin r}
    {hdir : coreDirN Ev.P + 1 ≤ r} {a a' : CoreVisit.Of Wk} {tq β : ℕ}
    (h : CoreReadPlaces Wk Ev ok D localL stripL leafL nC carries turnsL turnsProgram ξ posR posD tokOfBlock readL valsR
      labR dirL labD hdir (a, tq, β)) (ha : CoreVisit.AgreeOn D a a') :
    CoreReadPlaces Wk Ev ok D localL stripL leafL nC carries turnsL turnsProgram ξ posR posD tokOfBlock readL valsR
      labR dirL labD hdir (a', tq, β) where
  hposLeaf w tv st hR hk := by
    obtain ⟨w₁, hR₁, hw⟩ := coreReachedAt_agreeOn (p₀ := (a, tq, β)) (p₀' := (a', tq, β)) ha rfl rfl hR
    obtain ⟨⟨nd, o, ρ, y, σ⟩, s, tw, sv⟩ := w
    obtain ⟨⟨nd', o', ρ', y', σ'⟩, s', tw', sv'⟩ := w₁
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hw
    dsimp only at h1 h2 h3 h4 h5 h6 h7
    subst h1 h2 h3 h4 h5 h6
    obtain ⟨dsc, e1, e2, e3⟩ := h.hposLeaf _ tv st hR₁ hk
    exact ⟨dsc, e1, e2, fun z hz => (e3 z hz).trans (congrArg (fun t => valueCode readers d (ξ (EvenProg.rootAt tv nd'))
      (y' z ++ turnsProgram nd' o' ρ' z, (Wk.code (tw' z) : ℕ), (Wk.AL z).den t)) (h7 z hz).2)⟩
  hposLocal w tv st f g hR hn hk := by
    obtain ⟨w₁, hR₁, hw⟩ := coreReachedAt_agreeOn (p₀ := (a, tq, β)) (p₀' := (a', tq, β)) ha rfl rfl hR
    obtain ⟨⟨nd, o, ρ, y, σ⟩, s, tw, sv⟩ := w
    obtain ⟨⟨nd', o', ρ', y', σ'⟩, s', tw', sv'⟩ := w₁
    obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := hw
    dsimp only at h1 h2 h3 h4 h5 h6
    subst h1 h2 h3 h4 h5 h6
    exact h.hposLocal ⟨⟨nd', o', ρ', y', σ'⟩, s', tw', sv'⟩ tv st f g hR₁ hn hk
  hposD w tv st f g hR hn hk col := by
    obtain ⟨w₁, hR₁, hw⟩ := coreReachedAt_agreeOn (p₀ := (a, tq, β)) (p₀' := (a', tq, β)) ha rfl rfl hR
    obtain ⟨⟨nd, o, ρ, y, σ⟩, s, tw, sv⟩ := w
    obtain ⟨⟨nd', o', ρ', y', σ'⟩, s', tw', sv'⟩ := w₁
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hw
    dsimp only at h1 h2 h3 h4 h5 h6 h7
    subst h1 h2 h3 h4 h5 h6
    obtain ⟨dsc, e1, e2⟩ := h.hposD _ tv st f g hR₁ hn hk col
    refine ⟨dsc, e1, fun z hz => ?_⟩
    have he : Ev.eval z nd' (y' z) o' ρ' (tw' z) s' (sv' z) col = Ev.eval z nd' (y' z) o' ρ' (tw' z) s' (sv z) col :=
      congrArg (fun t => Ev.eval z nd' (y' z) o' ρ' (tw' z) s' t col) (h7 z hz.2.1).2
    have hz' : CoreVisit.entryNZ Wk Ev ok D ⟨⟨nd', o', ρ', y', σ'⟩, s', tw', sv'⟩ col z :=
      ⟨hz.1, hz.2.1, by
        obtain ⟨g', r', hgr⟩ := hz.2.2
        exact ⟨g', r', he.trans hgr⟩⟩
    rw [e2 z hz']
    simp only [dirLabel, CoreVisit.entryOf, he]
    rfl

/-- **The shapes of the readings of a core hold at a visit agreeing on the domain.** -/
theorem CoreReadShapes.congr_agreeOn {Kmax Omax : ℕ} {ξ : ℕ → CoreShape Kmax Omax} {tokOfBlock : ℕ → ℕ}
    {v v' : CoreVisit.Of Wk} {cl U : CExpr S} {tq β : ℕ}
    (h : CoreReadShapes Wk Ev D localL stripL leafL nC carries turnsL turnsProgram ξ tokOfBlock v cl U tq β)
    (ha : CoreVisit.AgreeOn D v v') :
    CoreReadShapes Wk Ev D localL stripL leafL nC carries turnsL turnsProgram ξ tokOfBlock v' cl U tq β where
  hlenY z hz := by
    rw [← ha.2.2.2.1]
    exact h.hlenY z hz
  hshapeLeaf w tv st hR hk := by
    obtain ⟨w₁, hR₁, hw⟩ := coreReachedAt_agreeOn (p₀ := (CoreVisit.armCR Wk v cl U, tq, β))
      (p₀' := (CoreVisit.armCR Wk v' cl U, tq, β)) (CoreVisit.agreeOn_arms ha cl U).2.1 rfl rfl hR
    obtain ⟨⟨nd, o, ρ, y, σ⟩, s, tw, sv⟩ := w
    obtain ⟨⟨nd', o', ρ', y', σ'⟩, s', tw', sv'⟩ := w₁
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hw
    dsimp only at h1 h2 h3 h4 h5 h6 h7
    subst h1 h2 h3 h4 h5 h6
    obtain ⟨k, m, hξ, hkm⟩ := h.hshapeLeaf _ tv st hR₁ hk
    exact ⟨k, m, hξ, fun z hz => ⟨(hkm z hz).1,
      (congrArg (fun t => ((Wk.AL z).den t).length) (h7 z hz).2).symm.trans (hkm z hz).2⟩⟩
  hshapeLocal w tv st f g hR hn hk := by
    obtain ⟨w₁, hR₁, hw⟩ := coreReachedAt_agreeOn (p₀ := (CoreVisit.armCR Wk v cl U, tq, β))
      (p₀' := (CoreVisit.armCR Wk v' cl U, tq, β)) (CoreVisit.agreeOn_arms ha cl U).2.1 rfl rfl hR
    obtain ⟨⟨nd, o, ρ, y, σ⟩, s, tw, sv⟩ := w
    obtain ⟨⟨nd', o', ρ', y', σ'⟩, s', tw', sv'⟩ := w₁
    obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := hw
    dsimp only at h1 h2 h3 h4 h5 h6
    subst h1 h2 h3 h4 h5 h6
    exact h.hshapeLocal ⟨⟨nd', o', ρ', y', σ'⟩, s', tw', sv'⟩ tv st f g hR₁ hn hk

end Agree

end SymPlGH.Evaluation.Odd.Record
