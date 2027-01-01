module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreSegAssembly
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeKeyed

/-!
# The readings of the island cores on a smaller domain and the turn tuples of agreeing oracles

See Section 14. The places and the shapes of the readings of a core
(`CoreReadPlaces`, `CoreReadShapes`) read the domain only through statements at its tuples and through the supports of
the rows, so they pass to any smaller domain (`CoreReadPlaces.mono_dom`, `CoreReadShapes.mono_dom`). The turn tuple of
an oracle depends only on the selected words of its values at the keys of the node (`oracleTurns_congr_den`), so the
turn tuple read off the first `KT + 1` slots of an oracle fitting a node with at most `KT` turn slots at every word
node is the turn tuple of any oracle with the same selected words at the keys of the node (`oracleTurnsK_eq_of_den`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Record.Direct (CExpr)
open EvenProg (rootAt)

section Den

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n}
  {d : ℕ}

/-- **The turn tuple of an oracle depends only on the selected words of its values at the keys of the node.** -/
theorem oracleTurns_congr_den (hr hr' : ∀ a, R.readerCount a ≤ d) {A A' : SelAlg R} {O : ℕ → A.Sel}
    {O' : ℕ → A'.Sel} : ∀ (c : CExpr S) (off : ℕ),
    (∀ k, off ≤ k → k < off + nWord c → A.den (O k) = A'.den (O' k)) →
      oracleTurns hr A O c off = oracleTurns hr' A' O' c off
  | .comp f g, off, h => by
      simp only [oracleTurns]
      rw [oracleTurns_congr_den hr hr' f off fun k h1 h2 => h k h1 (by simp only [nWord]; omega),
        oracleTurns_congr_den hr hr' g _ fun k h1 h2 => h k (by omega) (by simp only [nWord]; omega)]
  | .tensor f g, off, h => by
      simp only [oracleTurns]
      rw [oracleTurns_congr_den hr hr' f off fun k h1 h2 => h k h1 (by simp only [nWord]; omega),
        oracleTurns_congr_den hr hr' g _ fun k h1 h2 => h k (by omega) (by simp only [nWord]; omega)]
  | .table _ _ _, off, h => by simp only [oracleTurns, h off le_rfl (by simp [nWord])]
  | .identity _, off, h => by simp only [oracleTurns, h off le_rfl (by simp [nWord])]
  | .cup _, off, h => by simp only [oracleTurns, h off le_rfl (by simp [nWord])]
  | .cap _, off, h => by simp only [oracleTurns, h off le_rfl (by simp [nWord])]
  | .occ _, _, _ => rfl
  | .read _, _, _ => rfl
  | .select _, _, _ => rfl

end Den

section Domain

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {N q : ℕ}
  {Wk : CoreWalk R S H d mv (Fin N → Fin q)} {Ev : CoreEval Wk M hsize Λ val}
  {ok : H → Fin M.blocks → Prop} {D : (Fin N → Fin q) → Prop} {localL stripL leafL : ℕ → Bool} {nC : ℕ}
  {carries : Fin S.coupons → Bool} {turnsL turnsProgram : CExpr S → ℕ → H → (Fin N → Fin q) → List (Fin d)}

/-- **The places of the readings of a core on a smaller domain** (Lemma 14.36). -/
theorem CoreReadPlaces.mono_dom {Δ Θ : Type} {r Kmax Omax : ℕ} {ξ : ℕ → CoreShape Kmax Omax} {posR : ℕ → ℕ}
    {posD : ℕ → Fin M.blocks → ℕ} {tokOfBlock : ℕ → ℕ} {readL : List Δ} {valsR : Δ → List (Fin r)}
    {labR : Δ → (Fin N → Fin q) → Fin r} {dirL : List Θ} {labD : Θ → (Fin N → Fin q) → Fin r}
    {hdir : coreDirN Ev.P + 1 ≤ r} {p₀ : CoreVisit.Of Wk × ℕ × ℕ} {D' : (Fin N → Fin q) → Prop}
    (HP : CoreReadPlaces Wk Ev ok D localL stripL leafL nC carries turnsL turnsProgram ξ posR posD tokOfBlock readL valsR
      labR dirL labD hdir p₀) (hD : ∀ z, D' z → D z) :
    CoreReadPlaces Wk Ev ok D' localL stripL leafL nC carries turnsL turnsProgram ξ posR posD tokOfBlock readL valsR
      labR dirL labD hdir p₀ where
  hposLeaf w tv st hR hk := by
    obtain ⟨dsc, h1, h2, h3⟩ := HP.hposLeaf w tv st hR hk
    exact ⟨dsc, h1, h2, fun z hz => h3 z (hD z hz)⟩
  hposLocal w tv st f g hR hn hk := by
    obtain ⟨dsc, h1, h2, h3⟩ := HP.hposLocal w tv st f g hR hn hk
    exact ⟨dsc, h1, h2, fun z hz => h3 z (hD z hz)⟩
  hposD w tv st f g hR hn hk col := by
    obtain ⟨dsc, h1, h2⟩ := HP.hposD w tv st f g hR hn hk col
    refine ⟨dsc, h1, fun z hz => h2 z ?_⟩
    obtain ⟨e1, e2, e3⟩ := hz
    exact ⟨e1, hD z e2, e3⟩

/-- **The shapes of the readings of a core on a smaller domain** (Lemma 14.36). -/
theorem CoreReadShapes.mono_dom {Kmax Omax : ℕ} {ξ : ℕ → CoreShape Kmax Omax} {tokOfBlock : ℕ → ℕ}
    {v : CoreVisit.Of Wk} {cl U : CExpr S} {tq β : ℕ} {D' : (Fin N → Fin q) → Prop}
    (HS : CoreReadShapes Wk Ev D localL stripL leafL nC carries turnsL turnsProgram ξ tokOfBlock v cl U tq β)
    (hD : ∀ z, D' z → D z) :
    CoreReadShapes Wk Ev D' localL stripL leafL nC carries turnsL turnsProgram ξ tokOfBlock v cl U tq β where
  hlenY z hz := HS.hlenY z (hD z hz)
  hshapeLeaf w tv st hR hk := by
    obtain ⟨k, m, h1, h2⟩ := HS.hshapeLeaf w tv st hR hk
    exact ⟨k, m, h1, fun z hz => h2 z (hD z hz)⟩
  hshapeLocal w tv st f g hR hn hk := by
    obtain ⟨k, h1, h2⟩ := HS.hshapeLocal w tv st f g hR hn hk
    exact ⟨k, h1, fun z hz => h2 z (hD z hz)⟩

end Domain

end SymPlGH.Evaluation.Odd.Record
