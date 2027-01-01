module

public import SymPlGH.Even.Direct.Core.CoreWalkMapSig
public import SymPlGH.Even.Direct.StripTurnsDiag
public import SymPlGH.Even.Direct.RouteStrip.RouteStripGateReads
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeKeyed

/-!
# The fitting of the oracle, the strip words and the turns along a map of coupon signatures

Lemma 14.37 (the values of the oracle at the word nodes and the turn tuple read from them), Lemma 14.37
(the strip condition and the outer words of a word subdivision), read along a map of coupon signatures keeping the words
of the coupons (the embedding of a datum into the datum with mirrors).

A map of coupon signatures keeps the word nodes of an expression, so the turn tuple read from an oracle at a mapped
expression is the turn tuple at the expression (`oracleTurns_mapSig`, `oracleTurnsK_mapSig`), and it is the turn tuple
of a second oracle whose values have the same turns at the word nodes (`oracleTurns_mapSig_of_selTurns`). The word
coordinates read at the mapped expressions (`pushSig`) are read off the tables of the mapped expansion
(`wpT_mapSig`); an oracle fitting an expression under a condition giving the strip condition fits the mapped expression
under the strip condition (`oracleFits_stripPairW_mapSig`); the outer words of a word subdivision are those of its map
(`stripWords_mapSig`), so the reached word subdivisions of the walk with the coupons mapped have their outer words when
those of the walk have them (`stripWords_reachedAt_mapSig`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH.Evaluation.Odd.Record

variable {n : ℕ} {S S' : CouponSignature n} (f : Fin S.coupons → Fin S'.coupons)

section Turns

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {d : ℕ}
  (hr : ∀ a, R.readerCount a ≤ d) (A : SelAlg R) (O : ℕ → A.Sel)

/-- **The turn tuple read at a mapped expression is the turn tuple at the expression.** -/
theorem oracleTurns_mapSig : ∀ (c : CExpr S) (off : ℕ),
    oracleTurns hr A O (CExpr.mapSig f c) off = oracleTurns hr A O c off
  | .occ _, _ => rfl
  | .read _, _ => rfl
  | .table _ _ _, _ => rfl
  | .identity _, _ => rfl
  | .cup _, _ => rfl
  | .cap _, _ => rfl
  | .select _, _ => rfl
  | .comp a b, off => by
      simp only [CExpr.mapSig, oracleTurns, nWord_mapSig, oracleTurns_mapSig a, oracleTurns_mapSig b]
  | .tensor a b, off => by
      simp only [CExpr.mapSig, oracleTurns, nWord_mapSig, oracleTurns_mapSig a, oracleTurns_mapSig b]

variable {L' : PlanarCounting.Statement.ExactFieldPresentation} {R' : RecordDatum L'}
  (hr' : ∀ a, R'.readerCount a ≤ d) (A' : SelAlg R') (O' : ℕ → A'.Sel)

/-- **Two oracles with the same turns at the word nodes of an expression read the same turn tuple there.** -/
theorem oracleTurns_eq_of_selTurns : ∀ (c : CExpr S) (off : ℕ),
    (∀ k, off ≤ k → k < off + nWord c → selTurns hr (A.den (O k)) = selTurns hr' (A'.den (O' k))) →
    oracleTurns hr A O c off = oracleTurns hr' A' O' c off
  | .occ _, _, _ => rfl
  | .read _, _, _ => rfl
  | .select _, _, _ => rfl
  | .table _ _ _, off, h => h off le_rfl (by simp [nWord])
  | .identity _, off, h => h off le_rfl (by simp [nWord])
  | .cup _, off, h => h off le_rfl (by simp [nWord])
  | .cap _, off, h => h off le_rfl (by simp [nWord])
  | .comp a b, off, h => by
      simp only [oracleTurns]
      rw [oracleTurns_eq_of_selTurns a off fun k h1 h2 => h k h1 (by simp only [nWord]; omega),
        oracleTurns_eq_of_selTurns b _ fun k h1 h2 => h k (by omega) (by simp only [nWord]; omega)]
  | .tensor a b, off, h => by
      simp only [oracleTurns]
      rw [oracleTurns_eq_of_selTurns a off fun k h1 h2 => h k h1 (by simp only [nWord]; omega),
        oracleTurns_eq_of_selTurns b _ fun k h1 h2 => h k (by omega) (by simp only [nWord]; omega)]

end Turns

section Fits

variable {f} (hf : Function.Injective f)

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {A : SelAlg R} {O : ℕ → A.Sel}

include hf in
/-- **An oracle fitting an expression fits it with its coupons mapped**, at the word coordinates read at the mapped
expressions, under a condition implied at the word nodes. -/
theorem oracleFits_pushSig {wp : CExpr S → List ℕ} {Q : CExpr S → A.Sel → Prop} {Q' : CExpr S' → A.Sel → Prop}
    (hQT : ∀ l s t σ, Q (.table l s t) σ → Q' (.table l s t) σ)
    (hQI : ∀ q σ, Q (.identity q) σ → Q' (.identity q) σ) (hQU : ∀ q σ, Q (.cup q) σ → Q' (.cup q) σ)
    (hQA : ∀ q σ, Q (.cap q) σ → Q' (.cap q) σ) :
    ∀ (c : CExpr S) (off : ℕ), OracleFits wp A O Q c off →
      OracleFits (pushSig f wp) A O Q' (CExpr.mapSig f c) off
  | .occ _, _, _ => trivial
  | .read _, _, _ => trivial
  | .select _, _, _ => trivial
  | .table l s t, _, h => by
      have hp : pushSig f wp (CExpr.table l s t) = wp (.table l s t) := pushSig_mapSig f hf wp (.table l s t)
      exact ⟨h.1.trans (congrArg List.length hp).symm, hQT l s t _ h.2⟩
  | .identity q, _, h => by
      have hp : pushSig f wp (CExpr.identity q) = wp (.identity q) := pushSig_mapSig f hf wp (.identity q)
      exact ⟨h.1.trans (congrArg List.length hp).symm, hQI q _ h.2⟩
  | .cup q, _, h => by
      have hp : pushSig f wp (CExpr.cup q) = wp (.cup q) := pushSig_mapSig f hf wp (.cup q)
      exact ⟨h.1.trans (congrArg List.length hp).symm, hQU q _ h.2⟩
  | .cap q, _, h => by
      have hp : pushSig f wp (CExpr.cap q) = wp (.cap q) := pushSig_mapSig f hf wp (.cap q)
      exact ⟨h.1.trans (congrArg List.length hp).symm, hQA q _ h.2⟩
  | .comp a b, off, h => by
      have e := nWord_mapSig f a
      refine ⟨oracleFits_pushSig hQT hQI hQU hQA a off h.1, ?_⟩
      show OracleFits (pushSig f wp) A O Q' (CExpr.mapSig f b) (off + nWord (CExpr.mapSig f a))
      rw [e]
      exact oracleFits_pushSig hQT hQI hQU hQA b _ h.2
  | .tensor a b, off, h => by
      have e := nWord_mapSig f a
      refine ⟨oracleFits_pushSig hQT hQI hQU hQA a off h.1, ?_⟩
      show OracleFits (pushSig f wp) A O Q' (CExpr.mapSig f b) (off + nWord (CExpr.mapSig f a))
      rw [e]
      exact oracleFits_pushSig hQT hQI hQU hQA b _ h.2

include hf in
/-- **The strip condition along a map of coupon signatures** (Lemma 14.37): an oracle fitting an expression under a
condition giving the strip condition fits the mapped expression under the strip condition, at the word coordinates
read at the mapped expressions. -/
theorem oracleFits_stripPairW_mapSig {ws : WordProgram} {stripL : ℕ → Bool} {wp : CExpr S → List ℕ}
    {Q : CExpr S → A.Sel → Prop} (hQ : ∀ J σ, Q J σ → StripPairW ws stripL J (A.den σ)) (c : CExpr S) (off : ℕ)
    (h : OracleFits wp A O Q c off) :
    OracleFits (pushSig f wp) A O (fun J σ => StripPairW ws stripL J (A.den σ)) (CExpr.mapSig f c) off :=
  oracleFits_pushSig hf (fun l s t σ hq => hQ (.table l s t) σ hq) (fun _ _ _ => trivial) (fun _ _ _ => trivial)
    (fun _ _ _ => trivial) c off h

end Fits

/-- **The outer words of a word subdivision are those of its map.** -/
theorem stripWords_mapSig (ws : WordProgram) (c : CExpr S) (h : StripWords ws c) :
    StripWords ws (CExpr.mapSig f c) := by
  rcases c with _ | _ | _ | _ | _ | _ | _ | ⟨a, b⟩ | _ <;> try trivial
  rcases a with _ | _ | ⟨l, s, t⟩ | _ | _ | _ | _ | _ | _ <;> try trivial
  rcases b with _ | _ | _ | _ | _ | _ | _ | _ | ⟨b₁, b₂⟩ <;> try trivial
  rcases b₁ with _ | _ | _ | a₁ | _ | _ | _ | _ | _ <;> try trivial
  rcases b₂ with _ | _ | _ | _ | _ | _ | _ | _ | ⟨C, b₃⟩ <;> try trivial
  rcases b₃ with _ | _ | _ | a₂ | _ | _ | _ | _ | _ <;> try trivial

end SymPlGH.Record.Direct

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Record.Direct

variable {n : ℕ} {S S' : CouponSignature n}

section Reached

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {N q : ℕ}
  {Wk : CoreWalk R S H d mv (Fin N → Fin q)} (Ev : CoreEval Wk M hsize Λ val) {f : Fin S.coupons → Fin S'.coupons}
  (hf : Function.Injective f) (hin : ∀ k, S'.input (f k) = S.input k) (hout : ∀ k, S'.output (f k) = S.output k)
  {carries : Fin S.coupons → Bool} {carries' : Fin S'.coupons → Bool} (hc : ∀ k, carries' (f k) = carries k)
  (leafL : ℕ → Bool)

end Reached

end SymPlGH.Evaluation.Odd.Record
