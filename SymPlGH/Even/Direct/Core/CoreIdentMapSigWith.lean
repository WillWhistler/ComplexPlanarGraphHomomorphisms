module

public import SymPlGH.Even.Direct.Core.CoreWalkMapSigWithOf
public import SymPlGH.Even.Direct.RouteCore.RouteCoreIdentO

/-!
# The output classes at the identities reached from a mapped root, at the permutations `i` and `o`

Lemma 14.36 (the word tables of the outer identities), read along a map of coupon signatures into the
walk with its coupons mapped at given input and output permutations.

The visits reached from a mapped root in the walk at the permutations `i` and `o` are the maps of the visits reached
(`CoreReachedAt.of_mapSigWith`), with the same kind, offset and lifts. So when at every identity reached by the walk
the output classes are a relation at an index, at every identity reached from the mapped root the output classes read
at the mapped visits are that relation at any index agreeing with it on the mapped identities
(`identO_mapSigWith`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Record.Direct

variable {n : ℕ} {S S' : CouponSignature n} {f : Fin S.coupons → Fin S'.coupons}
  {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {N q : ℕ}
  {Wk : CoreWalk R S H d mv (Fin N → Fin q)} (Ev : CoreEval Wk M hsize Λ val)
  (hf : Function.Injective f) (hin : ∀ k, S'.input (f k) = S.input k) (hout : ∀ k, S'.output (f k) = S.output k)
  {carries : Fin S.coupons → Bool} {carries' : Fin S'.coupons → Bool} (hc : ∀ k, carries' (f k) = carries k)
  (localL stripL leafL : ℕ → Bool) {i o : CExpr S' → H} (hi : ∀ c, i (CExpr.mapSig f c) = Wk.inProgram c)
  (ho : ∀ c, o (CExpr.mapSig f c) = Wk.outP c)

include hf hin hout hc hi ho in
/-- **The output classes at the identities reached from a mapped root pass from those of the walk**, at the
permutations `i` and `o`: a visit reached from the mapped root is the map of a reached visit with the same kind, offset
and lifts, and the index `g'` read at the mapped identities is the index `g` of the walk. -/
theorem identO_mapSigWith (nC : ℕ) {p₀ : CoreVisit.Of Wk × ℕ × ℕ} {α β : Type}
    (oc : CoreVisit.Of Wk → α → β → (Fin N → Fin q) → Prop)
    (g : CExpr S → ℕ → H → H → α → β → ℕ) (g' : CExpr S' → ℕ → H → H → α → β → ℕ)
    (hg : ∀ c off ρ s a b, coreKind localL stripL leafL c = .ident →
      g' (CExpr.mapSig f c) off ρ s a b = g c off ρ s a b)
    (D : (Fin N → Fin q) → Prop) (rel : ℕ → (Fin N → Fin q) → Prop)
    (h : ∀ w tv st, CoreReachedAt Wk Ev leafL nC carries p₀ (w, tv, st) →
      coreKind localL stripL leafL w.row.node = .ident → ∀ a b z,
        oc w a b z ↔ D z ∧ rel (g w.row.node w.row.off w.row.ρ w.s a b) z) :
    ∀ w tv st, CoreReachedAt (Wk.mapSigWith f i o) (Ev.mapSigWith i o) leafL nC carries' (coreAtMapSigWith f i o p₀)
      (w, tv, st) → coreKind localL stripL leafL w.row.node = .ident → ∀ a b z,
        PushVisit f Wk oc w a b z ↔ D z ∧ rel (g' w.row.node w.row.off w.row.ρ w.s a b) z := by
  intro w tv st hR hk a b z
  obtain ⟨⟨v, tv', st'⟩, hp, hR'⟩ := CoreReachedAt.of_mapSigWith Ev hf hin hout hc leafL hi ho nC hR
  simp only [coreAtMapSigWith, Prod.mk.injEq] at hp
  obtain ⟨rfl, rfl, rfl⟩ := hp
  have hk' : coreKind localL stripL leafL v.row.node = .ident := by
    rw [← coreKind_mapSig f localL stripL leafL v.row.node]
    exact hk
  have e := congrFun (pushVisit_comp_mapSigWith Wk hf i o oc) v
  have e' : PushVisit f Wk oc (CoreVisit.mapSigWith f Wk i o v) a b z = oc v a b z := by
    rw [e]
  rw [e']
  change oc v a b z ↔ D z ∧ rel (g' (CExpr.mapSig f v.row.node) v.row.off v.row.ρ v.s a b) z
  rw [hg _ _ _ _ _ _ hk']
  exact h v _ _ hR' hk' a b z

end SymPlGH.Evaluation.Odd.Record
