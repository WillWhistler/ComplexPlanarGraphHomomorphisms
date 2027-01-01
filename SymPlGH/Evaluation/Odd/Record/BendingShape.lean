module

public import SymPlGH.Evaluation.Odd.Record.Bending

/-!
# The bent record has the shape of (Section 15)

Lemma 15.23 (inside the perimeter a tree whose coupons have one reference
port and their arms; outside, a noncrossing matching of the perimeter; the arcs are closed by the
ordered caps, each next arc joining consecutive remaining positions).

* `treeSynComplete`: every tree state of `IsTreeState` is the expression of a `TreeSyn`.
* `bend_flat`: the bent tree state is built from states, states inserted at gaps, readers and
  juxtaposition (`IsFlatTreeState`).
* `pairCaps_capSystem`: the caps of the pairs followed by a cap system form a cap system; each cap
  joins two adjacent letters of the current word.
* `bendShape`: `BendShape B`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.Bend

open SymPlGH.Evaluation.Odd.Record

variable {n : ℕ} {S S' : CouponSignature n} {dual : Fin n → Fin n}

/-- Flat tree states are invariant under casting the output word. -/
theorem IsFlatTreeState.cast_cod {w w' : List (Fin n)} (h : w = w') {t : Expr S [] w}
    (ht : IsFlatTreeState t) : IsFlatTreeState (castExpr rfl h t) := by
  subst h; exact ht

/-- A state coupon cast to its output word is a flat tree state. -/
theorem IsFlatTreeState.castState (k : Fin S.coupons) (hin : S.input k = []) {v : List (Fin n)}
    (hv : S.output k = v) : IsFlatTreeState (castExpr hin hv (Expr.coupon k)) := by
  subst hv; exact IsFlatTreeState.state k hin

variable (B : BendSignature S S' dual)

/-- **The bent tree state is a tree state without grows** (Section 15). -/
theorem bend_flat : ∀ {w : List (Fin n)} (y : TreeSyn S w), IsFlatTreeState (y.bend B).tree
  | _, .state k h => by
    simp only [TreeSyn.bend, bentState]
    exact IsFlatTreeState.castState _ _ _
  | _, .grow s k h => by
    simp only [TreeSyn.bend, bentGrow]
    refine IsFlatTreeState.cast_cod _ (IsFlatTreeState.read _ (IsFlatTreeState.cast_cod _
      (IsFlatTreeState.read _ (IsFlatTreeState.cast_cod _ (IsFlatTreeState.insert _ _ _
        (IsFlatTreeState.cast_cod _ (bend_flat s)))))))
  | _, .read s => by
    simp only [TreeSyn.bend, bentRead]
    exact IsFlatTreeState.cast_cod _ (IsFlatTreeState.read _ (IsFlatTreeState.cast_cod _ (bend_flat s)))
  | _, .juxtapose s s' => by
    simp only [TreeSyn.bend, bentJuxtapose]
    exact IsFlatTreeState.cast_cod _ (IsFlatTreeState.juxtapose _ _ (bend_flat s) (bend_flat s'))

/-- Cap systems are invariant under casting the input word. -/
theorem IsCapSystem.castDom {w w' : List (Fin n)} (h : w = w') {c : Expr S' w []}
    (hc : IsCapSystem c) : IsCapSystem (castExpr h rfl c) := by
  subst h; exact hc

/-- The caps of a gap followed by a cap system form a cap system. -/
theorem closeGap_capSystem (pre : List (Fin n)) : ∀ (ps post : List (Fin n))
    (k : Expr S' (pre ++ post) []), IsCapSystem k → IsCapSystem (closeGap B pre ps post k)
  | [], post, k, hk => by
    simp only [closeGap]; exact IsCapSystem.castDom _ hk
  | p :: ps, post, k, hk => by
    simp only [closeGap]
    exact IsCapSystem.castDom _ (IsCapSystem.cap _ (B.capOf_output p) _
      (IsCapSystem.castDom _ (closeGap_capSystem pre ps post k hk)))

/-- **The caps of the pairs followed by a cap system form a cap system** (Section 15). -/
theorem pairCaps_capSystem : ∀ (pre : List (Fin n)) (G : List (List (Fin n) × Fin n))
    (fin : List (Fin n)) (rest : Expr S' (pre ++ G.map Prod.snd) []), IsCapSystem rest →
      IsCapSystem (pairCaps B pre G fin rest)
  | pre, [], fin, rest, h => by
    simp only [pairCaps]
    exact IsCapSystem.castDom _ (closeGap_capSystem B _ _ _ _ (IsCapSystem.castDom _ h))
  | pre, (ps, x) :: G, fin, rest, h => by
    simp only [pairCaps]
    exact IsCapSystem.castDom _ (closeGap_capSystem B _ _ _ _ (IsCapSystem.castDom _
      (pairCaps_capSystem (pre ++ [x]) G fin _ (IsCapSystem.castDom _ h))))

/-- Embedding commutes with casting the output word. -/
theorem embedExpr_castCod {u v v' : List (Fin n)} (h : v = v') (e : Expr S u v) :
    embedExpr B (h ▸ e : Expr S u v') = h ▸ embedExpr B e := by
  subst h; rfl

/-- A cap coupon followed by a cap system, with cast words, is a cap system. -/
theorem IsCapSystem.castCap {l r u : List (Fin n)} (k : Fin S'.coupons) (hin : S'.input k = u)
    (hout : S'.output k = []) {rest : Expr S' (l ++ [] ++ r) []} (hr : IsCapSystem rest) :
    IsCapSystem (Expr.comp (Expr.tensor (Expr.tensor (Expr.id l)
      (castExpr hin hout (Expr.coupon k))) (Expr.id r)) rest) := by
  subst hin; exact IsCapSystem.cap k hout rest hr

/-- Two successive casts of an expression compose. -/
theorem castExpr_trans {u u' v v' v'' : List (Fin n)} (hu : u = u') (hv : v = v') (hv' : v' = v'')
    (e : Expr S' u v) : (hv' ▸ castExpr hu hv e : Expr S' u' v'') = castExpr hu (hv.trans hv') e := by
  subst hu hv hv'; rfl

/-- **Embedding keeps cap systems.** -/
theorem embedExpr_capSystem {w : List (Fin n)} {c : Expr S w []} (hc : IsCapSystem c) :
    IsCapSystem (embedExpr B c) := by
  induction hc with
  | done => exact IsCapSystem.done
  | @cap l r k hk rest _ ih =>
    show IsCapSystem (Expr.comp (Expr.tensor (Expr.tensor (Expr.id l)
      (embedExpr B (hk ▸ Expr.coupon k : Expr S (S.input k) []))) (Expr.id r)) (embedExpr B rest))
    rw [embedExpr_castCod]
    simp only [embedExpr]
    rw [castExpr_trans]
    exact IsCapSystem.castCap _ _ _ ih

/-- **The bent record has the shape of Lemma 15.23.** -/
theorem bendShape : BendShape B := by
  intro w y c hc
  exact ⟨bend_flat B y, IsCapSystem.castDom _ (pairCaps_capSystem B _ _ _ _
    (IsCapSystem.castDom _ (embedExpr_capSystem B hc)))⟩

end SymPlGH.Evaluation.Odd.Record.Bend
