module

public import SymPlGH.Even.Direct.RecordCompressed
public import SymPlGH.Evaluation.Odd.Record.LegCopies
public import SymPlGH.Even.Direct.Route.RouteIslandLeafWords

/-!
# Compressed expressions along a map of coupon signatures

Section 14 (the expansion of a compressed expression), read along a map of coupon signatures keeping the
words of the coupons (as the embedding of a datum into the datum with mirrors): the compressed expression with its
coupons mapped (`CExpr.mapSig`), the expansion with its tables, cups and caps mapped (`CompressedExpansion.mapSig`),
and the expansion of the mapped expression is the mapped expansion, with the same coordinates of the variables
(`CExpr.expandVars_mapSig`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH.Evaluation.Odd.Record

local notation "OX" => SymPlGH.Evaluation.Odd.Record.Expr

variable {n : ℕ} {S S' : CouponSignature n} (f : Fin S.coupons → Fin S'.coupons)
  (hin : ∀ k, S'.input (f k) = S.input k) (hout : ∀ k, S'.output (f k) = S.output k)

/-- **A compressed expression with its coupons mapped.** -/
def CExpr.mapSig : CExpr S → CExpr S'
  | .occ k => .occ (f k)
  | .read a => .read a
  | .table l s t => .table l s t
  | .identity w => .identity w
  | .cup w => .cup w
  | .cap w => .cap w
  | .select ls => .select ls
  | .comp a b => .comp (CExpr.mapSig a) (CExpr.mapSig b)
  | .tensor a b => .tensor (CExpr.mapSig a) (CExpr.mapSig b)

/-- **An expansion with its tables, cups and caps mapped.** -/
def CompressedExpansion.mapSig (X : CompressedExpansion S) : CompressedExpansion S' where
  letterOf := X.letterOf
  table l u v := (X.table l u v).map (SymPlGH.Evaluation.Odd.Record.Expr.mapSig f hin hout)
  cup w := (X.cup w).map (SymPlGH.Evaluation.Odd.Record.Expr.mapSig f hin hout)
  cap w := (X.cap w).map (SymPlGH.Evaluation.Odd.Record.Expr.mapSig f hin hout)

/-- The map of an expression with a cast source is the cast of its map. -/
theorem mapSig_castSource {u u' v : List (Fin n)} (h : u = u') (e : OX S u v) :
    SymPlGH.Evaluation.Odd.Record.Expr.mapSig f hin hout (castSource h e) = castSource h
        (SymPlGH.Evaluation.Odd.Record.Expr.mapSig f hin hout e) := by
  subst h
  rfl

/-- The readers of a word keep their map. -/
theorem mapSig_readsOn : ∀ w : List (Fin n), SymPlGH.Evaluation.Odd.Record.Expr.mapSig f hin hout (readsOn (S := S) w)
    = readsOn (S := S') w
  | [] => rfl
  | a :: w => by
      show SymPlGH.Evaluation.Odd.Record.Expr.mapSig f hin hout (castSource _
          (SymPlGH.Evaluation.Odd.Record.Expr.tensor (SymPlGH.Evaluation.Odd.Record.Expr.read a) (readsOn w))) =
        castSource _ (SymPlGH.Evaluation.Odd.Record.Expr.tensor (SymPlGH.Evaluation.Odd.Record.Expr.read a) (readsOn w))
      rw [mapSig_castSource]
      show castSource _ (SymPlGH.Evaluation.Odd.Record.Expr.tensor (SymPlGH.Evaluation.Odd.Record.Expr.read a)
          (SymPlGH.Evaluation.Odd.Record.Expr.mapSig f hin hout (readsOn w))) = _
      rw [mapSig_readsOn w]

/-- A cast expression is the expression in the sigma type. -/
theorem sigma_cast_eq {a b u v : List (Fin n)} (ha : a = u) (hb : b = v) (e : OX S' a b) :
    (⟨u, v, hb ▸ ha ▸ e⟩ : Σ u v, OX S' u v) = ⟨a, b, e⟩ := by
  subst ha hb
  rfl

/-- The map of a result of an expansion. -/
def mapRes (r : (Σ u v, OX S u v) × List ℕ) : (Σ u v, OX S' u v) × List ℕ :=
  (⟨r.1.1, r.1.2.1, SymPlGH.Evaluation.Odd.Record.Expr.mapSig f hin hout r.1.2.2⟩, r.2)

/-- **The expansion of a mapped compressed expression is the mapped expansion** (Lemma 14.34), with the same coordinates
of the variables: the map keeps the words of the coupons, the readers and the arities. -/
theorem CExpr.expandVars_mapSig (X : CompressedExpansion S) (ws : WordProgram) :
    ∀ c : CExpr S, CExpr.expandVars (CompressedExpansion.mapSig f hin hout X) ws (CExpr.mapSig f c) =
      (CExpr.expandVars X ws c).map (mapRes f hin hout)
  | .occ k => by
      show some (⟨_, _, SymPlGH.Evaluation.Odd.Record.Expr.coupon (f k)⟩, [0]) = some (mapRes f hin hout (⟨_, _,
          SymPlGH.Evaluation.Odd.Record.Expr.coupon k⟩, [0]))
      unfold mapRes
      simp only [Option.some.injEq, Prod.mk.injEq, and_true]
      exact (sigma_cast_eq (hin k) (hout k) (SymPlGH.Evaluation.Odd.Record.Expr.coupon (f k))).symm
  | .read _ => rfl
  | .table l s t => by
      show (Option.map (SymPlGH.Evaluation.Odd.Record.Expr.mapSig f hin hout) (X.table l _ _)).map _ = (Option.map _
          (X.table l _ _)).map _
      cases X.table l (portWordAt ws s) (portWordAt ws t) <;> rfl
  | .identity _ => rfl
  | .cup w => by
      show (Option.map (SymPlGH.Evaluation.Odd.Record.Expr.mapSig f hin hout) (X.cup _)).map _ = (Option.map _ (X.cup
          _)).map _
      cases X.cup (portWordAt ws w) <;> rfl
  | .cap w => by
      show (Option.map (SymPlGH.Evaluation.Odd.Record.Expr.mapSig f hin hout) (X.cap _)).map _ = (Option.map _ (X.cap
          _)).map _
      cases X.cap (portWordAt ws w) <;> rfl
  | .select ls => by
      simp only [CExpr.mapSig, CExpr.expandVars, Option.map_some, mapRes, mapSig_readsOn]
  | .comp a b => by
      have ha := CExpr.expandVars_mapSig X ws a
      have hb := CExpr.expandVars_mapSig X ws b
      simp only [CExpr.mapSig, CExpr.expandVars, ha, hb]
      cases CExpr.expandVars X ws a with
      | none => rfl
      | some ra =>
          cases CExpr.expandVars X ws b with
          | none => rfl
          | some rb =>
              obtain ⟨⟨u, v, e⟩, pf⟩ := ra
              obtain ⟨⟨v', w, e'⟩, pg⟩ := rb
              simp only [Option.map_some, mapRes]
              by_cases h : v' = v
              · subst h
                simp only [dite_true, Option.map_some, mapRes, SymPlGH.Evaluation.Odd.Record.Expr.arity_mapSig]
                rfl
              · simp only [h, dite_false, Option.map_none]
  | .tensor a b => by
      have ha := CExpr.expandVars_mapSig X ws a
      have hb := CExpr.expandVars_mapSig X ws b
      simp only [CExpr.mapSig, CExpr.expandVars, ha, hb]
      cases CExpr.expandVars X ws a with
      | none => rfl
      | some ra =>
          cases CExpr.expandVars X ws b with
          | none => rfl
          | some rb =>
              obtain ⟨⟨u, v, e⟩, pf⟩ := ra
              obtain ⟨⟨u', v', e'⟩, pg⟩ := rb
              simp only [Option.map_some, mapRes, SymPlGH.Evaluation.Odd.Record.Expr.arity_mapSig]
              rfl

/-- **A closed expansion stays closed along the map**, with the same coordinates. -/
theorem CExpr.expandVars_mapSig_closed (X : CompressedExpansion S) (ws : WordProgram) {c : CExpr S}
    {e : OX S [] []} {ps : List ℕ} (h : CExpr.expandVars X ws c = some (⟨[], [], e⟩, ps)) :
    CExpr.expandVars (CompressedExpansion.mapSig f hin hout X) ws (CExpr.mapSig f c) =
      some (⟨[], [], SymPlGH.Evaluation.Odd.Record.Expr.mapSig f hin hout e⟩, ps) := by
  rw [CExpr.expandVars_mapSig, h]
  rfl

end SymPlGH.Record.Direct
