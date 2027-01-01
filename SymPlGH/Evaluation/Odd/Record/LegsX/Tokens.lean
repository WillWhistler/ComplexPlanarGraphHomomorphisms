module

public import SymPlGH.Evaluation.Odd.Record.LegsX.Trees
public import SymPlGH.Evaluation.Odd.Record.Legs.Tokens

/-!
# The token word of an expansion into another alphabet

See Section 15.

As in `Legs.Tokens`: the expansion into another alphabet acts on token words by the token map `Legs.tokMap` of the
table of the words of the letters (`tokens_expandT_noRead`, `ptc_flat`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.LegsX

open SymPlGH.Evaluation.Odd.Record.Bend
open SymPlGH.Evaluation.Odd.Record.Legs (dTok flatN tokMap ptc ptN ptN_eq lastTok secTok ptc_append length_ptc Safe
  secTok_append lastTok_append locTok tokMap_safe ptc_local NoRead readLayerOf_noRead noRead_castExpr
  noRead_safe noRead_capSystem tokens_readHead eqRec_dom_eq_castExpr eqRec_cod_eq_castExpr readHead)

variable {n m : ℕ} {S : CouponSignature n} {S' : CouponSignature m} {word : Fin n → List (Fin m)}

variable (wordT : List (List ℕ)) (B : ExpandSig S S' word)

/-- The table of the words of the letters. -/
def WordTable : Prop := ∀ a : Fin n, wordT.getD a.val [] = (word a).map Fin.val

theorem flatN_map (htab : WordTable (word := word) wordT) :
    ∀ w : List (Fin n), flatN wordT (w.map Fin.val) = (flatWord word w).map Fin.val
  | [] => rfl
  | a :: w => by
    simp only [flatN, List.map_cons, List.flatMap_cons] at *
    rw [htab a, flatWord_cons, List.map_append]
    congr 1
    exact flatN_map htab w

/-- **The expansion of an expression without readers is the token map letter by letter.** -/
theorem tokens_expandT_noRead (htab : WordTable (word := word) wordT) (hemb : ∀ k, (B.emb k).val = k.val) :
    ∀ {u v : List (Fin n)} (e : Expr S u v), NoRead e →
      (expandT B e).tokens = e.tokens.map (locTok wordT)
  | _, _, .coupon k, _ => by
    simp only [expandT, tokens_castExpr, Expr.tokens, hemb, List.map_cons, List.map_nil]
    rfl
  | _, _, .id w, _ => by
    simp [expandT, Expr.tokens, locTok, tokMap, dTok, flatN_map wordT htab]
  | _, _, .read _, h => h.elim
  | _, _, .comp f g, h => by
    rw [expandT, readLayerOf_noRead h.2]
    simp only [Expr.tokens, List.map_append, tokens_expandT_noRead htab hemb f h.1,
      tokens_expandT_noRead htab hemb g h.2]
    rfl
  | _, _, .tensor f g, h => by
    simp only [expandT, tokens_castExpr, Expr.tokens, List.map_append, tokens_expandT_noRead htab hemb f h.1,
      tokens_expandT_noRead htab hemb g h.2]
    rfl

theorem ptc_noRead (htab : WordTable (word := word) wordT) (hemb : ∀ k, (B.emb k).val = k.val)
    {u v : List (Fin n)} (e : Expr S u v) (he : NoRead e) {p2 p1 : ExprToken} (h2 : Safe p2) (h1 : Safe p1) :
    ptc wordT p2 p1 e.tokens = (expandT B e).tokens ∧ Safe (secTok p2 p1 e.tokens) ∧
      Safe (lastTok p1 e.tokens) := by
  obtain ⟨h, s, l⟩ := ptc_local wordT p2 p1 e.tokens h2 h1 (noRead_safe he)
  exact ⟨h.trans (tokens_expandT_noRead wordT B htab hemb e he).symm, s, l⟩

/-! ## Tree states -/

/-- **The token word of the expansion of a tree state without grows is the token map of its token word**
(for Lemma 15.17), after a context with no reader. -/
theorem ptc_flat (htab : WordTable (word := word) wordT) (hemb : ∀ k, (B.emb k).val = k.val)
    (hword : ∀ a, word a ≠ []) {w : List (Fin n)} {t : Expr S [] w} (ht : IsFlatTreeState t) :
    ∀ {p2 p1 : ExprToken}, Safe p2 → Safe p1 →
      ptc wordT p2 p1 t.tokens = (expandT B t).tokens ∧ Safe (secTok p2 p1 t.tokens) ∧
        Safe (lastTok p1 t.tokens) := by
  induction ht with
  | state k h =>
    intro p2 p1 h2 h1
    rw [eqRec_dom_eq_castExpr]
    exact ptc_noRead wordT B htab hemb _ (noRead_castExpr _ _ (show NoRead (Expr.coupon (S := S) k) from trivial))
      h2 h1
  | @insert l r s k h hs ih =>
    intro p2 p1 h2 h1
    have hX : NoRead (Expr.tensor (Expr.tensor (Expr.id l) (h ▸ Expr.coupon k : Expr S [] (S.output k)))
        (Expr.id r)) := by
      refine ⟨⟨trivial, ?_⟩, trivial⟩
      rw [eqRec_dom_eq_castExpr]
      exact noRead_castExpr _ _ (show NoRead (Expr.coupon (S := S) k) from trivial)
    obtain ⟨e1, s1, l1⟩ := ih h2 h1
    have hall : ∀ t ∈ (Expr.tensor (Expr.tensor (Expr.id l) (h ▸ Expr.coupon k : Expr S [] (S.output k)))
        (Expr.id r)).tokens ++ [(3, [])], Safe t := by
      intro t ht
      rcases List.mem_append.mp ht with ht | ht
      · exact noRead_safe hX t ht
      · simp at ht; subst ht; simp [Safe]
    obtain ⟨e2, s2, l2⟩ := ptc_local wordT _ _ _ s1 l1 hall
    have htok : (Expr.comp s (Expr.tensor (Expr.tensor (Expr.id l)
        (h ▸ Expr.coupon k : Expr S [] (S.output k))) (Expr.id r))).tokens =
        s.tokens ++ ((Expr.tensor (Expr.tensor (Expr.id l) (h ▸ Expr.coupon k : Expr S [] (S.output k)))
          (Expr.id r)).tokens ++ [(3, [])]) := by
      simp only [Expr.tokens, List.append_assoc]
    refine ⟨?_, ?_, ?_⟩
    · rw [htok, ptc_append, e1, e2, expandT, readLayerOf_noRead hX]
      simp only [Expr.tokens, tokens_expandT_noRead wordT B htab hemb _ hX, List.map_append, List.append_assoc]
      rfl
    · rw [htok, secTok_append]; exact s2
    · rw [htok, lastTok_append]; exact l2
  | @read l r a s hs ih =>
    intro p2 p1 h2 h1
    obtain ⟨e1, s1, l1⟩ := ih h2 h1
    have htok : (Expr.comp s (Expr.tensor (Expr.tensor (Expr.id l) (Expr.read a)) (Expr.id r))).tokens =
        s.tokens ++ [(1, l.map Fin.val), (2, [a.val]), (4, []), (1, r.map Fin.val), (4, []), (3, [])] := by
      simp [Expr.tokens]
    have hE : (expandT B (Expr.comp s (Expr.tensor (Expr.tensor (Expr.id l) (Expr.read a)) (Expr.id r)))).tokens =
        (expandT B s).tokens ++ (readHead (S' := S') (flatWord word l) (word a) (flatWord word r)).tokens ++
          [(3, [])] := by
      show (Expr.comp (expandT B s) (castExpr rfl rfl (readLayerE (S' := S') (word := word) l a r))).tokens = _
      simp only [Expr.tokens, readLayerE, tokens_castExpr]
    rw [htok, hE, tokens_readHead _ _ _ (hword a)]
    refine ⟨?_, ?_, ?_⟩
    · rw [ptc_append, e1]
      simp only [ptc, tokMap_safe wordT s1]
      simp [locTok, tokMap, dTok, ← htab a, flatN_map wordT htab]
    · rw [secTok_append]; simp [secTok, Safe]
    · rw [lastTok_append]; simp [lastTok, Safe]
  | juxtapose s s' _ _ ih ih' =>
    intro p2 p1 h2 h1
    obtain ⟨e1, s1, l1⟩ := ih h2 h1
    obtain ⟨e2, s2, l2⟩ := ih' s1 l1
    have htok : (Expr.tensor s s').tokens = s.tokens ++ s'.tokens ++ [(4, [])] := rfl
    have hE : (expandT B (Expr.tensor s s')).tokens = (expandT B s).tokens ++ (expandT B s').tokens ++ [(4, [])] := by
      simp only [expandT, tokens_castExpr, Expr.tokens]
    rw [htok, hE]
    refine ⟨?_, ?_, ?_⟩
    · rw [ptc_append, ptc_append, e1, e2]
      simp [ptc, tokMap]
    · rw [secTok_append, secTok_append, lastTok_append]; simpa [secTok, lastTok] using l2
    · rw [lastTok_append]; simp [lastTok, Safe]

end SymPlGH.Evaluation.Odd.Record.LegsX
