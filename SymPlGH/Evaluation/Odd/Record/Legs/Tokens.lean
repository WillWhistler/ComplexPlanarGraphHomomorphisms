module

public import SymPlGH.Evaluation.Odd.Record.Legs.Trees
public import SymPlGH.Evaluation.Odd.Record.ReadShape
public import SymPlGH.Evaluation.Odd.Record.Bent.BentReadTokens

/-!
# The token word of an expanded expression

Lemma 15.18 (the record is printed in polynomial time), Lemma 15.17.

The leg expansion `expandT` acts on token words letter by letter, with one exception at reader steps. Given the
words of the letters as a table of letter codes `wordT`:
* a coupon token is kept (the coupon of the expansion has the same number);
* an identity token `(1, w)` becomes `(1, flatN w)`, the expanded word;
* a reader token `(2, [a])` becomes the reader of the first letter of the word of `a`;
* the identity token after a reader token and a tensor token (the right part of a reader step) gets the rest of the
  word of `a` in front.
This is `tokMap`, a function of a token and of the token two places before it (`ptN`). For a tree state without grows
and for a cap system the token word of the expansion is `ptN` of the token word (`ptc_flat`, `ptc_noRead`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.Legs

open SymPlGH.Evaluation.Odd.Record.Bend

/-! ## The token map -/

/-- The default token (tag `0`). -/
def dTok : ExprToken := (0, [])

/-- The expanded word of a word of letter codes. -/
def flatN (wordT : List (List ℕ)) (w : List ℕ) : List ℕ := w.flatMap fun a => wordT.getD a []

/-- **The token map of the leg expansion**, from the token two places before. -/
def tokMap (wordT : List (List ℕ)) (p2 t : ExprToken) : ExprToken :=
  if t.1 = 1 then (1, (if p2.1 = 2 then (wordT.getD (p2.2.getD 0 0) []).tail else []) ++ flatN wordT t.2)
  else if t.1 = 2 then (2, [(wordT.getD (t.2.getD 0 0) []).getD 0 0])
  else t

/-- The token map along a token word, with the two tokens before it. -/
def ptc (wordT : List (List ℕ)) : ExprToken → ExprToken → List ExprToken → List ExprToken
  | _, _, [] => []
  | p2, p1, t :: ts => tokMap wordT p2 t :: ptc wordT p1 t ts

/-- **The token map along a token word.** -/
def ptN (wordT : List (List ℕ)) (toks : List ExprToken) : List ExprToken :=
  toks.mapIdx fun i t => tokMap wordT (((dTok :: dTok :: toks)[i]?).getD dTok) t

theorem mapIdx_ptc (wordT : List (List ℕ)) : ∀ (p2 p1 : ExprToken) (toks : List ExprToken),
    toks.mapIdx (fun i t => tokMap wordT (((p2 :: p1 :: toks)[i]?).getD dTok) t) = ptc wordT p2 p1 toks
  | _, _, [] => rfl
  | p2, p1, t :: ts => by
    rw [List.mapIdx_cons]
    simp only [List.getElem?_cons_zero, Option.getD_some, ptc]
    congr 1
    rw [← mapIdx_ptc wordT p1 t ts]
    rfl

theorem ptN_eq (wordT : List (List ℕ)) (toks : List ExprToken) : ptN wordT toks = ptc wordT dTok dTok toks :=
  mapIdx_ptc wordT dTok dTok toks

/-- The last token, after the context `p1`. -/
def lastTok : ExprToken → List ExprToken → ExprToken
  | p1, [] => p1
  | _, t :: ts => lastTok t ts

/-- The second last token, after the context `p2 p1`. -/
def secTok : ExprToken → ExprToken → List ExprToken → ExprToken
  | p2, _, [] => p2
  | _, p1, t :: ts => secTok p1 t ts

theorem ptc_append (wordT : List (List ℕ)) : ∀ (p2 p1 : ExprToken) (A B : List ExprToken),
    ptc wordT p2 p1 (A ++ B) = ptc wordT p2 p1 A ++ ptc wordT (secTok p2 p1 A) (lastTok p1 A) B
  | _, _, [], _ => rfl
  | p2, p1, t :: A, B => by
    simp only [List.cons_append, ptc, ptc_append wordT p1 t A B, secTok, lastTok]

theorem length_ptc (wordT : List (List ℕ)) : ∀ (p2 p1 : ExprToken) (A : List ExprToken),
    (ptc wordT p2 p1 A).length = A.length
  | _, _, [] => rfl
  | _, p1, t :: A => by simp [ptc, length_ptc wordT p1 t A]

/-- A context token that is not a reader. -/
def Safe (t : ExprToken) : Prop := t.1 ≠ 2

instance (t : ExprToken) : Decidable (Safe t) := inferInstanceAs (Decidable (t.1 ≠ 2))

theorem secTok_append : ∀ (p2 p1 : ExprToken) (A B : List ExprToken),
    secTok p2 p1 (A ++ B) = secTok (secTok p2 p1 A) (lastTok p1 A) B
  | _, _, [], _ => rfl
  | _, p1, t :: A, B => secTok_append p1 t A B

theorem lastTok_append : ∀ (p1 : ExprToken) (A B : List ExprToken),
    lastTok p1 (A ++ B) = lastTok (lastTok p1 A) B
  | _, [], _ => rfl
  | _, t :: A, B => lastTok_append t A B

/-- The token map with no reader before. -/
def locTok (wordT : List (List ℕ)) (t : ExprToken) : ExprToken := tokMap wordT dTok t

theorem tokMap_safe (wordT : List (List ℕ)) {p2 : ExprToken} (h : Safe p2) (t : ExprToken) :
    tokMap wordT p2 t = locTok wordT t := by
  have h0 : ¬ (dTok.1 = 2) := by decide
  simp only [locTok, tokMap, Safe] at h ⊢
  simp [h, h0]

/-- **With no reader in the context and in the word, the token map is letter by letter.** -/
theorem ptc_local (wordT : List (List ℕ)) : ∀ (p2 p1 : ExprToken) (A : List ExprToken),
    Safe p2 → Safe p1 → (∀ t ∈ A, Safe t) →
      ptc wordT p2 p1 A = A.map (locTok wordT) ∧ Safe (secTok p2 p1 A) ∧ Safe (lastTok p1 A)
  | _, _, [], h2, h1, _ => ⟨rfl, h2, h1⟩
  | p2, p1, t :: A, h2, h1, hA => by
    obtain ⟨e, s, l⟩ := ptc_local wordT p1 t A h1 (hA t (List.mem_cons_self ..))
      (fun x hx => hA x (List.mem_cons_of_mem _ hx))
    exact ⟨by simp only [ptc, List.map_cons, tokMap_safe wordT h2, e], s, l⟩

/-! ## Expressions without readers -/

variable {n : ℕ} {S S' : CouponSignature n} {word : Fin n → List (Fin n)}

/-- An expression without readers. -/
def NoRead : ∀ {u v : List (Fin n)}, Expr S u v → Prop
  | _, _, .coupon _ => True
  | _, _, .id _ => True
  | _, _, .read _ => False
  | _, _, .comp f g => NoRead f ∧ NoRead g
  | _, _, .tensor f g => NoRead f ∧ NoRead g

theorem readLayerOf_noRead {v w : List (Fin n)} {g : Expr S v w} (hg : NoRead g) : readLayerOf g = none := by
  cases h : readLayerOf g with
  | none => rfl
  | some L =>
    exfalso
    obtain ⟨l, a, r, hv, hw, he⟩ := L
    subst hv hw
    cases he
    exact hg.1.2

theorem noRead_castExpr {u v u' v' : List (Fin n)} (hu : u = u') (hv : v = v') {e : Expr S u v}
    (he : NoRead e) : NoRead (castExpr hu hv e) := by
  subst hu hv; exact he

alias tokens_castExpr := SymPlGH.Evaluation.Odd.Record.Bend.tokens_castExpr

theorem noRead_safe : ∀ {u v : List (Fin n)} {e : Expr S u v}, NoRead e → ∀ t ∈ e.tokens, Safe t
  | _, _, .coupon _, _, t, ht => by simp [Expr.tokens] at ht; subst ht; simp [Safe]
  | _, _, .id _, _, t, ht => by simp [Expr.tokens] at ht; subst ht; simp [Safe]
  | _, _, .read _, h, _, _ => h.elim
  | _, _, .comp f g, h, t, ht => by
    simp only [Expr.tokens, List.mem_append, List.mem_singleton] at ht
    rcases ht with (ht | ht) | ht
    · exact noRead_safe h.1 t ht
    · exact noRead_safe h.2 t ht
    · subst ht; decide
  | _, _, .tensor f g, h, t, ht => by
    simp only [Expr.tokens, List.mem_append, List.mem_singleton] at ht
    rcases ht with (ht | ht) | ht
    · exact noRead_safe h.1 t ht
    · exact noRead_safe h.2 t ht
    · subst ht; decide

theorem noRead_capSystem {w : List (Fin n)} {c : Expr S w []} (hc : IsCapSystem c) : NoRead c := by
  induction hc with
  | done => trivial
  | @cap l r k hk rest _ ih =>
    refine ⟨⟨⟨trivial, ?_⟩, trivial⟩, ih⟩
    rw [eqRec_cod_eq_castExpr]
    exact noRead_castExpr _ _ trivial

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

theorem tokens_readHead (L : List (Fin n)) :
    ∀ (W R : List (Fin n)), W ≠ [] →
      (readHead (S' := S') L W R).tokens =
        [(1, L.map Fin.val), (2, [(W.map Fin.val).getD 0 0]), (4, []),
          (1, (W.map Fin.val).tail ++ R.map Fin.val), (4, [])]
  | [], _, h => absurd rfl h
  | b :: W, R, _ => by
    simp [readHead, tokens_castExpr, Expr.tokens]

/-- **The token word of the expansion of a tree state without grows is the token map of its token word**
(Lemmas 15.17 and 15.18), after a context with no reader. -/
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

end SymPlGH.Evaluation.Odd.Record.Legs
