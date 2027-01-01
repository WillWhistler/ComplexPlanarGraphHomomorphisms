module

public import SymPlGH.Evaluation.Odd.Record.Legs.Tokens
public import SymPlGH.Evaluation.Odd.Record.Legs.Compile

/-!
# The token word of the record expression after the leg expansion

Lemma 15.18 (the record is printed in polynomial time), Lemma 15.18.

The token word of the record expression `readAll t ; c` after the leg expansion is a list function of the token
word of `readAll t ; c` (`expandRecordTokensN`): the token map `ptN`, with the readers of every letter of the
expanded word inserted after the last reader step. The last reader step of the token word is the reader of the
last letter of the word of `t`: it gives the position of the insertion and the word (`expandRecordTokensN_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.Legs

open SymPlGH.Evaluation.Odd.Record.Bend SymPlGH.Evaluation.Odd.Record.BentFold

/-- The reader tokens of a token word, with their positions. -/
def readIdx (toks : List ExprToken) : List (ℕ × ExprToken) :=
  (toks.mapIdx fun i t => (i, t)).filter fun it => it.2.1 == 2

/-- The position of the last reader token. -/
def lastReadPos (toks : List ExprToken) : ℕ := ((readIdx toks).getD ((readIdx toks).length - 1) (0, dTok)).1

/-- The position after the last reader step (`0` with no reader). -/
def readEnd (toks : List ExprToken) : ℕ := if (readIdx toks).length = 0 then 0 else lastReadPos toks + 5

/-- The word read by the last reader step (empty with no reader). -/
def readWordN (toks : List ExprToken) : List ℕ :=
  if (readIdx toks).length = 0 then [] else
    (toks.getD (lastReadPos toks - 1) dTok).2 ++ [(toks.getD (lastReadPos toks) dTok).2.getD 0 0] ++
      (toks.getD (lastReadPos toks + 2) dTok).2

/-- **The token word of the record expression after the leg expansion**, from the token word of the record. -/
def expandRecordTokensN (wordT : List (List ℕ)) (toks : List ExprToken) : List ExprToken :=
  (ptN wordT toks).take (readEnd toks) ++ readAllTokensN (flatN wordT (readWordN toks)) ++
    (ptN wordT toks).drop (readEnd toks)

/-- The reader tokens with their positions from `i`. -/
def readIdxFrom : ℕ → List ExprToken → List (ℕ × ExprToken)
  | _, [] => []
  | i, t :: ts => (if t.1 == 2 then [(i, t)] else []) ++ readIdxFrom (i + 1) ts

theorem readIdxFrom_eq : ∀ (i : ℕ) (toks : List ExprToken),
    (toks.mapIdx fun j t => (j + i, t)).filter (fun it => it.2.1 == 2) = readIdxFrom i toks
  | _, [] => rfl
  | i, t :: ts => by
    rw [List.mapIdx_cons, List.filter_cons, readIdxFrom, ← readIdxFrom_eq (i + 1) ts]
    have e : (ts.mapIdx fun j t => (j + 1 + i, t)) = ts.mapIdx fun j t => (j + (i + 1), t) := by
      congr 1; funext j t; congr 1; omega
    simp only [zero_add, e]
    split <;> simp_all

theorem readIdx_eq (toks : List ExprToken) : readIdx toks = readIdxFrom 0 toks := by
  rw [← readIdxFrom_eq]
  rfl

theorem readIdxFrom_append : ∀ (i : ℕ) (A B : List ExprToken),
    readIdxFrom i (A ++ B) = readIdxFrom i A ++ readIdxFrom (i + A.length) B
  | _, [], _ => rfl
  | i, t :: A, B => by
    simp only [List.cons_append, readIdxFrom, readIdxFrom_append (i + 1) A B, List.append_assoc,
      List.length_cons]
    congr 3
    omega

theorem readIdxFrom_safe : ∀ (i : ℕ) (A : List ExprToken), (∀ t ∈ A, Safe t) → readIdxFrom i A = []
  | _, [], _ => rfl
  | i, t :: A, h => by
    have ht : ¬ (t.1 = 2) := h t (List.mem_cons_self ..)
    simp only [readIdxFrom, beq_iff_eq, ht, ite_false, List.nil_append]
    exact readIdxFrom_safe (i + 1) A fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem getD_append_len (P L : List ExprToken) (k : ℕ) :
    (P ++ L).getD (P.length + k) dTok = L.getD k dTok := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]

/-- **The last reader step locates the insertion and gives the word.** -/
theorem readStep_last (P Q : List ExprToken) (l r : List ℕ) (a : ℕ) (hQ : ∀ t ∈ Q, Safe t) :
    readEnd (P ++ [(1, l), (2, [a]), (4, []), (1, r), (4, []), (3, [])] ++ Q) = P.length + 6 ∧
      readWordN (P ++ [(1, l), (2, [a]), (4, []), (1, r), (4, []), (3, [])] ++ Q) = l ++ [a] ++ r := by
  set toks := P ++ [(1, l), (2, [a]), (4, []), (1, r), (4, []), (3, [])] ++ Q with htoks
  have hR : readIdx toks = readIdxFrom 0 P ++ [(P.length + 1, (2, [a]))] := by
    rw [readIdx_eq]
    simp only [toks, readIdxFrom_append, readIdxFrom_safe _ Q hQ, List.append_nil]
    simp [readIdxFrom]
  have hlen : (readIdx toks).length ≠ 0 := by rw [hR]; simp
  have hp : lastReadPos toks = P.length + 1 := by
    unfold lastReadPos
    rw [hR]
    simp [List.getD_eq_getElem?_getD]
  refine ⟨?_, ?_⟩
  · unfold readEnd; simp only [hlen, ite_false, hp]
  · unfold readWordN
    simp only [hlen, ite_false, hp]
    have e1 : toks = P ++ ([(1, l), (2, [a]), (4, []), (1, r), (4, []), (3, [])] ++ Q) := by
      simp [toks]
    rw [show P.length + 1 - 1 = P.length + 0 by omega, show P.length + 1 + 2 = P.length + 3 by omega, e1,
      getD_append_len, getD_append_len, getD_append_len]
    simp

section Flat

variable {n : ℕ} {S : CouponSignature n}

/-- A tree state without grows on the empty word has no reader. -/
theorem flat_nil_safe {w : List (Fin n)} {t : Expr S [] w} (ht : IsFlatTreeState t) :
    w = [] → ∀ x ∈ t.tokens, Safe x := by
  induction ht with
  | state k h =>
    intro _ x hx
    rw [eqRec_dom_eq_castExpr, tokens_castExpr] at hx
    simp [Expr.tokens] at hx; subst hx; simp [Safe]
  | @insert l r s k h hs ih =>
    intro hw x hx
    have hl : l = [] := by simp at hw; exact hw.1
    have hr : r = [] := by simp at hw; exact hw.2.2
    have hX : NoRead (Expr.tensor (Expr.tensor (Expr.id l) (h ▸ Expr.coupon k : Expr S [] (S.output k)))
        (Expr.id r)) := by
      refine ⟨⟨trivial, ?_⟩, trivial⟩
      rw [eqRec_dom_eq_castExpr]
      exact noRead_castExpr _ _ (show NoRead (Expr.coupon (S := S) k) from trivial)
    change x ∈ s.tokens ++ (Expr.tensor (Expr.tensor (Expr.id l)
      (h ▸ Expr.coupon k : Expr S [] (S.output k))) (Expr.id r)).tokens ++ [(3, [])] at hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact ih (by simp [hl, hr]) x hx
      · exact noRead_safe hX x hx
    · simp at hx; subst hx; simp [Safe]
  | @read l r a s hs ih =>
    intro hw; simp at hw
  | juxtapose s s' _ _ ih ih' =>
    intro hw x hx
    simp only [List.append_eq_nil_iff] at hw
    simp only [Expr.tokens, List.mem_append, List.mem_singleton] at hx
    rcases hx with (hx | hx) | hx
    · exact ih hw.1 x hx
    · exact ih' hw.2 x hx
    · subst hx; simp [Safe]

theorem length_readAllTokens (w : List (Fin n)) : (readAllTokens w).length = 6 * w.length := by
  unfold readAllTokens
  rw [List.length_flatMap]
  have : ∀ q ∈ List.range w.length, (readStepTokens w q).length = 6 := by
    intro q hq
    simp [readStepTokens, List.mem_range.mp hq]
  rw [List.map_congr_left this]
  simp [mul_comm]

end Flat

open SymPlGH.Evaluation.Odd.Record.RecordDatum in
/-- **The token word of the record expression after the leg expansion** (Section 15): for a record expression
read at every letter, it is `expandRecordTokensN` of the token word of the record. -/
theorem expandRecordTokensN_eq {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L}
    (X Y : R.LegExpansion) (hd : ∀ a, R.dual (R.dual a) = a) (wordT : List (List ℕ))
    (htab : WordTable (word := X.word) wordT) (hword : ∀ a, X.word a ≠ []) {e : Expr R.signature [] []}
    (he : ReadRecordShape e) :
    expandRecordTokensN wordT e.tokens = (expandedRecord X Y hd e).tokens := by
  obtain ⟨w, t, c, rfl, ht, hc⟩ := he
  have hemb : ∀ k, ((expandBendSig X Y hd).emb k).val = k.val := fun _ => rfl
  have hd0 : Safe dTok := by simp [Safe, dTok]
  obtain ⟨eA, sA, lA⟩ := ptc_flat wordT (expandBendSig X Y hd) htab hemb hword (readAll_flat ht) hd0 hd0
  have hcs := noRead_capSystem hc
  have hQ : ∀ x ∈ c.tokens ++ [(3, [])], Safe x := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact noRead_safe hcs x hx
    · simp at hx; subst hx; simp [Safe]
  obtain ⟨eQ, -, -⟩ := ptc_local wordT _ _ _ sA lA hQ
  have hPT : ptN wordT (Expr.comp (readAll t) c).tokens =
      (expandT (expandBendSig X Y hd) (readAll t)).tokens ++ (c.tokens ++ [(3, [])]).map (locTok wordT) := by
    rw [ptN_eq]
    show ptc wordT dTok dTok ((readAll t).tokens ++ c.tokens ++ [(3, [])]) = _
    rw [List.append_assoc, ptc_append, eA, eQ]
  have hE : (expandedRecord X Y hd (Expr.comp (readAll t) c)).tokens =
      (expandT (expandBendSig X Y hd) (readAll t)).tokens ++ readAllTokens (flatWord X.word w) ++
        (c.tokens ++ [(3, [])]).map (locTok wordT) := by
    rw [expandedRecord_comp]
    show (readAll (expandT (expandBendSig X Y hd) (readAll t))).tokens ++
      (expandT (expandBendSig X Y hd) c).tokens ++ [(3, [])] = _
    erw [tokens_readAll, tokens_expandT_noRead wordT _ htab hemb c hcs]
    simp [locTok, tokMap]
  have hlen : (expandT (expandBendSig X Y hd) (readAll t)).tokens.length = (readAll t).tokens.length := by
    rw [← eA, length_ptc]
  have htokA : (readAll t).tokens = t.tokens ++ readAllTokens w := tokens_readAll t
  unfold expandRecordTokensN
  rw [hPT, hE]
  by_cases hw : w = []
  · subst hw
    have hsafe : ∀ x ∈ (Expr.comp (readAll t) c).tokens, Safe x := by
      intro x hx
      change x ∈ (readAll t).tokens ++ c.tokens ++ [(3, [])] at hx
      rw [htokA, List.append_assoc] at hx
      rcases List.mem_append.mp hx with hx | hx
      · rcases List.mem_append.mp hx with hx | hx
        · exact flat_nil_safe ht rfl x hx
        · simp [readAllTokens] at hx
      · exact hQ x hx
    have h0 : (readIdx (Expr.comp (readAll t) c).tokens).length = 0 := by
      rw [readIdx_eq, readIdxFrom_safe _ _ hsafe]; rfl
    simp only [readEnd, readWordN, h0, ite_true, List.take_zero, List.drop_zero, List.nil_append]
    simp [flatN, readAllTokensN, readAllTokens]
  · obtain ⟨q, hq⟩ : ∃ q, w.length = q + 1 := ⟨w.length - 1, by
      have := List.length_pos_of_ne_nil hw; omega⟩
    have hqlt : q < w.length := by omega
    have hR : readAllTokens w = (List.range q).flatMap (readStepTokens w) ++
        [(1, (w.take q).map Fin.val), (2, [w[q].val]), (4, []), (1, (w.drop (q + 1)).map Fin.val), (4, []),
          (3, [])] := by
      unfold readAllTokens
      rw [hq, List.range_succ, List.flatMap_append]
      simp [readStepTokens, hqlt]
    have hT : (Expr.comp (readAll t) c).tokens =
        (t.tokens ++ (List.range q).flatMap (readStepTokens w)) ++
          [(1, (w.take q).map Fin.val), (2, [w[q].val]), (4, []), (1, (w.drop (q + 1)).map Fin.val), (4, []),
            (3, [])] ++ (c.tokens ++ [(3, [])]) := by
      change (readAll t).tokens ++ c.tokens ++ [(3, [])] = _
      rw [htokA, hR]
      simp only [List.append_assoc]
    obtain ⟨hend, hword'⟩ := readStep_last (t.tokens ++ (List.range q).flatMap (readStepTokens w))
      (c.tokens ++ [(3, [])]) ((w.take q).map Fin.val) ((w.drop (q + 1)).map Fin.val) (w[q].val) hQ
    rw [hT, hend, hword']
    have hb : (t.tokens ++ (List.range q).flatMap (readStepTokens w)).length + 6 =
        (expandT (expandBendSig X Y hd) (readAll t)).tokens.length := by
      have h6 := congrArg List.length hR
      rw [length_readAllTokens, List.length_append] at h6
      simp only [List.length_cons, List.length_nil] at h6
      rw [hlen, htokA, List.length_append, List.length_append, length_readAllTokens]
      omega
    have hw' : (w.take q).map Fin.val ++ [w[q].val] ++ (w.drop (q + 1)).map Fin.val = w.map Fin.val := by
      rw [← List.map_singleton (f := Fin.val), ← List.map_append, ← List.map_append]
      congr 1
      rw [List.append_assoc, List.singleton_append, List.cons_getElem_drop_succ, List.take_append_drop]
    rw [hb, List.take_left' rfl, List.drop_left' rfl, hw', flatN_map wordT htab, readAllTokensN_map]

end SymPlGH.Evaluation.Odd.Record.Legs
