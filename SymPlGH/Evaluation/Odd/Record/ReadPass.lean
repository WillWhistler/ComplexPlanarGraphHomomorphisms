module

public import SymPlGH.Evaluation.Odd.Record.BendingShape
public import SymPlGH.Evaluation.Odd.Record.BendingTokens
public import SymPlGH.Evaluation.Odd.Record.Tree.TreeBlocksFlat

/-!
# A reader on every letter of a tree state

Lemmas 15.17 and 15.23 (the readers of a letter sum to
the identity). After a tree state, a reader is applied at every position of its word, from the left
(`readAll`). The value of the expression is unchanged (`value_readAll`), the tree state stays without
grows (`readAll_flat`), and the token word is that of the tree state followed by a fixed word of the
positions and letters (`tokens_readAll`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

namespace Bend

variable {n : ℕ} {S : CouponSignature n}

/-- A word is its first `q` letters, the letter at `q`, and the rest. -/
theorem take_get_drop (w : List (Fin n)) (q : ℕ) (hq : q < w.length) :
    w.take q ++ [w[q]] ++ w.drop (q + 1) = w := by
  rw [List.append_assoc, List.singleton_append, List.cons_getElem_drop_succ, List.take_append_drop]

/-- **A reader at the position `q`** after a tree state (nothing past the end of the word). -/
def readStep {w : List (Fin n)} (q : ℕ) (t : Expr S [] w) : Expr S [] w :=
  if hq : q < w.length then
    castExpr rfl (take_get_drop w q hq)
      (Expr.comp (castExpr rfl (take_get_drop w q hq).symm t)
        (Expr.tensor (Expr.tensor (Expr.id (w.take q)) (Expr.read w[q])) (Expr.id (w.drop (q + 1)))))
  else t

/-- The readers at the positions of a list, in order. -/
def readList {w : List (Fin n)} : List ℕ → Expr S [] w → Expr S [] w
  | [], t => t
  | q :: qs, t => readList qs (readStep q t)

/-- **A reader at every position of the word**, from the left. -/
def readAll {w : List (Fin n)} (t : Expr S [] w) : Expr S [] w := readList (List.range w.length) t

/-- The tokens of the reader at the position `q` of the word `w`. -/
def readStepTokens (w : List (Fin n)) (q : ℕ) : List ExprToken :=
  if hq : q < w.length then
    [(1, (w.take q).map Fin.val), (2, [w[q].val]), (4, []), (1, (w.drop (q + 1)).map Fin.val), (4, []), (3, [])]
  else []

/-- The tokens of the readers at every position of the word `w`. -/
def readAllTokens (w : List (Fin n)) : List ExprToken := (List.range w.length).flatMap (readStepTokens w)

/-! ## Shape, value and tokens -/

/-- Below the length, a read step composes the state with a reader at position `q`. -/
theorem readStep_of_lt {w : List (Fin n)} (q : ℕ) (t : Expr S [] w) (hq : q < w.length) :
    readStep q t = castExpr rfl (take_get_drop w q hq)
      (Expr.comp (castExpr rfl (take_get_drop w q hq).symm t)
        (Expr.tensor (Expr.tensor (Expr.id (w.take q)) (Expr.read w[q])) (Expr.id (w.drop (q + 1))))) := by
  simp [readStep, hq]

/-- Beyond the length, a read step leaves the state unchanged. -/
theorem readStep_of_not_lt {w : List (Fin n)} (q : ℕ) (t : Expr S [] w) (hq : ¬ q < w.length) :
    readStep q t = t := by
  simp [readStep, hq]

/-- Composing a flat tree state with a cast reader block is flat. -/
theorem flat_cast_read (l r : List (Fin n)) (a : Fin n) {w : List (Fin n)} (h : l ++ [a] ++ r = w)
    {t : Expr S [] w} (ht : IsFlatTreeState t) :
    IsFlatTreeState (castExpr rfl h (Expr.comp (castExpr rfl h.symm t)
      (Expr.tensor (Expr.tensor (Expr.id l) (Expr.read a)) (Expr.id r)))) := by
  subst h
  exact IsFlatTreeState.read _ ht

/-- **A reader after a tree state without grows keeps it without grows.** -/
theorem readStep_flat {w : List (Fin n)} (q : ℕ) {t : Expr S [] w} (ht : IsFlatTreeState t) :
    IsFlatTreeState (readStep q t) := by
  by_cases hq : q < w.length
  · rw [readStep_of_lt q t hq]
    exact flat_cast_read _ _ _ _ ht
  · rw [readStep_of_not_lt q t hq]
    exact ht

/-- Reading a list of positions keeps a flat tree state flat. -/
theorem readList_flat {w : List (Fin n)} : ∀ (qs : List ℕ) {t : Expr S [] w}, IsFlatTreeState t →
    IsFlatTreeState (readList qs t)
  | [], _, ht => ht
  | q :: qs, _, ht => readList_flat qs (readStep_flat q ht)

/-- **(Section 15) The readers on every letter keep the tree state without grows.** -/
theorem readAll_flat {w : List (Fin n)} {t : Expr S [] w} (ht : IsFlatTreeState t) : IsFlatTreeState (readAll t) :=
  readList_flat _ ht

section Value

variable {𝕜 : Type} [CommRing 𝕜] (dim : Fin n → ℕ)
  (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜)

/-- The value of a reader block is one. -/
theorem value_readBlock (l r : List (Fin n)) (a : Fin n) :
    Expr.value dim mat (Expr.tensor (Expr.tensor (Expr.id (S := S) l) (Expr.read a)) (Expr.id r)) = 1 := by
  simp only [Expr.value, Matrix.one_kronecker_one]
  rw [Matrix.submatrix_one_equiv, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

/-- Composing with a cast reader block keeps the value. -/
theorem value_cast_read (l r : List (Fin n)) (a : Fin n) {w : List (Fin n)} (h : l ++ [a] ++ r = w)
    (t : Expr S [] w) :
    Expr.value dim mat (castExpr rfl h (Expr.comp (castExpr rfl h.symm t)
      (Expr.tensor (Expr.tensor (Expr.id l) (Expr.read a)) (Expr.id r)))) = Expr.value dim mat t := by
  subst h
  change Expr.value dim mat (Expr.tensor (Expr.tensor (Expr.id l) (Expr.read a)) (Expr.id r)) *
    Expr.value dim mat t = _
  rw [value_readBlock, Matrix.one_mul]

/-- A read step keeps the value. -/
theorem value_readStep {w : List (Fin n)} (q : ℕ) (t : Expr S [] w) :
    Expr.value dim mat (readStep q t) = Expr.value dim mat t := by
  by_cases hq : q < w.length
  · rw [readStep_of_lt q t hq]
    exact value_cast_read dim mat _ _ _ _ t
  · rw [readStep_of_not_lt q t hq]

/-- Reading a list of positions keeps the value. -/
theorem value_readList {w : List (Fin n)} : ∀ (qs : List ℕ) (t : Expr S [] w),
    Expr.value dim mat (readList qs t) = Expr.value dim mat t
  | [], _ => rfl
  | q :: qs, t => (value_readList qs (readStep q t)).trans (value_readStep dim mat q t)

/-- **(Lemma 15.17) The readers on every letter keep the value** (the value of a reader is the identity;
the sum over its slots is the identity in the record, `recordOf_sum`). -/
theorem value_readAll {w : List (Fin n)} (t : Expr S [] w) :
    Expr.value dim mat (readAll t) = Expr.value dim mat t :=
  value_readList dim mat _ t

end Value

/-- The tokens of a state composed with a cast reader block are its tokens followed by the reader
block tokens. -/
theorem tokens_cast_read (l r : List (Fin n)) (a : Fin n) {w : List (Fin n)} (h : l ++ [a] ++ r = w)
    (t : Expr S [] w) :
    (castExpr rfl h (Expr.comp (castExpr rfl h.symm t)
      (Expr.tensor (Expr.tensor (Expr.id l) (Expr.read a)) (Expr.id r)))).tokens =
      t.tokens ++ [(1, l.map Fin.val), (2, [a.val]), (4, []), (1, r.map Fin.val), (4, []), (3, [])] := by
  subst h
  simp [castExpr, Expr.tokens]

/-- The tokens after a read step are the tokens followed by the read step tokens. -/
theorem tokens_readStep {w : List (Fin n)} (q : ℕ) (t : Expr S [] w) :
    (readStep q t).tokens = t.tokens ++ readStepTokens w q := by
  by_cases hq : q < w.length
  · rw [readStep_of_lt q t hq, tokens_cast_read]
    simp [readStepTokens, hq]
  · rw [readStep_of_not_lt q t hq]
    simp [readStepTokens, hq]

/-- The tokens after reading a list of positions are the tokens followed by all their read step
tokens. -/
theorem tokens_readList {w : List (Fin n)} : ∀ (qs : List ℕ) (t : Expr S [] w),
    (readList qs t).tokens = t.tokens ++ qs.flatMap (readStepTokens w)
  | [], _ => by simp [readList]
  | q :: qs, t => by
      rw [readList, tokens_readList qs (readStep q t), tokens_readStep]
      simp

/-- **The token word of the readers on every letter**: that of the tree state followed by a fixed word
of the positions and letters. -/
theorem tokens_readAll {w : List (Fin n)} (t : Expr S [] w) : (readAll t).tokens = t.tokens ++ readAllTokens w :=
  tokens_readList _ t

end Bend

end SymPlGH.Evaluation.Odd.Record
