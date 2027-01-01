module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkSpec

/-!
# The records of the subterms, by one pass over the postfix tokens

Lemma 14.37. The walk over the postfix tokens of a compressed expression reads, at
the token of the root of every subterm, the first token of the subterm, its number of variables, the length of its
input word and its top label at the tuple of variables. One pass over the tokens with a stack of records computes them
(`attrStep`): a leaf token pushes its record, a letter of a reader layer extends the record on top, a composite or a
tensor product combines the two records on top. The list of the records of all tokens is `recsOf` (`attr_fold`), so
the record at the root of every subterm is the record of the subterm (`recs_at`), which gives the data of the walk
(`walkLayout_of_recs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion CToken portWordAt)

/-! ## The pass -/

section Pass

variable {G : Type} [Mul G] [One G] (inK lenP : ℕ → ℕ) (topY : ℕ → G)

/-- A record: the first token, the number of variables, the length of the input word and the top label. -/
abbrev ARec (G : Type) := ℕ × ℕ × ℕ × G

/-- The record of a leaf token at its position, with the index of its first variable. -/
def leafRec (t : CToken) (pos v : ℕ) : ARec G :=
  if t.1 = 0 then (pos, 1, inK t.2.1, topY v)
  else if t.1 = 1 then (pos, 1, 1, 1)
  else if t.1 = 2 ∨ t.1 = 3 then (pos, 0, lenP t.2.2.1.1, 1)
  else if t.1 = 5 then (pos, 0, lenP t.2.2.1.1 + lenP t.2.2.1.1, 1)
  else (pos, 0, 0, 1)

/-- The number of variables of a token. -/
def varCount (t : CToken) : ℕ := if t.1 = 0 ∨ t.1 = 1 ∨ t.1 = 7 then 1 else 0

/-- The stack of records after a token. -/
def attrStack (stk : List (ARec G)) (t : CToken) (pos v : ℕ) : List (ARec G) :=
  if t.1 = 7 then
    match stk with
    | (s, k, i, g) :: rest => (s, k + 1, i + 1, g) :: rest
    | [] => [(pos, 0, 0, 1)]
  else if t.1 = 8 then
    match stk with
    | (_, kg, _, tg) :: (sf, kf, i, tf) :: rest => (sf, kf + kg, i, tg * tf) :: rest
    | _ => [(pos, 0, 0, 1)]
  else if t.1 = 9 then
    match stk with
    | (_, kg, ig, tg) :: (sf, kf, i, tf) :: rest => (sf, kf + kg, i + ig, tf * tg) :: rest
    | _ => [(pos, 0, 0, 1)]
  else leafRec inK lenP topY t pos v :: stk

/-- **One step of the pass of the records**: the new stack, the record of the token appended to the list, the next
position and the next variable. -/
def attrStep (st : List (ARec G) × List (ARec G) × ℕ × ℕ) (t : CToken) : List (ARec G) × List (ARec G) × ℕ × ℕ :=
  let stk' := attrStack inK lenP topY st.1 t st.2.2.1 st.2.2.2
  (stk', st.2.1 ++ [stk'.headD (st.2.2.1, 0, 0, 1)], st.2.2.1 + 1, st.2.2.2 + varCount t)

end Pass

/-! ## The records of the subterms -/

section Recs

variable {L : ExactFieldPresentation} {R : RecordDatum L} {d : ℕ} (code : R.Perms ↪ Fin d)
  (ws : SymPlGH.Record.Direct.WordProgram) (y : List (Fin d))

/-- The top label at the variable `v`. -/
def topY (v : ℕ) : R.Perms := ((y[v]?).bind (Expr.decodePerm code)).getD 1

/-- The length of the input word of a coupon. -/
def inK (k : ℕ) : ℕ := if h : k < R.signature.coupons then (R.signature.input ⟨k, h⟩).length else 0

/-- **The record of a subterm** whose tokens start at `q` and variables at `v`. -/
def recOf (s : CExpr R.signature) (q v : ℕ) : ARec R.Perms :=
  (q, nVars s, inLen ws s, topC code s (y.drop v))

/-- **The records of all tokens of a subterm.** -/
def recsOf : CExpr R.signature → ℕ → ℕ → List (ARec R.Perms)
  | .select ls, q, _ => (List.range' 0 (ls.length + 1)).map fun i => (q, i, i, 1)
  | .comp f g, q, v => recsOf f q v ++ recsOf g (q + f.tokens.length) (v + nVars f) ++
      [recOf code ws y (.comp f g) q v]
  | .tensor f g, q, v => recsOf f q v ++ recsOf g (q + f.tokens.length) (v + nVars f) ++
      [recOf code ws y (.tensor f g) q v]
  | s, q, v => [recOf code ws y s q v]

variable {lenP : ℕ → ℕ}

/-- Folding the attribute step over the letter tokens of `ls` extends the layer record on top of the stack by the
letters of `ls`. -/
theorem attr_letters (rest : List CToken) (stk out : List (ARec R.Perms)) (q pos v : ℕ) :
    ∀ (ls : List (Fin R.letters)) (i : ℕ),
      ((ls.map SymPlGH.Record.Direct.CExpr.letterTok) ++ rest).foldl
          (attrStep (inK (R := R)) lenP (topY code y)) ((q, i, i, 1) :: stk, out, pos, v) =
        rest.foldl (attrStep (inK (R := R)) lenP (topY code y))
          ((q, i + ls.length, i + ls.length, 1) :: stk,
            out ++ (List.range' (i + 1) ls.length).map (fun j => (q, j, j, 1)), pos + ls.length, v + ls.length)
  | [], i => by simp
  | a :: ls, i => by
      rw [List.map_cons, List.cons_append, List.foldl_cons]
      have e : attrStep (inK (R := R)) lenP (topY code y) ((q, i, i, 1) :: stk, out, pos, v)
          (SymPlGH.Record.Direct.CExpr.letterTok a) =
          ((q, i + 1, i + 1, 1) :: stk, out ++ [(q, i + 1, i + 1, 1)], pos + 1, v + 1) := by
        simp [attrStep, attrStack, varCount]
      rw [e, attr_letters rest stk (out ++ [(q, i + 1, i + 1, 1)]) q (pos + 1) (v + 1) ls (i + 1)]
      have hr : out ++ [(q, i + 1, i + 1, 1)] ++ (List.range' (i + 1 + 1) ls.length).map (fun j => (q, j, j, 1)) =
          out ++ (List.range' (i + 1) (ls.length + 1)).map (fun j => (q, j, j, 1)) := by
        rw [List.range'_succ, List.map_cons, List.append_assoc, List.singleton_append]
      simp only [List.length_cons]
      rw [hr, show i + 1 + ls.length = i + (ls.length + 1) by omega,
        show pos + 1 + ls.length = pos + (ls.length + 1) by omega, show v + 1 + ls.length = v + (ls.length + 1) by omega]

/-- The records of a node are one per token. -/
theorem length_recsOf : ∀ (s : CExpr R.signature) (q v : ℕ), (recsOf code ws y s q v).length = s.tokens.length
  | .select ls, _, _ => by simp [recsOf, CExpr.tokens]
  | .comp f g, q, v => by
      simp only [recsOf, List.length_append, length_recsOf f, length_recsOf g, tokens_length_comp,
        List.length_singleton]
  | .tensor f g, q, v => by
      simp only [recsOf, List.length_append, length_recsOf f, length_recsOf g, tokens_length_tensor,
        List.length_singleton]
  | .occ _, _, _ => by simp [recsOf, CExpr.tokens]
  | .read _, _, _ => by simp [recsOf, CExpr.tokens]
  | .table _ _ _, _, _ => by simp [recsOf, CExpr.tokens]
  | .identity _, _, _ => by simp [recsOf, CExpr.tokens]
  | .cup _, _, _ => by simp [recsOf, CExpr.tokens]
  | .cap _, _, _ => by simp [recsOf, CExpr.tokens]

/-- The record of a subterm is the last of its records. -/
theorem recsOf_last : ∀ (s : CExpr R.signature) (q v : ℕ),
    (recsOf code ws y s q v)[s.tokens.length - 1]? = some (recOf code ws y s q v)
  | .select ls, q, v => by
      simp only [recsOf, CExpr.tokens, List.length_cons, List.length_map, Nat.add_sub_cancel, List.getElem?_map,
        List.getElem?_range' (Nat.lt_succ_self ls.length)]
      simp [recOf, nVars, CExpr.varKinds, inLen, topC]
  | .comp f g, q, v => by
      rw [recsOf, List.getElem?_append_right (by simp [length_recsOf, tokens_length_comp])]
      simp [length_recsOf, tokens_length_comp]
  | .tensor f g, q, v => by
      rw [recsOf, List.getElem?_append_right (by simp [length_recsOf, tokens_length_tensor])]
      simp [length_recsOf, tokens_length_tensor]
  | .occ _, _, _ => by simp [recsOf, CExpr.tokens]
  | .read _, _, _ => by simp [recsOf, CExpr.tokens]
  | .table _ _ _, _, _ => by simp [recsOf, CExpr.tokens]
  | .identity _, _, _ => by simp [recsOf, CExpr.tokens]
  | .cup _, _, _ => by simp [recsOf, CExpr.tokens]
  | .cap _, _, _ => by simp [recsOf, CExpr.tokens]

variable (hlen : ∀ i b, (portWordAt ws (i, b)).length = lenP i)
include hlen

/-- **The pass of the records over the tokens of a subterm** pushes the record of the subterm and appends the records
of all its tokens. -/
theorem attr_fold : ∀ (s : CExpr R.signature) (rest : List CToken) (stk out : List (ARec R.Perms)) (q v : ℕ),
    (s.tokens ++ rest).foldl (attrStep (inK (R := R)) lenP (topY code y)) (stk, out, q, v) =
      rest.foldl (attrStep (inK (R := R)) lenP (topY code y))
        (recOf code ws y s q v :: stk, out ++ recsOf code ws y s q v, q + s.tokens.length, v + nVars s)
  | .occ k, rest, stk, out, q, v => by
      have hk : inK (R := R) k.val = (R.signature.input k).length := by simp [inK, k.isLt]
      simp [CExpr.tokens, attrStep, attrStack, leafRec, varCount, recOf, recsOf, nVars, CExpr.varKinds, inLen, topC,
        topY, hk]
  | .read a, rest, stk, out, q, v => by
      simp [CExpr.tokens, attrStep, attrStack, leafRec, varCount, recOf, recsOf, nVars, CExpr.varKinds, inLen, topC]
  | .table l s t, rest, stk, out, q, v => by
      simp [CExpr.tokens, attrStep, attrStack, leafRec, varCount, recOf, recsOf, nVars, CExpr.varKinds, inLen, topC,
        hlen]
  | .identity w, rest, stk, out, q, v => by
      simp [CExpr.tokens, attrStep, attrStack, leafRec, varCount, recOf, recsOf, nVars, CExpr.varKinds, inLen, topC,
        hlen]
  | .cup w, rest, stk, out, q, v => by
      simp [CExpr.tokens, attrStep, attrStack, leafRec, varCount, recOf, recsOf, nVars, CExpr.varKinds, inLen, topC]
  | .cap w, rest, stk, out, q, v => by
      simp [CExpr.tokens, attrStep, attrStack, leafRec, varCount, recOf, recsOf, nVars, CExpr.varKinds, inLen, topC,
        hlen]
  | .select ls, rest, stk, out, q, v => by
      rw [CExpr.tokens, List.cons_append, List.foldl_cons]
      have e : attrStep (inK (R := R)) lenP (topY code y) (stk, out, q, v) (6, 0, (0, false), (0, false)) =
          ((q, 0, 0, 1) :: stk, out ++ [(q, 0, 0, 1)], q + 1, v) := by
        simp [attrStep, attrStack, leafRec, varCount]
      rw [e, attr_letters code y rest stk _ q (q + 1) v ls 0]
      have hr : out ++ [(q, 0, 0, 1)] ++ (List.range' (0 + 1) ls.length).map (fun j => (q, j, j, 1)) =
          out ++ recsOf code ws y (.select ls) q v := by
        rw [recsOf, List.range'_succ, List.map_cons, List.append_assoc, List.singleton_append]
      rw [hr]
      have e3 : recOf code ws y (.select ls) q v = (q, ls.length, ls.length, 1) := by
        simp [recOf, nVars, CExpr.varKinds, inLen, topC]
      rw [List.length_cons, List.length_map, e3,
        show nVars (CExpr.select ls : CExpr R.signature) = ls.length by simp [nVars, CExpr.varKinds],
        Nat.zero_add, show q + 1 + ls.length = q + (ls.length + 1) by omega]
  | .comp f g, rest, stk, out, q, v => by
      rw [CExpr.tokens, List.append_assoc, List.append_assoc, attr_fold f, attr_fold g]
      have hf := topC_take code f (y.drop v) (nVars f) le_rfl
      simp [attrStep, attrStack, varCount, recOf, recsOf, nVars_comp, inLen, topC, List.drop_drop, hf,
        Nat.add_assoc]
  | .tensor f g, rest, stk, out, q, v => by
      rw [CExpr.tokens, List.append_assoc, List.append_assoc, attr_fold f, attr_fold g]
      have hf := topC_take code f (y.drop v) (nVars f) le_rfl
      simp [attrStep, attrStack, varCount, recOf, recsOf, nVars_tensor, inLen, topC, List.drop_drop, hf,
        Nat.add_assoc]

end Recs

/-! ## The data at the roots of the subterms -/

section Layout

variable {L : ExactFieldPresentation} {R : RecordDatum L} {d : ℕ} (code : R.Perms ↪ Fin d)
  (ws : SymPlGH.Record.Direct.WordProgram) (y : List (Fin d)) (c : CExpr R.signature)

/-- The record at a position. -/
def recAt (recs : List (ARec R.Perms)) (p : ℕ) : ARec R.Perms := recs.getD p (0, 0, 0, 1)

/-- The token at a position. -/
def tokAt (toks : List CToken) (p : ℕ) : CToken := toks.getD p (10, 0, (0, false), (0, false))

/-- The tokens of the subterm whose root token is at `p`. -/
def sliceAt (toks : List CToken) (recs : List (ARec R.Perms)) (p : ℕ) : List CToken :=
  (toks.drop (recAt recs p).1).take (p + 1 - (recAt recs p).1)

/-- Whether a coupon carries positions, on numbers. -/
def carriesN (carries : Fin R.signature.coupons → Bool) (k : ℕ) : Bool :=
  if h : k < R.signature.coupons then carries ⟨k, h⟩ else false

/-- The test of an occurrence read at its output at the root token `p` of a composite: the root of the first arm is
an occurrence of a coupon that does not carry positions, the root of the second a reader layer. -/
def occAt (carries : Fin R.signature.coupons → Bool) (toks : List CToken) (recs : List (ARec R.Perms)) (p : ℕ) :
    Bool :=
  ((tokAt toks ((recAt recs (p - 1)).1 - 1)).1 == 0) &&
    !(carriesN carries (tokAt toks ((recAt recs (p - 1)).1 - 1)).2.1) &&
    ((tokAt toks (p - 1)).1 == 6 || (tokAt toks (p - 1)).1 == 7)

/-- The tokens of a subexpression form a contiguous segment of the tokens of the whole expression, starting at its
first token. -/
theorem toks_decomp : ∀ {s : CExpr R.signature} {q v : ℕ}, SubAt c 0 0 s q v →
    ∃ pre post, c.tokens = pre ++ s.tokens ++ post ∧ pre.length = q := by
  intro s q v hs
  induction hs with
  | refl => exact ⟨[], [], by simp, rfl⟩
  | @compL f g q' v' _ ih =>
      obtain ⟨pre, post, e, hl⟩ := ih
      exact ⟨pre, g.tokens ++ [SymPlGH.Record.Direct.compTok] ++ post, by rw [e]; simp [CExpr.tokens], hl⟩
  | @compR f g q' v' _ ih =>
      obtain ⟨pre, post, e, hl⟩ := ih
      exact ⟨pre ++ f.tokens, [SymPlGH.Record.Direct.compTok] ++ post, by rw [e]; simp [CExpr.tokens],
        by simp [hl]⟩
  | @tens_l f g q' v' _ ih =>
      obtain ⟨pre, post, e, hl⟩ := ih
      exact ⟨pre, g.tokens ++ [SymPlGH.Record.Direct.tensTok] ++ post, by rw [e]; simp [CExpr.tokens], hl⟩
  | @tens_r f g q' v' _ ih =>
      obtain ⟨pre, post, e, hl⟩ := ih
      exact ⟨pre ++ f.tokens, [SymPlGH.Record.Direct.tensTok] ++ post, by rw [e]; simp [CExpr.tokens],
        by simp [hl]⟩

/-- The records of a subexpression form a contiguous segment of the records of the whole expression, starting at its
first token. -/
theorem recs_decomp : ∀ {s : CExpr R.signature} {q v : ℕ}, SubAt c 0 0 s q v →
    ∃ pre post, recsOf code ws y c 0 0 = pre ++ recsOf code ws y s q v ++ post ∧ pre.length = q := by
  intro s q v hs
  induction hs with
  | refl => exact ⟨[], [], by simp, rfl⟩
  | @compL f g q' v' _ ih =>
      obtain ⟨pre, post, e, hl⟩ := ih
      exact ⟨pre, recsOf code ws y g (q' + f.tokens.length) (v' + nVars f) ++ [recOf code ws y (.comp f g) q' v'] ++
        post, by rw [e]; simp [recsOf], hl⟩
  | @compR f g q' v' _ ih =>
      obtain ⟨pre, post, e, hl⟩ := ih
      exact ⟨pre ++ recsOf code ws y f q' v', [recOf code ws y (.comp f g) q' v'] ++ post,
        by rw [e]; simp [recsOf], by simp [hl, length_recsOf]⟩
  | @tens_l f g q' v' _ ih =>
      obtain ⟨pre, post, e, hl⟩ := ih
      exact ⟨pre, recsOf code ws y g (q' + f.tokens.length) (v' + nVars f) ++
        [recOf code ws y (.tensor f g) q' v'] ++ post, by rw [e]; simp [recsOf], hl⟩
  | @tens_r f g q' v' _ ih =>
      obtain ⟨pre, post, e, hl⟩ := ih
      exact ⟨pre ++ recsOf code ws y f q' v', [recOf code ws y (.tensor f g) q' v'] ++ post,
        by rw [e]; simp [recsOf], by simp [hl, length_recsOf]⟩

/-- **The record at the root of a subterm is the record of the subterm.** -/
theorem recAt_root {s : CExpr R.signature} {q v : ℕ} (hs : SubAt c 0 0 s q v) :
    recAt (recsOf code ws y c 0 0) (rootAt q s) = recOf code ws y s q v := by
  obtain ⟨pre, post, e, hl⟩ := recs_decomp code ws y c hs
  have hpos := tokens_length_pos s
  have hln := length_recsOf code ws y s q v
  unfold recAt rootAt
  rw [e, List.getD_eq_getElem?_getD, List.append_assoc, List.getElem?_append_right (by omega),
    List.getElem?_append_left (by omega), show q + s.tokens.length - 1 - pre.length = s.tokens.length - 1 by omega,
    recsOf_last]
  rfl

/-- The token of the whole expression at the root of a subexpression is the last token of the subexpression. -/
theorem tokAt_root {s : CExpr R.signature} {q v : ℕ} (hs : SubAt c 0 0 s q v) :
    c.tokens[rootAt q s]? = s.tokens.getLast? := by
  obtain ⟨pre, post, e, hl⟩ := toks_decomp c hs
  have hpos := tokens_length_pos s
  unfold rootAt
  rw [e, List.append_assoc, List.getElem?_append_right (by omega), List.getElem?_append_left (by omega),
    show q + s.tokens.length - 1 - pre.length = s.tokens.length - 1 by omega, List.getLast?_eq_getElem?]

/-- The last token of a node carries its root tag. -/
theorem getLast_tokens_tag : ∀ s : CExpr R.signature, s.tokens.getLast?.map Prod.fst = some (rootTag s)
  | .occ _ => by simp [CExpr.tokens, rootTag]
  | .read _ => by simp [CExpr.tokens, rootTag]
  | .table _ _ _ => by simp [CExpr.tokens, rootTag]
  | .identity _ => by simp [CExpr.tokens, rootTag]
  | .cup _ => by simp [CExpr.tokens, rootTag]
  | .cap _ => by simp [CExpr.tokens, rootTag]
  | .select [] => by simp [CExpr.tokens, rootTag]
  | .select (a :: ls) => by
      simp only [CExpr.tokens, rootTag, List.getLast?_cons, List.getLast?_map]
      rcases h : (a :: ls).getLast? with _ | b
      · simp at h
      · rfl
  | .comp _ _ => by simp [CExpr.tokens, rootTag]
  | .tensor _ _ => by simp [CExpr.tokens, rootTag]

/-- **The tag of the root token of a subterm.** -/
theorem tag_root {s : CExpr R.signature} {q v : ℕ} (hs : SubAt c 0 0 s q v) :
    (tokAt c.tokens (rootAt q s)).1 = rootTag s := by
  have h1 := tokAt_root c hs
  have h2 := getLast_tokens_tag s
  rw [← h1] at h2
  unfold tokAt
  rw [List.getD_eq_getElem?_getD]
  rcases e : c.tokens[rootAt q s]? with _ | t
  · rw [e] at h2; simp at h2
  · rw [e] at h2; simp only [Option.map_some, Option.some.injEq] at h2; simp [h2]

/-- The token at the root of an occurrence subexpression carries the number of its coupon. -/
theorem num_root_occ {k : Fin R.signature.coupons} {q v : ℕ} (hs : SubAt c 0 0 (.occ k) q v) :
    (tokAt c.tokens (rootAt q (.occ k))).2.1 = k.val := by
  have h1 := tokAt_root c hs
  unfold tokAt
  rw [List.getD_eq_getElem?_getD, h1]
  simp [CExpr.tokens]

/-- **The tokens of the subterm at its root.** -/
theorem sliceAt_root {s : CExpr R.signature} {q v : ℕ} (hs : SubAt c 0 0 s q v) :
    sliceAt c.tokens (recsOf code ws y c 0 0) (rootAt q s) = s.tokens := by
  obtain ⟨pre, post, e, hl⟩ := toks_decomp c hs
  have hpos := tokens_length_pos s
  unfold sliceAt
  rw [recAt_root code ws y c hs]
  simp only [recOf, rootAt]
  rw [e, List.append_assoc, List.drop_left' hl, show q + s.tokens.length - 1 + 1 - q = s.tokens.length by omega,
    List.take_left' rfl]

/-- **The records and tokens give the data of the walk** at the roots of all subterms (Lemma 14.37): the island test
reads the tokens of the subterm. -/
theorem walkLayout_of_recs (carries : Fin R.signature.coupons → Bool) (isIslandC : CExpr R.signature → Bool)
    (islandTok : List CToken → Bool) (hisl : ∀ s : CExpr R.signature, islandTok s.tokens = isIslandC s) :
    WalkLayout code ws carries isIslandC y
      (fun p => (tokAt c.tokens p).1)
      (fun p => (recAt (recsOf code ws y c 0 0) p).1)
      (fun p => (recAt (recsOf code ws y c 0 0) p).2.1)
      (fun p => (recAt (recsOf code ws y c 0 0) p).2.2.1)
      (fun p => (recAt (recsOf code ws y c 0 0) p).2.2.2)
      (fun p => islandTok (sliceAt c.tokens (recsOf code ws y c 0 0) p))
      (fun p => occAt carries c.tokens (recsOf code ws y c 0 0) p) c where
  tag_comp f g q v hs := by rw [tag_root c hs]; rfl
  tag_tensor f g q v hs := by rw [tag_root c hs]; rfl
  tag_leaf s q v hs hl := by
    rw [tag_root c hs]
    cases s with
    | comp _ _ => exact hl.elim
    | tensor _ _ => exact hl.elim
    | select ls => cases ls <;> simp [rootTag]
    | _ => simp [rootTag]
  start_comp f g q v hs := by
    rw [← rootAt_comp_g, recAt_root code ws y c (SubAt.compR hs)]
    rfl
  start_tensor f g q v hs := by
    rw [← rootAt_tensor_g, recAt_root code ws y c (SubAt.tens_r hs)]
    rfl
  nV_comp f g q v hs := by
    rw [recAt_root code ws y c (SubAt.compL hs)]
    rfl
  nV_tensor f g q v hs := by
    rw [recAt_root code ws y c (SubAt.tens_l hs)]
    rfl
  iL_tensor f g q v hs := by
    rw [recAt_root code ws y c (SubAt.tens_l hs)]
    rfl
  top_tensor f g q v hs := by
    rw [← rootAt_tensor_g, recAt_root code ws y c (SubAt.tens_r hs)]
    exact (topC_take code g (y.drop (v + nVars f)) (nVars g) le_rfl).symm
  island_comp f g q v hs := by
    show islandTok (sliceAt c.tokens (recsOf code ws y c 0 0) (rootAt q (CExpr.comp f g))) = _
    rw [sliceAt_root code ws y c hs, hisl]
  occ_comp f g q v hs := by
    have hf := SubAt.compL hs
    have hg := SubAt.compR hs
    have e1 : rootAt q (CExpr.comp f g) - 1 = rootAt (q + f.tokens.length) g := (rootAt_comp_g q f g).symm
    have e2 : (recAt (recsOf code ws y c 0 0) (rootAt (q + f.tokens.length) g)).1 - 1 = rootAt q f := by
      rw [recAt_root code ws y c hg]
      rfl
    simp only [occAt, e1, e2, tag_root c hf, tag_root c hg]
    cases f with
    | occ k =>
        rw [num_root_occ c hf]
        have hk : carriesN carries k.val = carries k := by simp [carriesN, k.isLt]
        rw [hk]
        cases g with
        | select ls => cases ls <;> simp [rootTag, occReadNode]
        | _ => simp [rootTag, occReadNode]
    | select ls => cases ls <;> simp [rootTag, occReadNode]
    | _ => simp [rootTag, occReadNode]

end Layout

end SymPlGH.Evaluation.Odd.Record.EvenProg
