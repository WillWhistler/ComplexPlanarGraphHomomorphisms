module

public import SymPlGH.Paper.Section14PlusShapeCodeGeneric
public import SymPlGH.Even.Direct.RecordCompressed
public import SymPlGH.Even.Direct.Compile.CompileProgramTokens

/-!
# The expansion of a compressed expression of bounded size, read off a key (Lemmas 14.36 and 14.37)

A compressed expression refers to the words of a word program by their addresses. When every word it refers to has
at most `B` letters, all from a fixed finite list, its expansion is determined by a word over a finite alphabet, its
*key* (`localKey`): the tokens of the expression, each address replaced by the indices of the letters of its word in
the list. The key is read back into the expansion by a stack machine (`keyExpand`, `keyExpand_localKey`).

* `spellCode`, `wordCodes`: the indices of the letters of a word, when it is short and listed; the codes of all words
  of a word program and of their duals, node after node (`wordCodes_getD`);
* `RTok`, `localTok`, `localKey`: the letters of the keys and the key of a compressed expression;
* `keyExpand_localKey`: **the key names the expansion**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct (CExpr CToken CompressedExpansion portWordAt OExpr WordProgram Letter Word castSource
  readsOn)

attribute [local instance] Classical.propDecidable

/-! ## The codes of short listed words -/

section Codes

variable (Ls : List Letter) (B : ℕ)

/-- The codes of words: the indices of their letters in the list, when there are at most `B`. -/
abbrev LWord : Type := Option (BoundedList (Fin Ls.length) B)

/-- The index of a letter among the first `j` of the list, the first one. -/
def letterSearch : ℕ → Letter → Option (Fin Ls.length)
  | 0, _ => none
  | j + 1, a =>
      match letterSearch j a with
      | some i => some i
      | none => if h : j < Ls.length then (if Ls[j] = a then some ⟨j, h⟩ else none) else none

theorem letterSearch_spec : ∀ (j : ℕ) (a : Letter) (i : Fin Ls.length), letterSearch Ls j a = some i → Ls[i] = a
  | 0, _, _, h => by simp [letterSearch] at h
  | j + 1, a, i, h => by
      simp only [letterSearch] at h
      rcases hj : letterSearch Ls j a with _ | i2
      · rw [hj] at h
        simp only at h
        split_ifs at h with h1 h2
        cases h
        exact h2
      · rw [hj] at h
        obtain rfl := Option.some.inj h
        exact letterSearch_spec j a _ hj

theorem letterSearch_isSome : ∀ (j : ℕ) (a : Letter) (k : ℕ) (hk : k < Ls.length), k < j → Ls[k] = a →
    (letterSearch Ls j a).isSome
  | 0, _, _, _, hkj, _ => absurd hkj (Nat.not_lt_zero _)
  | j + 1, a, k, hk, hkj, hka => by
      simp only [letterSearch]
      rcases hj : letterSearch Ls j a with _ | i2
      · simp only
        by_cases hkj' : k < j
        · have := letterSearch_isSome j a k hk hkj' hka
          rw [hj] at this
          simp at this
        · have hkeq : k = j := by omega
          subst hkeq
          simp [hk, hka]
      · simp

/-- The index of a letter in the list. -/
def keyLetterIdx (a : Letter) : Option (Fin Ls.length) := letterSearch Ls Ls.length a

theorem letterIdx_spec {a : Letter} {i : Fin Ls.length} (h : keyLetterIdx Ls a = some i) : Ls[i] = a :=
  letterSearch_spec Ls _ a i h

theorem letterIdx_isSome {a : Letter} (ha : a ∈ Ls) : (keyLetterIdx Ls a).isSome := by
  obtain ⟨k, hk, hka⟩ := List.getElem_of_mem ha
  exact letterSearch_isSome Ls _ a k hk hk hka

/-- **The code of a word**: the indices of its letters in the list, when it has at most `B` letters, all listed. -/
def spellCode (w : Word) : LWord Ls B := (w.mapM (keyLetterIdx Ls)).bind (boundedCode B)

theorem mapM_letterIdx_spec : ∀ (w : Word) (iw : List (Fin Ls.length)), w.mapM (keyLetterIdx Ls) = some iw →
    iw.map (fun i => Ls[i]) = w
  | [], iw, h => by simp at h; subst h; rfl
  | a :: w, iw, h => by
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at h
      cases ha : keyLetterIdx Ls a with
      | none => rw [ha] at h; simp at h
      | some i =>
          rw [ha] at h
          cases hw : w.mapM (keyLetterIdx Ls) with
          | none => rw [hw] at h; simp at h
          | some iw' =>
              rw [hw] at h
              simp only [Option.bind_some, Option.some.injEq] at h
              subst h
              simp only [List.map_cons, letterIdx_spec Ls ha, mapM_letterIdx_spec w iw' hw]

theorem mapM_letterIdx_isSome : ∀ (w : Word), (∀ a ∈ w, a ∈ Ls) → ∃ iw, w.mapM (keyLetterIdx Ls) = some iw ∧
    iw.length = w.length
  | [], _ => ⟨[], by simp, rfl⟩
  | a :: w, h => by
      obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp (letterIdx_isSome Ls (h a (by simp)))
      obtain ⟨iw, hiw, hl⟩ := mapM_letterIdx_isSome w fun b hb => h b (by simp [hb])
      refine ⟨i :: iw, ?_, by simp [hl]⟩
      simp [List.mapM_cons, hi, hiw]

/-- **A code names its word.** -/
theorem spellCode_get {w : Word} {iw : BoundedList (Fin Ls.length) B} (h : spellCode Ls B w = some iw) :
    iw.1.map (fun i => Ls[i]) = w := by
  unfold spellCode at h
  cases hw : w.mapM (keyLetterIdx Ls) with
  | none => rw [hw] at h; simp at h
  | some iw' =>
      rw [hw] at h
      simp only [Option.bind_some, boundedCode] at h
      split_ifs at h with hl
      cases h
      exact mapM_letterIdx_spec Ls w iw' hw

/-- **A short listed word has a code.** -/
theorem spellCode_isSome {w : Word} (hw : ∀ a ∈ w, a ∈ Ls) (hl : w.length ≤ B) : (spellCode Ls B w).isSome := by
  obtain ⟨iw, hiw, hlen⟩ := mapM_letterIdx_isSome Ls w hw
  simp [spellCode, hiw, boundedCode, hlen, hl]; rfl

/-- The code of a concatenation from the codes of its parts. -/
def catCode (x y : LWord Ls B) : LWord Ls B :=
  match x, y with
  | some a, some b => boundedCode B (a.1 ++ b.1)
  | _, _ => none

theorem mapM_letterIdx_append (u v : Word) :
    (u ++ v).mapM (keyLetterIdx Ls) = (u.mapM (keyLetterIdx Ls)).bind fun a => (v.mapM (keyLetterIdx Ls)).map (a ++ ·) := by
  induction u with
  | nil => simp
  | cons x u ih =>
      simp only [List.cons_append, List.mapM_cons, ih, Option.bind_eq_bind, Option.pure_def]
      cases keyLetterIdx Ls x <;> simp
      cases u.mapM (keyLetterIdx Ls) <;> simp
      cases v.mapM (keyLetterIdx Ls) <;> simp

theorem mapM_length {u : Word} {a : List (Fin Ls.length)} (h : u.mapM (keyLetterIdx Ls) = some a) :
    a.length = u.length := by
  have := mapM_letterIdx_spec Ls u a h
  rw [← this, List.length_map]

/-- **The code of a concatenation is the concatenation of the codes**, when it is short. -/
theorem spellCode_append (u v : Word) :
    spellCode Ls B (u ++ v) = catCode Ls B (spellCode Ls B u) (spellCode Ls B v) := by
  unfold spellCode
  rw [mapM_letterIdx_append]
  cases hu : u.mapM (keyLetterIdx Ls) with
  | none => simp [catCode]
  | some a =>
      cases hv : v.mapM (keyLetterIdx Ls) with
      | none =>
          simp only [Option.bind_some, Option.map_none, Option.bind_none]
          cases boundedCode B a <;> rfl
      | some b =>
          simp only [Option.bind_some, Option.map_some]
          unfold boundedCode
          by_cases hab : (a ++ b).length ≤ B
          · have ha : a.length ≤ B := by rw [List.length_append] at hab; omega
            have hb : b.length ≤ B := by rw [List.length_append] at hab; omega
            simp [ha, hb, hab, catCode, boundedCode]
          · have hab' : ¬ a.length + b.length ≤ B := by simpa using hab
            simp only [hab, dite_false]
            by_cases ha : a.length ≤ B
            · by_cases hb : b.length ≤ B
              · simp [ha, hb, catCode, boundedCode, hab']
              · simp [ha, hb, catCode]
            · simp [ha, catCode]

/-- The codes of a word and of its dual. -/
def wpair (w : Word) : LWord Ls B × LWord Ls B := (spellCode Ls B w, spellCode Ls B (WordNode.dualWord w))

/-- **The codes of a node of a word program** from the codes of the earlier nodes. -/
def nodePair (acc : List (LWord Ls B × LWord Ls B)) : WordNode ℕ ℕ → LWord Ls B × LWord Ls B
  | .empty => wpair Ls B []
  | .letter a b => wpair Ls B [(a, b)]
  | .cat x y => (catCode Ls B (acc.getD x (wpair Ls B [])).1 (acc.getD y (wpair Ls B [])).1,
      catCode Ls B (acc.getD y (wpair Ls B [])).2 (acc.getD x (wpair Ls B [])).2)
  | .dual x => ((acc.getD x (wpair Ls B [])).2, (acc.getD x (wpair Ls B [])).1)

theorem getD_map_wpair (accW : List Word) (i : ℕ) :
    (accW.map (wpair Ls B)).getD i (wpair Ls B []) = wpair Ls B (accW.getD i []) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases accW[i]? <;> rfl

theorem dualWord_dualWord_key (w : Word) : WordNode.dualWord (WordNode.dualWord w) = w := by
  simp [WordNode.dualWord, List.map_reverse, Function.comp_def]

theorem nodePair_spec (accW : List Word) (nd : WordNode ℕ ℕ) :
    nodePair Ls B (accW.map (wpair Ls B)) nd = wpair Ls B (nd.read fun i => accW.getD i []) := by
  cases nd with
  | empty => rfl
  | letter a b => rfl
  | cat x y =>
      simp only [nodePair]
      rw [getD_map_wpair, getD_map_wpair]
      simp only [WordNode.read, wpair, WordNode.dualWord_append, spellCode_append]
  | dual x =>
      simp only [nodePair]
      rw [getD_map_wpair]
      simp only [WordNode.read, wpair, dualWord_dualWord_key]

/-- One node of the pass over a word program. -/
def keyNodeStep (acc : List (LWord Ls B × LWord Ls B)) (nd : WordNode ℕ ℕ) : List (LWord Ls B × LWord Ls B) :=
  acc ++ [nodePair Ls B acc nd]

theorem foldl_nodeStep : ∀ (ws : WordProgram) (accW : List Word),
    ws.foldl (keyNodeStep Ls B) (accW.map (wpair Ls B)) = (WordProgram.readsFrom accW ws).map (wpair Ls B)
  | [], _ => rfl
  | nd :: ws, accW => by
      rw [List.foldl_cons, keyNodeStep, nodePair_spec, WordProgram.readsFrom]
      rw [← foldl_nodeStep ws (accW ++ [nd.read fun i => accW.getD i []])]
      simp

/-- **The codes of the words of a word program and of their duals.** -/
def wordCodes (ws : WordProgram) : List (LWord Ls B × LWord Ls B) := ws.foldl (keyNodeStep Ls B) []

theorem wordCodes_getD (ws : WordProgram) (i : ℕ) :
    (wordCodes Ls B ws).getD i (wpair Ls B []) = wpair Ls B (ws.word i) := by
  have h := foldl_nodeStep Ls B ws []
  simp only [List.map_nil] at h
  rw [wordCodes, h, getD_map_wpair]
  rfl

/-- The code of the word at an oriented address. -/
def portCode (P : List (LWord Ls B × LWord Ls B)) (p : ℕ × Bool) : LWord Ls B :=
  if p.2 then (P.getD p.1 (wpair Ls B [])).2 else (P.getD p.1 (wpair Ls B [])).1

theorem portCode_wordCodes (ws : WordProgram) (p : ℕ × Bool) :
    portCode Ls B (wordCodes Ls B ws) p = spellCode Ls B (portWordAt ws p) := by
  obtain ⟨i, b⟩ := p
  simp only [portCode]
  rw [wordCodes_getD]
  cases b <;> simp [wpair, portWordAt]

end Codes

/-! ## The keys -/

/-- **The letters of the keys**: the tokens of a compressed expression with the addresses replaced by codes of
words. -/
inductive RTok (n c m B : ℕ) where
  | occ (k : Fin c)
  | read (a : Fin n)
  | table (tr : Bool) (u v : Option (BoundedList (Fin m) B))
  | identity (w : Option (BoundedList (Fin m) B))
  | cup (w : Option (BoundedList (Fin m) B))
  | cap (w : Option (BoundedList (Fin m) B))
  | selTag
  | letter (a : Fin n)
  | comp
  | tensor
  | bad
  deriving DecidableEq, Fintype

section Keys

variable {n : ℕ} {S : CouponSignature n} (Ls : List Letter) (B trl : ℕ)

/-- **The letter of the key of a token**, at the codes of the words of the program. -/
def localTok (P : List (LWord Ls B × LWord Ls B)) (t : CToken) : RTok n S.coupons Ls.length B :=
  match t with
  | (0, a, _, _) => if h : a < S.coupons then .occ ⟨a, h⟩ else .bad
  | (1, a, _, _) => if h : a < n then .read ⟨a, h⟩ else .bad
  | (2, l, s, u) => .table (decide (l = trl)) (portCode Ls B P s) (portCode Ls B P u)
  | (3, _, w, _) => .identity (portCode Ls B P w)
  | (4, _, w, _) => .cup (portCode Ls B P w)
  | (5, _, w, _) => .cap (portCode Ls B P w)
  | (6, _, _, _) => .selTag
  | (7, a, _, _) => if h : a < n then .letter ⟨a, h⟩ else .bad
  | (8, _, _, _) => .comp
  | (9, _, _, _) => .tensor
  | _ => .bad

/-- **The key of a compressed expression** at a word program. -/
def localKey (ws : WordProgram) (c : CExpr S) : List (RTok n S.coupons Ls.length B) :=
  c.tokens.map (localTok (S := S) Ls B trl (wordCodes Ls B ws))

/-- The entries of the stack of the reading of keys: an expression, or a selection being read. -/
inductive KEnt (S : CouponSignature n) where
  | ex (s : Σ u v, OExpr S u v)
  | sel (ls : List (Fin n))

/-- The expression of an entry. -/
def KEnt.toAny : KEnt S → Σ u v, OExpr S u v
  | .ex s => s
  | .sel ls => ⟨ls, ls, readsOn ls⟩

/-- The word of a code. -/
def keyWordOf (c : LWord Ls B) : Option Word := c.map fun b => b.1.map fun i => Ls[i]

variable (X : CompressedExpansion S)

/-- **One step of the reading of a key.** -/
def keyStep (st : Option (List (KEnt S))) (t : RTok n S.coupons Ls.length B) : Option (List (KEnt S)) :=
  st.bind fun st =>
    match t, st with
    | .occ k, st => some (.ex ⟨_, _, Expr.coupon k⟩ :: st)
    | .read a, st => some (.ex ⟨_, _, Expr.read a⟩ :: st)
    | .table tr u v, st => (keyWordOf Ls B u).bind fun u' => (keyWordOf Ls B v).bind fun v' =>
        (X.table (if tr then trl else trl + 1) u' v').map fun e => .ex ⟨_, _, e⟩ :: st
    | .identity w, st => (keyWordOf Ls B w).map fun w' => .ex ⟨_, _, Expr.id (w'.map X.letterOf)⟩ :: st
    | .cup w, st => (keyWordOf Ls B w).bind fun w' => (X.cup w').map fun e => .ex ⟨_, _, e⟩ :: st
    | .cap w, st => (keyWordOf Ls B w).bind fun w' => (X.cap w').map fun e => .ex ⟨_, _, e⟩ :: st
    | .selTag, st => some (.sel [] :: st)
    | .letter a, .sel ls :: st => some (.sel (ls ++ [a]) :: st)
    | .comp, g :: f :: st =>
        if h : g.toAny.1 = f.toAny.2.1 then
          some (.ex ⟨f.toAny.1, g.toAny.2.1, Expr.comp f.toAny.2.2 (castSource h g.toAny.2.2)⟩ :: st)
        else none
    | .tensor, g :: f :: st => some (.ex ⟨_, _, Expr.tensor f.toAny.2.2 g.toAny.2.2⟩ :: st)
    | _, _ => none

/-- **The expansion named by a key.** -/
def keyExpand (key : List (RTok n S.coupons Ls.length B)) : Option (Σ u v, OExpr S u v) :=
  match key.foldl (keyStep Ls B trl X) (some []) with
  | some [e] => some e.toAny
  | _ => none

theorem dite_of_pos_any {α : Type} {c : Prop} (inst : Decidable c) (h : c) (t : c → α) (e : ¬c → α) :
    @dite α c inst t e = t h := by
  cases inst with
  | isFalse hn => exact absurd h hn
  | isTrue _ => rfl

/-- The addresses of the words of a compressed expression. -/
def cPorts : CExpr S → List (ℕ × Bool)
  | .table _ s t => [s, t]
  | .identity w => [w]
  | .cup w => [w]
  | .cap w => [w]
  | .comp f g => cPorts f ++ cPorts g
  | .tensor f g => cPorts f ++ cPorts g
  | _ => []

theorem wordOf_spellCode {w : Word} (h : (spellCode Ls B w).isSome) : keyWordOf Ls B (spellCode Ls B w) = some w := by
  obtain ⟨iw, hiw⟩ := Option.isSome_iff_exists.mp h
  rw [hiw]
  simp only [keyWordOf, Option.map_some]
  rw [spellCode_get Ls B hiw]

theorem foldl_letters (X : CompressedExpansion S) (rest : List (RTok n S.coupons Ls.length B))
    (st : List (KEnt S)) : ∀ (ls' ls : List (Fin n)),
    ((ls'.map fun a => RTok.letter a) ++ rest).foldl (keyStep Ls B trl X) (some (.sel ls :: st)) =
      rest.foldl (keyStep Ls B trl X) (some (.sel (ls ++ ls') :: st))
  | [], ls => by simp
  | a :: ls', ls => by
      rw [List.map_cons, List.cons_append, List.foldl_cons]
      have : keyStep Ls B trl X (some (.sel ls :: st)) (RTok.letter a) = some (.sel (ls ++ [a]) :: st) := rfl
      rw [this, foldl_letters X rest st ls' (ls ++ [a])]
      simp

/-- **Reading the key of an expression pushes its expansion**, when every word it refers to has a code and the
tables off the label `trl` are empty. -/
theorem foldl_localKey (htab : ∀ l u v, l ≠ trl → X.table l u v = none) (ws : WordProgram) :
    ∀ (c : CExpr S) (s : Σ u v, OExpr S u v) (p : List ℕ), CExpr.expandVars X ws c = some (s, p) →
      (∀ q ∈ cPorts c, (spellCode Ls B (portWordAt ws q)).isSome) →
      ∀ (rest : List (RTok n S.coupons Ls.length B)) (st : List (KEnt S)),
        ∃ ent : KEnt S, ent.toAny = s ∧
          (localKey (S := S) Ls B trl ws c ++ rest).foldl (keyStep Ls B trl X) (some st) =
            rest.foldl (keyStep Ls B trl X) (some (ent :: st)) := by
  intro c
  induction c with
  | occ k =>
      intro s p h _ rest st
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      refine ⟨.ex ⟨_, _, Expr.coupon k⟩, rfl, ?_⟩
      simp [localKey, CExpr.tokens, localTok, k.isLt, keyStep]
  | read a =>
      intro s p h _ rest st
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      refine ⟨.ex ⟨_, _, Expr.read a⟩, rfl, ?_⟩
      simp [localKey, CExpr.tokens, localTok, a.isLt, keyStep]
  | table l s₀ t₀ =>
      intro s p h hp rest st
      simp only [CExpr.expandVars] at h
      cases ht : X.table l (portWordAt ws s₀) (portWordAt ws t₀) with
      | none => rw [ht] at h; simp at h
      | some e =>
          rw [ht] at h
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          have hl : l = trl := by
            by_contra hne
            rw [htab l _ _ hne] at ht
            simp at ht
          subst hl
          refine ⟨.ex ⟨_, _, e⟩, rfl, ?_⟩
          have h1 := wordOf_spellCode Ls B (hp s₀ (by simp [cPorts]))
          have h2 := wordOf_spellCode Ls B (hp t₀ (by simp [cPorts]))
          simp only [localKey, CExpr.tokens, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
            List.foldl_cons, localTok, portCode_wordCodes, decide_true]
          congr 1
          simp only [keyStep, Option.bind_some, h1, h2, ite_true, ht, Option.map_some]
  | identity w =>
      intro s p h hp rest st
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      refine ⟨.ex ⟨_, _, Expr.id ((portWordAt ws w).map X.letterOf)⟩, rfl, ?_⟩
      have h1 := wordOf_spellCode Ls B (hp w (by simp [cPorts]))
      simp only [localKey, CExpr.tokens, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        List.foldl_cons, localTok, portCode_wordCodes]
      congr 1
      simp only [keyStep, Option.bind_some, h1, Option.map_some]
  | cup w =>
      intro s p h hp rest st
      simp only [CExpr.expandVars] at h
      cases ht : X.cup (portWordAt ws w) with
      | none => rw [ht] at h; simp at h
      | some e =>
          rw [ht] at h
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          refine ⟨.ex ⟨_, _, e⟩, rfl, ?_⟩
          have h1 := wordOf_spellCode Ls B (hp w (by simp [cPorts]))
          simp only [localKey, CExpr.tokens, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
            List.foldl_cons, localTok, portCode_wordCodes]
          congr 1
          simp only [keyStep, Option.bind_some, h1, ht, Option.map_some]
  | cap w =>
      intro s p h hp rest st
      simp only [CExpr.expandVars] at h
      cases ht : X.cap (portWordAt ws w) with
      | none => rw [ht] at h; simp at h
      | some e =>
          rw [ht] at h
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          refine ⟨.ex ⟨_, _, e⟩, rfl, ?_⟩
          have h1 := wordOf_spellCode Ls B (hp w (by simp [cPorts]))
          simp only [localKey, CExpr.tokens, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
            List.foldl_cons, localTok, portCode_wordCodes]
          congr 1
          simp only [keyStep, Option.bind_some, h1, ht, Option.map_some]
  | select ls =>
      intro s p h _ rest st
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      refine ⟨.sel ls, rfl, ?_⟩
      have hmap : (localKey (S := S) Ls B trl ws (.select ls)) = RTok.selTag :: ls.map fun a => RTok.letter a := by
        simp only [localKey, CExpr.tokens, List.map_cons, List.map_map]
        congr 1
        refine List.map_congr_left fun a _ => ?_
        simp [localTok, CExpr.letterTok, a.isLt]
      rw [hmap, List.cons_append, List.foldl_cons]
      have : keyStep Ls B trl X (some st) RTok.selTag = some (.sel [] :: st) := rfl
      rw [this, foldl_letters Ls B trl X rest st ls []]
      simp
  | comp f g ihf ihg =>
      intro s p h hp rest st
      simp only [CExpr.expandVars] at h
      cases hf : CExpr.expandVars X ws f with
      | none => rw [hf] at h; simp at h
      | some rf =>
          obtain ⟨⟨u, v, e⟩, pf⟩ := rf
          cases hg : CExpr.expandVars X ws g with
          | none => rw [hf, hg] at h; simp at h
          | some rg =>
              obtain ⟨⟨v', w, e'⟩, pg⟩ := rg
              rw [hf, hg] at h
              simp only at h
              split_ifs at h with hvv
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, -⟩ := h
              obtain ⟨ef, hef, hfold⟩ := ihf _ _ hf (fun q hq => hp q (by simp [cPorts, hq]))
                (localKey (S := S) Ls B trl ws g ++ (RTok.comp :: rest)) st
              obtain ⟨eg, heg, hgold⟩ := ihg _ _ hg (fun q hq => hp q (by simp [cPorts, hq]))
                (RTok.comp :: rest) (ef :: st)
              refine ⟨.ex ⟨u, w, Expr.comp e (castSource hvv e')⟩, rfl, ?_⟩
              have hk : localKey (S := S) Ls B trl ws (.comp f g) =
                  localKey (S := S) Ls B trl ws f ++ localKey (S := S) Ls B trl ws g ++ [RTok.comp] := by
                simp [localKey, CExpr.tokens, localTok]
              rw [hk, List.append_assoc, List.append_assoc, List.singleton_append, hfold, hgold, List.foldl_cons]
              congr 1
              have hc : keyStep Ls B trl X (some (eg :: ef :: st)) RTok.comp =
                  keyStep Ls B trl X (some (.ex eg.toAny :: .ex ef.toAny :: st)) RTok.comp := rfl
              rw [hc, hef, heg]
              simp only [keyStep, Option.bind_some, KEnt.toAny]
              exact dite_of_pos_any _ hvv _ _
  | tensor f g ihf ihg =>
      intro s p h hp rest st
      simp only [CExpr.expandVars] at h
      cases hf : CExpr.expandVars X ws f with
      | none => rw [hf] at h; simp at h
      | some rf =>
          obtain ⟨⟨u, v, e⟩, pf⟩ := rf
          cases hg : CExpr.expandVars X ws g with
          | none => rw [hf, hg] at h; simp at h
          | some rg =>
              obtain ⟨⟨u', v', e'⟩, pg⟩ := rg
              rw [hf, hg] at h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, -⟩ := h
              obtain ⟨ef, hef, hfold⟩ := ihf _ _ hf (fun q hq => hp q (by simp [cPorts, hq]))
                (localKey (S := S) Ls B trl ws g ++ (RTok.tensor :: rest)) st
              obtain ⟨eg, heg, hgold⟩ := ihg _ _ hg (fun q hq => hp q (by simp [cPorts, hq]))
                (RTok.tensor :: rest) (ef :: st)
              refine ⟨.ex ⟨_, _, Expr.tensor e e'⟩, rfl, ?_⟩
              have hk : localKey (S := S) Ls B trl ws (.tensor f g) =
                  localKey (S := S) Ls B trl ws f ++ localKey (S := S) Ls B trl ws g ++ [RTok.tensor] := by
                simp [localKey, CExpr.tokens, localTok]
              rw [hk, List.append_assoc, List.append_assoc, List.singleton_append, hfold, hgold, List.foldl_cons]
              congr 1
              have hc : keyStep Ls B trl X (some (eg :: ef :: st)) RTok.tensor =
                  keyStep Ls B trl X (some (.ex eg.toAny :: .ex ef.toAny :: st)) RTok.tensor := rfl
              rw [hc, hef, heg]
              rfl

/-- **The key names the expansion**, when every word of the expression has a code and the tables off the label
`trl` are empty. -/
theorem keyExpand_localKey (htab : ∀ l u v, l ≠ trl → X.table l u v = none) (ws : WordProgram) (c : CExpr S)
    {s : Σ u v, OExpr S u v} {p : List ℕ} (h : CExpr.expandVars X ws c = some (s, p))
    (hp : ∀ q ∈ cPorts c, (spellCode Ls B (portWordAt ws q)).isSome) :
    keyExpand Ls B trl X (localKey (S := S) Ls B trl ws c) = some s := by
  obtain ⟨ent, hent, hfold⟩ := foldl_localKey Ls B trl X htab ws c s p h hp [] []
  rw [List.append_nil] at hfold
  rw [keyExpand, hfold]
  simp [hent]

theorem length_localKey (ws : WordProgram) (c : CExpr S) :
    (localKey (S := S) Ls B trl ws c).length = c.tokens.length := by
  simp [localKey]

end Keys

end SymPlGH.Paper.Section14Record
