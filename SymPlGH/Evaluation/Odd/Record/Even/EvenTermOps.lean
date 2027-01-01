module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenTermRefProgram
public import SymPlGH.Evaluation.Odd.Record.Even.EvenTermSplit

/-!
# The operations on the tokens of a selected word over the decorated program

Lemma 14.37. The evaluator keeps selected words as terms over the decorated program
(`decoAlg`) and never expands them. On their postfix tokens:
* the length is the sum of the lengths of the leaves (`termLen_tokens`);
* a move multiplies the members of the references and moves the explicit words (`tokens_move`);
* a prefix or a suffix descends one path of the term: at a concatenation the second child starts at the split of
  its tokens (`splitScan_append`), the first child is kept or dropped by its length, and at the leaf the prefix or
  suffix of the explicit word or of the node is taken (`termTakeStep`, `termDropStep`, `termTake_iterate`,
  `termDrop_iterate`).
Terms with the slots of the duplications of COPY (`dupRef`) are not among these (`NoDupRef`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct (DecoProgram DecoNode Letter)
open SymPlGH.Record.Direct.CompileProg (NB BB LNB lensOf lensOf_getD)

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L}

/-! ## Terms without the slots of the duplications of COPY -/

/-- A term has no slots of the duplications of COPY. -/
def NoDupRef {G : Type} : DecoSel R G → Prop
  | .lit _ => True
  | .ref _ _ _ => True
  | .cat x y => NoDupRef x ∧ NoDupRef y
  | .dupRef _ _ _ _ => False

/-- The kind of a token for the scan of the stack depth: a concatenation is binary, every other token a leaf. -/
def decoKind {G : Type} (t : DecoTok R G) : ℕ := if t.1 = 2 then 1 else 0

/-- The tokens of a decorated selection form a postfix term. -/
theorem postfixTerm_tokens {G : Type} [Inhabited G] : ∀ σ : DecoSel R G, PostfixTerm decoKind σ.tokens
  | .lit s => PostfixTerm.leaf _ [] (by simp [decoKind]) (by simp)
  | .ref i g b => PostfixTerm.leaf _ [] (by simp [decoKind]) (by simp)
  | .dupRef t i g b => PostfixTerm.leaf _ [] (by simp [decoKind]) (by simp)
  | .cat x y => PostfixTerm.node _ _ _ (postfixTerm_tokens x) (postfixTerm_tokens y) (by simp [decoKind])

/-- **The tokens of the two children of a concatenation are found by the scan.** -/
theorem split_cat_tokens {G : Type} [Inhabited G] (x y : DecoSel R G) :
    (splitScan decoKind (x.tokens ++ y.tokens)).2.2 = x.tokens.length :=
  splitScan_append decoKind (postfixTerm_tokens x) (postfixTerm_tokens y)

/-! ## The length -/

/-- The length of the leaf of a token. -/
def tokLen (lens : List ℕ) (t : Tok R) : ℕ :=
  if t.1 = 0 then t.2.1.length else if t.1 = 1 then lens.getD t.2.2.1 0
  else if t.1 = 3 then 2 * lens.getD t.2.2.1 0 else 0

/-- The length of a term from its tokens. -/
def termLen (lens : List ℕ) (ts : List (Tok R)) : ℕ := (ts.map (tokLen lens)).sum

/-- The lengths of a program list the lengths of its nodes. -/
theorem lensOf_getElem (P : DecoProgram) (i : ℕ) : (lensOf P)[i]?.getD 0 = P.len i := by
  rw [← List.getD_eq_getElem?_getD]; exact lensOf_getD P i

/-- **The length of a term is the sum of the lengths of its leaves.** -/
theorem termLen_tokens (P : DecoProgram) : ∀ σ : DecoSel R R.Perms, termLen (lensOf P) σ.tokens = DecoSel.len P σ
  | .lit s => by simp [termLen, tokLen, DecoSel.tokens, DecoSel.len]
  | .ref i g b => by simp [termLen, tokLen, DecoSel.tokens, DecoSel.len, lensOf_getElem]
  | .dupRef t i g b => by simp [termLen, tokLen, DecoSel.tokens, DecoSel.len, lensOf_getElem]
  | .cat x y => by
      have hx := termLen_tokens P x
      have hy := termLen_tokens P y
      simp only [termLen] at hx hy ⊢
      simp [DecoSel.tokens, DecoSel.len, hx, hy, tokLen]

/-! ## The move -/

/-- A token moved by a slot permutation. -/
def moveTok (h : R.Perms) (t : Tok R) : Tok R :=
  (t.1, if t.1 = 0 ∨ t.1 = 3 then SelWord.move h t.2.1 else t.2.1, t.2.2.1,
    if t.1 = 1 ∨ t.1 = 3 then h * t.2.2.2.1 else t.2.2.2.1, t.2.2.2.2)

/-- **A move of a term moves its tokens.** -/
theorem tokens_move (h : R.Perms) : ∀ σ : DecoSel R R.Perms, (DecoSel.move h σ).tokens = σ.tokens.map (moveTok h)
  | .lit s => by simp [DecoSel.move, moveTok, litTok]
  | .ref i g b => by simp [DecoSel.move, moveTok, refTok]
  | .dupRef t i g b => by
      simp only [DecoSel.move, DecoSel.tokens, moveTok, List.map_cons, List.map_nil]
      simp [SelWord.move, DecoSel.moveSlot]
  | .cat x y => by
      simp only [DecoSel.move, DecoSel.tokens, List.map_append, tokens_move h x, tokens_move h y, List.map_cons,
        List.map_nil]
      simp [moveTok]

/-! ## The prefix and the suffix -/

/-- The state of a descent along a term: finished, the tokens of the current subterm, the number of letters, the
kept tokens, one concatenation token per kept subterm, the final piece. -/
abbrev TState (R : RecordDatum L) := Bool × List (Tok R) × ℕ × List (Tok R) × List (Tok R) × List (Tok R)

/-- The prefix of the leaf of a token. -/
def leafTake (C : DCtx R) (c : ℕ) (t : Tok R) : List (Tok R) :=
  if t.1 = 0 then [litTok (t.2.1.take c)]
  else if t.1 = 1 then (refTakeProgram R).run (C, (t.2.2.1, t.2.2.2.1, t.2.2.2.2, c))
  else [litTok []]

/-- The suffix of the leaf of a token. -/
def leafDrop (C : DCtx R) (c : ℕ) (t : Tok R) : List (Tok R) :=
  if t.1 = 0 then [litTok (t.2.1.drop c)]
  else if t.1 = 1 then (refDropProgram R).run (C, (t.2.2.1, t.2.2.2.1, t.2.2.2.2, c))
  else [litTok []]

/-- The tokens are those of a concatenation. -/
def IsCatTok (ts : List (Tok R)) : Prop := (ts.getD (ts.length - 1) default).1 = 2

instance (ts : List (Tok R)) : Decidable (IsCatTok ts) := inferInstanceAs (Decidable (_ = _))

/-- The tokens of the first child of a concatenation. -/
def leftToks (ts : List (Tok R)) : List (Tok R) := ts.dropLast.take (splitScan decoKind ts.dropLast).2.2

/-- The tokens of the second child of a concatenation. -/
def rightToks (ts : List (Tok R)) : List (Tok R) := ts.dropLast.drop (splitScan decoKind ts.dropLast).2.2

/-- The tokens of a concatenation end with a concatenation token. -/
theorem isCatTok_cat (x y : DecoSel R R.Perms) : IsCatTok (DecoSel.cat x y).tokens := by
  unfold IsCatTok
  simp only [DecoSel.tokens, List.length_append, List.length_cons, List.length_nil]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
  simp

/-- The left tokens of a concatenation are the tokens of its first part. -/
theorem leftToks_cat (x y : DecoSel R R.Perms) : leftToks (DecoSel.cat x y).tokens = x.tokens := by
  unfold leftToks
  rw [DecoSel.tokens, List.dropLast_concat, split_cat_tokens, List.take_left' rfl]

/-- The right tokens of a concatenation are the tokens of its second part. -/
theorem rightToks_cat (x y : DecoSel R R.Perms) : rightToks (DecoSel.cat x y).tokens = y.tokens := by
  unfold rightToks
  rw [DecoSel.tokens, List.dropLast_concat, split_cat_tokens, List.drop_left' rfl]

/-- **One step of the descent of a prefix along a term.** -/
def termTakeStep (C : DCtx R) (st : TState R) : TState R :=
  if st.1 then st else
  let σ := st.2.1; let c := st.2.2.1; let acc := st.2.2.2.1; let k := st.2.2.2.2.1; let fin := st.2.2.2.2.2
  if IsCatTok σ then
    if c ≤ termLen C.2.1 (leftToks σ) then (false, leftToks σ, c, acc, k, fin)
    else (false, rightToks σ, c - termLen C.2.1 (leftToks σ), acc ++ leftToks σ, catTok :: k, fin)
  else (true, σ, c, acc, k, leafTake C c (σ.headD default))

/-- **One step of the descent of a suffix along a term.** -/
def termDropStep (C : DCtx R) (st : TState R) : TState R :=
  if st.1 then st else
  let σ := st.2.1; let c := st.2.2.1; let acc := st.2.2.2.1; let k := st.2.2.2.2.1; let fin := st.2.2.2.2.2
  if IsCatTok σ then
    if termLen C.2.1 (leftToks σ) ≤ c then (false, rightToks σ, c - termLen C.2.1 (leftToks σ), acc, k, fin)
    else (false, leftToks σ, c, rightToks σ ++ catTok :: acc, k, fin)
  else (true, σ, c, acc, k, leafDrop C c (σ.headD default))

/-- The tokens of a finished descent of a prefix. -/
def termTakeOut (st : TState R) : List (Tok R) :=
  st.2.2.2.1 ++ st.2.2.2.2.2 ++ st.2.2.2.2.1

/-- The tokens of a finished descent of a suffix. -/
def termDropOut (st : TState R) : List (Tok R) := st.2.2.2.2.2 ++ st.2.2.2.1

/-- A finished state is fixed by the step of the prefix. -/
theorem termTakeStep_done (C : DCtx R) (st : TState R) (h : st.1 = true) : termTakeStep C st = st := by
  simp [termTakeStep, h]

/-- A finished state is fixed by the step of the suffix. -/
theorem termDropStep_done (C : DCtx R) (st : TState R) (h : st.1 = true) : termDropStep C st = st := by
  simp [termDropStep, h]

/-- A step that fixes finished states fixes them under every iteration. -/
theorem iterate_doneT (f : TState R → TState R) (hf : ∀ st : TState R, st.1 = true → f st = st) :
    ∀ (n : ℕ) (st : TState R), st.1 = true → f^[n] st = st
  | 0, _, _ => rfl
  | n + 1, st, h => by rw [Function.iterate_succ_apply, hf st h, iterate_doneT f hf n st h]

variable {C : DCtx R} {D : DecoReading R}

/-- **The descent of a prefix gives the tokens of `DecoSel.take`**, after at most one step per token. -/
theorem termTake_iterate (hC : C.Fits D) :
    ∀ (τ : DecoSel R R.Perms), NoDupRef τ → ∀ (c : ℕ) (acc k fin : List (Tok R)) (n : ℕ),
      τ.size ≤ n → ((termTakeStep C)^[n] (false, τ.tokens, c, acc, k, fin)).1 = true ∧
        termTakeOut ((termTakeStep C)^[n] (false, τ.tokens, c, acc, k, fin)) =
          acc ++ (DecoSel.take C.1 D c τ).tokens ++ k := by
  have hlen : C.2.1 = lensOf C.1 := hC.1
  intro τ
  induction τ with
  | lit s =>
      intro _ c acc k fin n hn
      obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by simp [DecoSel.size] at hn; omega⟩
      rw [Function.iterate_succ_apply]
      have e : termTakeStep C (false, (DecoSel.lit s).tokens, c, acc, k, fin) =
          (true, (DecoSel.lit s).tokens, c, acc, k, [litTok (s.take c)]) := by
        simp [termTakeStep, DecoSel.tokens, IsCatTok, leafTake, litTok]
      rw [e, iterate_doneT _ (termTakeStep_done C) n _ rfl]
      exact ⟨rfl, by simp [termTakeOut, DecoSel.take, litTok]⟩
  | ref i g b =>
      intro _ c acc k fin n hn
      obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by simp [DecoSel.size] at hn; omega⟩
      rw [Function.iterate_succ_apply]
      have e : termTakeStep C (false, (DecoSel.ref i g b).tokens, c, acc, k, fin) =
          (true, (DecoSel.ref i g b).tokens, c, acc, k, (DecoSel.refTake C.1 D i g b c).tokens) := by
        simp [termTakeStep, DecoSel.tokens, IsCatTok, leafTake, refTakeProgram_run D C hC]
      rw [e, iterate_doneT _ (termTakeStep_done C) n _ rfl]
      exact ⟨rfl, by simp [termTakeOut, DecoSel.take]⟩
  | dupRef t i g b => intro h; exact h.elim
  | cat x y ihx ihy =>
      intro hd c acc k fin n hn
      obtain ⟨hdx, hdy⟩ := hd
      obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by simp [DecoSel.size] at hn; omega⟩
      simp only [DecoSel.size] at hn
      rw [Function.iterate_succ_apply]
      have hlx : termLen C.2.1 x.tokens = DecoSel.len C.1 x := by
        rw [hlen, termLen_tokens]
      by_cases hc : c ≤ DecoSel.len C.1 x
      · have e : termTakeStep C (false, (DecoSel.cat x y).tokens, c, acc, k, fin) = (false, x.tokens, c, acc, k, fin) := by
          simp only [termTakeStep, Bool.false_eq_true, ↓reduceIte, isCatTok_cat, leftToks_cat, hlx, hc]
        rw [e]
        obtain ⟨h1, h2⟩ := ihx hdx c acc k fin n (by omega)
        refine ⟨h1, ?_⟩
        rw [h2]
        simp [DecoSel.take, hc]
      · have e : termTakeStep C (false, (DecoSel.cat x y).tokens, c, acc, k, fin) =
            (false, y.tokens, c - DecoSel.len C.1 x, acc ++ x.tokens, catTok :: k, fin) := by
          simp only [termTakeStep, Bool.false_eq_true, ↓reduceIte, isCatTok_cat, leftToks_cat, rightToks_cat, hlx, hc]
        rw [e]
        obtain ⟨h1, h2⟩ := ihy hdy (c - DecoSel.len C.1 x) (acc ++ x.tokens) (catTok :: k) fin n (by omega)
        refine ⟨h1, ?_⟩
        rw [h2]
        simp [DecoSel.take, hc]

/-- **The descent of a suffix gives the tokens of `DecoSel.drop`**, after at most one step per token. -/
theorem termDrop_iterate (hC : C.Fits D) :
    ∀ (τ : DecoSel R R.Perms), NoDupRef τ → ∀ (c : ℕ) (acc k fin : List (Tok R)) (n : ℕ),
      τ.size ≤ n → ((termDropStep C)^[n] (false, τ.tokens, c, acc, k, fin)).1 = true ∧
        termDropOut ((termDropStep C)^[n] (false, τ.tokens, c, acc, k, fin)) = (DecoSel.drop C.1 D c τ).tokens ++ acc := by
  have hlen : C.2.1 = lensOf C.1 := hC.1
  intro τ
  induction τ with
  | lit s =>
      intro _ c acc k fin n hn
      obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by simp [DecoSel.size] at hn; omega⟩
      rw [Function.iterate_succ_apply]
      have e : termDropStep C (false, (DecoSel.lit s).tokens, c, acc, k, fin) =
          (true, (DecoSel.lit s).tokens, c, acc, k, [litTok (s.drop c)]) := by
        simp [termDropStep, DecoSel.tokens, IsCatTok, leafDrop, litTok]
      rw [e, iterate_doneT _ (termDropStep_done C) n _ rfl]
      exact ⟨rfl, by simp [termDropOut, DecoSel.drop, litTok]⟩
  | ref i g b =>
      intro _ c acc k fin n hn
      obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by simp [DecoSel.size] at hn; omega⟩
      rw [Function.iterate_succ_apply]
      have e : termDropStep C (false, (DecoSel.ref i g b).tokens, c, acc, k, fin) =
          (true, (DecoSel.ref i g b).tokens, c, acc, k, (DecoSel.refDrop C.1 D i g b c).tokens) := by
        simp [termDropStep, DecoSel.tokens, IsCatTok, leafDrop, refDropProgram_run D C hC]
      rw [e, iterate_doneT _ (termDropStep_done C) n _ rfl]
      exact ⟨rfl, by simp [termDropOut, DecoSel.drop]⟩
  | dupRef t i g b => intro h; exact h.elim
  | cat x y ihx ihy =>
      intro hd c acc k fin n hn
      obtain ⟨hdx, hdy⟩ := hd
      obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by simp [DecoSel.size] at hn; omega⟩
      simp only [DecoSel.size] at hn
      rw [Function.iterate_succ_apply]
      have hlx : termLen C.2.1 x.tokens = DecoSel.len C.1 x := by
        rw [hlen, termLen_tokens]
      by_cases hc : DecoSel.len C.1 x ≤ c
      · have e : termDropStep C (false, (DecoSel.cat x y).tokens, c, acc, k, fin) =
            (false, y.tokens, c - DecoSel.len C.1 x, acc, k, fin) := by
          simp only [termDropStep, Bool.false_eq_true, ↓reduceIte, isCatTok_cat, leftToks_cat, rightToks_cat, hlx, hc]
        rw [e]
        obtain ⟨h1, h2⟩ := ihy hdy (c - DecoSel.len C.1 x) acc k fin n (by omega)
        refine ⟨h1, ?_⟩
        rw [h2]
        simp [DecoSel.drop, hc]
      · have e : termDropStep C (false, (DecoSel.cat x y).tokens, c, acc, k, fin) =
            (false, x.tokens, c, y.tokens ++ catTok :: acc, k, fin) := by
          simp only [termDropStep, Bool.false_eq_true, ↓reduceIte, isCatTok_cat, leftToks_cat, rightToks_cat, hlx, hc]
        rw [e]
        obtain ⟨h1, h2⟩ := ihx hdx c (y.tokens ++ catTok :: acc) k fin n (by omega)
        refine ⟨h1, ?_⟩
        rw [h2]
        simp [DecoSel.drop, hc]

end SymPlGH.Evaluation.Odd.Record.EvenProg
