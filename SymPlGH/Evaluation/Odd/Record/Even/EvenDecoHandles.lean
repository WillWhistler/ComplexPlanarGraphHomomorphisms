module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenDecoSel
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalReadCaps

/-!
# The handles of the word nodes over the decorated word program

Lemma 14.37.

The word program of the compressed expression is the erasure of a decorated word program `P`
(`eraseDecorated`): a decoration node of `P` becomes a concatenation of its child with the empty word, so a handle
reading the erased program node by node meets no structure below it. The handles here read `P` itself:

* `readCupD`, `readCapD`: the read cup and read cap of the port word at a node of `P`, node by node, a
  decoration passed through (its port word is that of its child), the identities beside the split read by a
  given identity handle;
* `idRefD`, `idSelD`: the identity of a selected word over `P` (`decoAlg`), read along the term and the nodes of its
  references, a concatenation of the program giving the tensor step, a decoration composed into the
  accumulated member, a letter read as one leaf.

The specifications are those of the handles: `readCupD_spec` (`ReadCupRep`), `readCapD_spec`
(`ReadCapRep`), `idRep_idSelD` (`IdRep` at every word); the identity handle needs the leaves only at their output
words on line letters (`idRep_idSelD_out`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.NativeOwner
open SymPlGH.Record.Direct (DecoProgram DecoNode DecoLetter DecoWord Letter Word WordProgram OExpr Forced
  readCup readCap dualLetter portWordAt cupRep capRep eraseDecorated)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

/-! ## The port words of the erased program -/

section Words

variable (P : DecoProgram)

/-- The port word of the erased program at a node is the letters of the decorated word read in the opposite
orientation flag. -/
theorem pw_erase (i : ℕ) (b : Bool) : pw (eraseDecorated P) i b = (decoWordAt P i (!b)).map Prod.fst := by
  have e := SymPlGH.Record.Direct.word_eraseDecorated P i
  cases b
  · simp [pw, portWordAt, decoWordAt, ← e]
  · simp [pw, portWordAt, decoWordAt, ← e, WordNode.dualWord, List.map_reverse, List.map_map, Function.comp_def,
      DecoLetter.dual]

variable {P}

/-- The word of an erased concatenation node with both children earlier is the concatenation of
    their words: right then left for `b = true`, left then right for `b = false`. -/
theorem pwE_cat {i l r : ℕ} (hn : P.node i = .cat l r) (hl : l < i) (hr : r < i) (b : Bool) :
    pw (eraseDecorated P) i b = if b then pw (eraseDecorated P) r true ++ pw (eraseDecorated P) l true
      else pw (eraseDecorated P) l false ++ pw (eraseDecorated P) r false := by
  simp only [pw_erase, decoWordAt_cat hn hl hr]
  cases b <;> simp

/-- The word of an erased concatenation node with only the left child earlier is the word of the left child. -/
theorem pwE_left {i l r : ℕ} (hn : P.node i = .cat l r) (hl : l < i) (hr : ¬ r < i) (b : Bool) :
    pw (eraseDecorated P) i b = pw (eraseDecorated P) l b := by
  simp only [pw_erase, decoWordAt_cat_left hn hl hr]

/-- The word of an erased concatenation node with only the right child earlier is the word of the right child. -/
theorem pwE_right {i l r : ℕ} (hn : P.node i = .cat l r) (hl : ¬ l < i) (hr : r < i) (b : Bool) :
    pw (eraseDecorated P) i b = pw (eraseDecorated P) r b := by
  simp only [pw_erase, decoWordAt_cat_right hn hl hr]

/-- The word of an erased dual node is the word of its child with the orientation reversed. -/
theorem pwE_dual {i j : ℕ} (hn : P.node i = .dual j) (hj : j < i) (b : Bool) :
    pw (eraseDecorated P) i b = pw (eraseDecorated P) j (!b) := by
  simp only [pw_erase, decoWordAt_dual hn hj]

/-- Erasing a decoration node gives the word of its child. -/
theorem pwE_deco {i h j : ℕ} (hn : P.node i = .deco h j) (hj : j < i) (b : Bool) :
    pw (eraseDecorated P) i b = pw (eraseDecorated P) j b := by
  simp only [pw_erase]
  rw [decoWordAt_of_read hn, decoWordAt_of_read (n := P.node j) rfl]
  rw [← DecoProgram.word_read P j (P.node j) rfl]
  cases b
  · simp [DecoNode.read, hj, List.map_map, Function.comp_def, DecoLetter.decorate]
  · simp [DecoNode.read, hj, List.map_reverse, List.map_map, Function.comp_def, DecoLetter.decorate,
      DecoLetter.dual]

end Words

/-! ## The read cups and read caps -/

section Handles

variable (lo : Letter → Fin R.letters) (letterCup : ∀ a : Letter, OExpr R.signature [] [lo a, lo (dualLetter a)])
  (letterCap : ∀ a : Letter, OExpr R.signature [lo (dualLetter a), lo a] [])
  (hF : ∀ a, Forced R laws (letterCap a)) (P : DecoProgram) (A : SelAlg R) (T : EvenTables M hsize Λ val)
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool)
  (leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry)
  (letterH : Letter → R.Perms → A.Sel → Fin M.blocks → T.Entry)
  (idF : R.Perms → A.Sel → Fin M.blocks → T.Entry)

/-- **The read cup of the port word at a node of the decorated program**, node by node (Lemmas 14.23 and 14.37):
at a concatenation the split step, at a dual the child in the other orientation, at a decoration its child,
otherwise letter by letter. -/
def readCupD (i : ℕ) (b : Bool) (h : R.Perms) (τ : A.Sel) (col : Fin M.blocks) : T.Entry :=
  match P.node i with
  | .cat l r =>
      if _hl : l < i then
        if _hr : r < i then
          if b then
            readCupStep A T (pw (eraseDecorated P) r true).length (pw (eraseDecorated P) l true).length
              (fun h' τ' c' => readCupD r true h' τ' c') (fun h' τ' c' => readCupD l true h' τ' c') idF idF h τ col
          else
            readCupStep A T (pw (eraseDecorated P) l false).length (pw (eraseDecorated P) r false).length
              (fun h' τ' c' => readCupD l false h' τ' c') (fun h' τ' c' => readCupD r false h' τ' c') idF idF h τ col
        else readCupD l b h τ col
      else if _hr : r < i then readCupD r b h τ col
      else readCupL lo letterCup A T couponOut carries leaf letterH (pw (eraseDecorated P) i b) h τ col
  | .dual j =>
      if _hj : j < i then readCupD j (!b) h τ col
      else readCupL lo letterCup A T couponOut carries leaf letterH (pw (eraseDecorated P) i b) h τ col
  | .deco _ j =>
      if _hj : j < i then readCupD j b h τ col
      else readCupL lo letterCup A T couponOut carries leaf letterH (pw (eraseDecorated P) i b) h τ col
  | _ => readCupL lo letterCup A T couponOut carries leaf letterH (pw (eraseDecorated P) i b) h τ col
termination_by i
decreasing_by all_goals assumption

end Handles

section HandleSpecs

variable {lo : Letter → Fin R.letters} {letterCup : ∀ a : Letter, OExpr R.signature [] [lo a, lo (dualLetter a)]}
  {letterCap : ∀ a : Letter, OExpr R.signature [lo (dualLetter a), lo a] []}
  {hF : ∀ a, Forced R laws (letterCap a)} {P : DecoProgram} {A : SelAlg R} {T : EvenTables M hsize Λ val}
  {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}
  {carries : Fin R.signature.coupons → Bool}
  {leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry}
  {letterH : Letter → R.Perms → A.Sel → Fin M.blocks → T.Entry}
  {idF : R.Perms → A.Sel → Fin M.blocks → T.Entry}

end HandleSpecs

/-! ## The identity of a selected word over the decorated program -/

section Identity

variable (P : DecoProgram) (D : DecoReading R) (T : EvenTables M hsize Λ val)
  (leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry)

/-- **The identity of the selected word of a node** under an accumulated member, node by node (for Lemma 12.4): a
concatenation by the tensor step, a dual in the other orientation, a decoration composed into the accumulated
member, otherwise one leaf. -/
def idRefD (j : ℕ) (g : R.Perms) (b : Bool) (h : R.Perms) (col : Fin M.blocks) : T.Entry :=
  match P.node j with
  | .cat l r =>
      if _hl : l < j then
        if _hr : r < j then
          if b then T.tensE (fun c₁ => idRefD l g true (1 * h) c₁) (idRefD r g true h col)
          else T.tensE (fun c₁ => idRefD r g false (1 * h) c₁) (idRefD l g false h col)
        else idRefD l g b h col
      else if _hr : r < j then idRefD r g b h col
      else leaf (Expr.id (SelWord.letters (DecoSel.den P D (.ref j g b)))) (1 : R.Perms) h
        (DecoSel.den P D (.ref j g b)) col
  | .dual i =>
      if _hi : i < j then idRefD i g (!b) h col
      else leaf (Expr.id (SelWord.letters (DecoSel.den P D (.ref j g b)))) (1 : R.Perms) h
        (DecoSel.den P D (.ref j g b)) col
  | .deco k i =>
      if _hi : i < j then idRefD i (g * D.decoVal k) b h col
      else leaf (Expr.id (SelWord.letters (DecoSel.den P D (.ref j g b)))) (1 : R.Perms) h
        (DecoSel.den P D (.ref j g b)) col
  | _ => leaf (Expr.id (SelWord.letters (DecoSel.den P D (.ref j g b)))) (1 : R.Perms) h
      (DecoSel.den P D (.ref j g b)) col
termination_by j
decreasing_by all_goals assumption

/-- **The identity of a selected word over the decorated program**, along its term: an explicit word as one leaf, a
reference by `idRefD`, a concatenation by the tensor step, the slots of the duplications of COPY as one leaf. -/
def idSelD : DecoSel R R.Perms → R.Perms → Fin M.blocks → T.Entry
  | .lit s, h, col => leaf (Expr.id (SelWord.letters s)) (1 : R.Perms) h s col
  | .ref j g b, h, col => idRefD P D T leaf j g b h col
  | .cat x y, h, col => T.tensE (fun c₁ => idSelD x (1 * h) c₁) (idSelD y h col)
  | .dupRef t j g b, h, col => leaf (Expr.id (SelWord.letters (DecoSel.den P D (.dupRef t j g b)))) (1 : R.Perms) h
      (DecoSel.den P D (.dupRef t j g b)) col

variable {P D T leaf}

/-- The step of the identity of a concatenation of two selected words. -/
theorem idSelD_cat_step (W : WordLines M) {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}
    (hbank : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e)
      (h : R.Perms) (su sv : SelWord R) (eu : su.letters = u) (ev : sv.letters = v) (c : Fin M.blocks),
      R.ConsistentNode laws e ℓ → KeepsSel laws couponOut e → LineExpr M e →
      sv = outSel couponOut e ℓ (SelWord.move h su) → InLines T.rep (W.fullRowOf hsize e ℓ h su sv eu ev c))
    (s₁ s₂ : SelWord R) (x : R.Perms → Fin M.blocks → T.Entry) (y : R.Perms → Fin M.blocks → T.Entry)
    (hx : ∀ h (eu : s₁.letters = s₁.letters) (ev : (SelWord.move h s₁).letters = s₁.letters) c,
      (∀ a ∈ s₁.letters, M.isLine a) →
      T.Represents (x h c) (W.fullRowOf hsize (Expr.id s₁.letters) (1 : R.Perms) h s₁ (SelWord.move h s₁) eu ev c))
    (hy : ∀ h (eu : s₂.letters = s₂.letters) (ev : (SelWord.move h s₂).letters = s₂.letters) c,
      (∀ a ∈ s₂.letters, M.isLine a) →
      T.Represents (y h c) (W.fullRowOf hsize (Expr.id s₂.letters) (1 : R.Perms) h s₂ (SelWord.move h s₂) eu ev c))
    (h : R.Perms) (w : List (Fin R.letters)) (eu : (s₁ ++ s₂).letters = w)
    (ev : (SelWord.move h (s₁ ++ s₂)).letters = w) (c : Fin M.blocks) (hlines : ∀ a ∈ w, M.isLine a) :
    T.Represents (T.tensE (fun c₁ => x (1 * h) c₁) (y h c))
      (W.fullRowOf hsize (Expr.id w) (1 : R.Perms) h (s₁ ++ s₂) (SelWord.move h (s₁ ++ s₂)) eu ev c) := by
  have hw : w = s₁.letters ++ s₂.letters := by rw [← eu]; simp [SelWord.letters]
  have l₁ : s₁.letters.length = s₁.length := by simp [SelWord.letters]
  refine tensE_id_step W hbank hw hlines h (s₁ ++ s₂) eu ev c _ _ (fun c₁ e₁ ev₁ => ?_) (fun e₂ ev₂ => ?_)
  · have ht : (s₁ ++ s₂).take s₁.letters.length = s₁ := by rw [l₁, List.take_left' rfl]
    have lx : ∀ a ∈ s₁.letters, M.isLine a := fun a ha => hlines a (by rw [hw]; exact List.mem_append_left _ ha)
    revert e₁ ev₁
    rw [ht]
    intro e₁ ev₁
    exact hx (1 * h) e₁ ev₁ c₁ lx
  · have ht : (s₁ ++ s₂).drop s₁.letters.length = s₂ := by rw [l₁, List.drop_left' rfl]
    have ly : ∀ a ∈ s₂.letters, M.isLine a := fun a ha => hlines a (by rw [hw]; exact List.mem_append_right _ ha)
    revert e₂ ev₂
    rw [ht]
    intro e₂ ev₂
    exact hy h e₂ ev₂ c ly

/-- **The identity of a node read node by node represents its full row**, when the leaves represent their full rows
at their output words on line letters. -/
theorem idRefD_rep_out (W : WordLines M) {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}
    {carries : Fin R.signature.coupons → Bool}
    (hbank : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e)
      (h : R.Perms) (su sv : SelWord R) (eu : su.letters = u) (ev : sv.letters = v) (c : Fin M.blocks),
      R.ConsistentNode laws e ℓ → KeepsSel laws couponOut e → LineExpr M e →
      sv = outSel couponOut e ℓ (SelWord.move h su) → InLines T.rep (W.fullRowOf hsize e ℓ h su sv eu ev c))
    (hleaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e)
      (h : R.Perms) (su sv : SelWord R) (eu : su.letters = u) (ev : sv.letters = v) (c : Fin M.blocks),
      e.IsLeaf carries → R.ConsistentNode laws e ℓ → LineExpr M e → sv = outSel couponOut e ℓ (SelWord.move h su) →
      T.Represents (leaf e ℓ h su c) (W.fullRowOf hsize e ℓ h su sv eu ev c)) :
    ∀ (j : ℕ) (g : R.Perms) (b : Bool) (h : R.Perms) (w : List (Fin R.letters))
      (eu : (DecoSel.den P D (.ref j g b)).letters = w)
      (ev : (SelWord.move h (DecoSel.den P D (.ref j g b))).letters = w) (c : Fin M.blocks),
      (∀ a ∈ w, M.isLine a) →
      T.Represents (idRefD P D T leaf j g b h c)
        (W.fullRowOf hsize (Expr.id w) (1 : R.Perms) h (DecoSel.den P D (.ref j g b))
          (SelWord.move h (DecoSel.den P D (.ref j g b))) eu ev c) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j IH =>
  intro g b h w eu ev c hlines
  -- a reference with the same selected word as the node
  have same : ∀ (i : ℕ) (g' : R.Perms) (b' : Bool), i < j →
      DecoSel.den P D (.ref j g b) = DecoSel.den P D (.ref i g' b') →
      T.Represents (idRefD P D T leaf i g' b' h c)
        (W.fullRowOf hsize (Expr.id w) (1 : R.Perms) h (DecoSel.den P D (.ref j g b))
          (SelWord.move h (DecoSel.den P D (.ref j g b))) eu ev c) := by
    intro i g' b' hi he
    revert eu ev
    rw [he]
    intro eu ev
    exact IH i hi g' b' h w eu ev c hlines
  -- the tensor step at a concatenation of two earlier nodes
  have step : ∀ (x : ℕ) (bx : Bool) (y : ℕ) (b_y : Bool), x < j → y < j →
      DecoSel.den P D (.ref j g b) = DecoSel.den P D (.ref x g bx) ++ DecoSel.den P D (.ref y g b_y) →
      T.Represents (T.tensE (fun c₁ => idRefD P D T leaf x g bx (1 * h) c₁) (idRefD P D T leaf y g b_y h c))
        (W.fullRowOf hsize (Expr.id w) (1 : R.Perms) h (DecoSel.den P D (.ref j g b))
          (SelWord.move h (DecoSel.den P D (.ref j g b))) eu ev c) := by
    intro x bx y b_y hx hy he
    clear same
    revert eu ev
    rw [he]
    intro eu ev
    exact idSelD_cat_step W hbank _ _ _ _ (fun h' e₁ ev₁ c₁ lx => IH x hx g bx h' _ e₁ ev₁ c₁ lx)
      (fun h' e₂ ev₂ c₂ ly => IH y hy g b_y h' _ e₂ ev₂ c₂ ly) h w eu ev c hlines
  have whole : T.Represents (leaf (Expr.id (SelWord.letters (DecoSel.den P D (.ref j g b)))) (1 : R.Perms) h
      (DecoSel.den P D (.ref j g b)) c)
      (W.fullRowOf hsize (Expr.id w) (1 : R.Perms) h (DecoSel.den P D (.ref j g b))
        (SelWord.move h (DecoSel.den P D (.ref j g b))) eu ev c) := by
    subst eu
    exact hleaf _ _ h _ _ rfl ev c trivial rfl hlines rfl
  rw [idRefD]
  generalize hn : P.node j = nd
  cases nd with
  | cat l r =>
      by_cases hl : l < j
      · by_cases hr : r < j
        · simp only [hl, hr, ↓reduceDIte]
          have W0 := decoWordAt_cat hn hl hr b
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte] at W0 ⊢
            exact step r false l false hr hl (by simp [DecoSel.den_ref, W0])
          · simp only [↓reduceIte] at W0 ⊢
            exact step l true r true hl hr (by simp [DecoSel.den_ref, W0])
        · simp only [hl, hr, ↓reduceDIte]
          exact same l g b hl (by simp [DecoSel.den_ref, decoWordAt_cat_left hn hl hr])
      · by_cases hr : r < j
        · simp only [hl, hr, ↓reduceDIte]
          exact same r g b hr (by simp [DecoSel.den_ref, decoWordAt_cat_right hn hl hr])
        · simp only [hl, hr, ↓reduceDIte]
          exact whole
  | dual i =>
      by_cases hi : i < j
      · simp only [hi, ↓reduceDIte]
        exact same i g (!b) hi (by simp [DecoSel.den_ref, decoWordAt_dual hn hi])
      · simp only [hi, ↓reduceDIte]
        exact whole
  | deco k i =>
      by_cases hi : i < j
      · simp only [hi, ↓reduceDIte]
        exact same i (g * D.decoVal k) b hi (by rw [DecoSel.den_ref, DecoSel.den_ref, map_decoWordAt_deco D hn hi])
      · simp only [hi, ↓reduceDIte]
        exact whole
  | empty => exact whole
  | letter p => exact whole

/-- **The identity of a selected word over the decorated program represents its full row**, when the leaves
represent their full rows at their output words on line letters. -/
theorem idSelD_rep_out (W : WordLines M) {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}
    {carries : Fin R.signature.coupons → Bool}
    (hbank : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e)
      (h : R.Perms) (su sv : SelWord R) (eu : su.letters = u) (ev : sv.letters = v) (c : Fin M.blocks),
      R.ConsistentNode laws e ℓ → KeepsSel laws couponOut e → LineExpr M e →
      sv = outSel couponOut e ℓ (SelWord.move h su) → InLines T.rep (W.fullRowOf hsize e ℓ h su sv eu ev c))
    (hleaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e)
      (h : R.Perms) (su sv : SelWord R) (eu : su.letters = u) (ev : sv.letters = v) (c : Fin M.blocks),
      e.IsLeaf carries → R.ConsistentNode laws e ℓ → LineExpr M e → sv = outSel couponOut e ℓ (SelWord.move h su) →
      T.Represents (leaf e ℓ h su c) (W.fullRowOf hsize e ℓ h su sv eu ev c)) :
    ∀ (σ : DecoSel R R.Perms) (h : R.Perms) (w : List (Fin R.letters)) (eu : (DecoSel.den P D σ).letters = w)
      (ev : (SelWord.move h (DecoSel.den P D σ)).letters = w) (c : Fin M.blocks), (∀ a ∈ w, M.isLine a) →
      T.Represents (idSelD P D T leaf σ h c)
        (W.fullRowOf hsize (Expr.id w) (1 : R.Perms) h (DecoSel.den P D σ) (SelWord.move h (DecoSel.den P D σ)) eu ev c)
  | .lit s, h, w, eu, ev, c, hlines => by
      subst eu
      exact hleaf _ _ h _ _ rfl ev c trivial rfl hlines rfl
  | .ref j g b, h, w, eu, ev, c, hlines => idRefD_rep_out W hbank hleaf j g b h w eu ev c hlines
  | .dupRef t j g b, h, w, eu, ev, c, hlines => by
      subst eu
      exact hleaf _ _ h _ _ rfl ev c trivial rfl hlines rfl
  | .cat x y, h, w, eu, ev, c, hlines =>
      idSelD_cat_step W hbank _ _ _ _ (fun h' e₁ ev₁ c₁ lx => idSelD_rep_out W hbank hleaf x h' _ e₁ ev₁ c₁ lx)
        (fun h' e₂ ev₂ c₂ ly => idSelD_rep_out W hbank hleaf y h' _ e₂ ev₂ c₂ ly) h w eu ev c hlines

/-- **The identity handle along selected words is an identity handle at every word** (`IdRep`), when the leaves
represent their full rows at their output words on line letters. -/
theorem idRep_idSelD_out (W : WordLines M) {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}
    {carries : Fin R.signature.coupons → Bool}
    (hbank : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e)
      (h : R.Perms) (su sv : SelWord R) (eu : su.letters = u) (ev : sv.letters = v) (c : Fin M.blocks),
      R.ConsistentNode laws e ℓ → KeepsSel laws couponOut e → LineExpr M e →
      sv = outSel couponOut e ℓ (SelWord.move h su) → InLines T.rep (W.fullRowOf hsize e ℓ h su sv eu ev c))
    (hleaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e)
      (h : R.Perms) (su sv : SelWord R) (eu : su.letters = u) (ev : sv.letters = v) (c : Fin M.blocks),
      e.IsLeaf carries → R.ConsistentNode laws e ℓ → LineExpr M e → sv = outSel couponOut e ℓ (SelWord.move h su) →
      T.Represents (leaf e ℓ h su c) (W.fullRowOf hsize e ℓ h su sv eu ev c))
    (w : List (Fin R.letters)) :
    IdRep (decoAlg P D) T (fun h σ c => idSelD P D T leaf σ h c) W w := by
  intro hlines g h h' hc hh σ su hσ eu sv ev c hsv
  have hg : g = 1 := hc
  subst hg hσ hsv hh
  exact idSelD_rep_out W hbank hleaf σ _ w eu ev c hlines

end Identity

end SymPlGH.Evaluation.Odd.Record
