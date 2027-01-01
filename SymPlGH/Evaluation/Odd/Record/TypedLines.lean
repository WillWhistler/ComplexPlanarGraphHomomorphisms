module

public import SymPlGH.Evaluation.Odd.Record.LineCoefficients

/-!
# Selected words of typed letters and their lines

Section 14, in its labelled frame.

A selected word of an untyped alphabet (`TSel`) is a list of untyped letters with a reader slot each; at a left lift
it is the selected word of the datum of its typed word, every letter at its own lift (`LiftedLetters.selWord`). A
stored list `α_h A_t` moves the slot of each letter by `h` on the sort of its typed letter at the lift it arrives
at (`LiftedLetters.moveSel`), and two moves compose in `G ⋊ H` when the lifts act on the sorts as they act on the
slot permutations (`LiftedLetters.ActsOnSorts`, `LiftedLetters.moveSel_moveSel`).

The lines of a selected word at a lift are those of its selected word of the datum, read in the coordinates of the
untyped word (`WordLines.castLineL`), and the coefficient of a line is the coefficient of the datum line
(`WordLines.coefOfL`): the expansions of selected vectors in lines are those of the datum (`expand_coefOfL`,
`coefOfL_expansion`, `coefOfL_off`). At the trivial lifts these are the selected words, moves, lines and coefficients
of the datum (`RecordDatum.selWord_trivial`, `RecordDatum.moveSel_trivial`, `WordLines.castLineL_trivial`,
`WordLines.coefOfL_trivial`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H]

/-- **A selected word of an untyped alphabet**: untyped letters with a reader slot each. -/
abbrev TSel (readers : Fin n → ℕ) := List (Σ a : Fin n, Fin (readers a))

/-- The untyped letters of a selected word. -/
abbrev TSel.letters {readers : Fin n → ℕ} (tw : TSel readers) : List (Fin n) := tw.map Sigma.fst

/-- The positions of a selected word of an untyped alphabet. -/
def TSel.pos {readers : Fin n → ℕ} (tw : TSel readers) (k : ℕ) : ℕ := (tw[k]?.map fun s => s.2.val).getD 0

namespace LiftedLetters

open RecordDatum

variable (T : LiftedLetters R n H) (readers : Fin n → ℕ) (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)

/-- **The selected word of the datum of a selected word at a left lift**: every letter at its own lift. -/
def selWord : TSel readers → H → SelWord R
  | [], _ => []
  | ⟨a, i⟩ :: rest, l => ⟨T.lo l a, finCongr (hreaders l a).symm i⟩ :: selWord rest (T.σ a * l)

/-- The letters of the selected word of a typed selection are the typed word. -/
theorem letters_selWord : ∀ (tw : TSel readers) (l : H) {u : List (Fin n)}, tw.letters = u →
    (T.selWord readers hreaders tw l).letters = T.word u l
  | [], _, _, e => by subst e; rfl
  | ⟨a, i⟩ :: rest, l, _, e => by
      subst e
      change T.lo l a :: (T.selWord readers hreaders rest (T.σ a * l)).letters =
        T.lo l a :: T.word (TSel.letters rest) (T.σ a * l)
      rw [letters_selWord rest (T.σ a * l) rfl]

/-- The positions of the selected word of a typed selection are its positions. -/
theorem posOf_selWord : ∀ (tw : TSel readers) (l : H), R.posOf (T.selWord readers hreaders tw l) = tw.pos
  | [], _ => by funext k; simp [RecordDatum.posOf, TSel.pos, selWord]
  | ⟨a, i⟩ :: rest, l => by
      funext k
      cases k with
      | zero => simp [RecordDatum.posOf, TSel.pos, selWord]
      | succ k =>
          have := congrFun (posOf_selWord rest (T.σ a * l)) k
          simpa [RecordDatum.posOf, TSel.pos, selWord] using this

/-- **A selected word moved by a slot permutation at a lift** (Lemma 13.27): the slot of each letter moved
by `h` on the sort of its typed letter at its own lift. -/
def moveSel (h : R.Perms) : H → TSel readers → TSel readers
  | _, [] => []
  | l, ⟨a, i⟩ :: rest =>
      ⟨a, finCongr (hreaders l a) (R.readerAct h (T.lo l a) (finCongr (hreaders l a).symm i))⟩ ::
        moveSel h (T.σ a * l) rest

/-- Moving a typed selection keeps its letters. -/
theorem letters_moveSel (h : R.Perms) : ∀ (l : H) (tw : TSel readers),
    (T.moveSel readers hreaders h l tw).letters = tw.letters
  | _, [] => rfl
  | l, ⟨a, i⟩ :: rest => by
      change a :: TSel.letters (T.moveSel readers hreaders h (T.σ a * l) rest) = a :: TSel.letters rest
      rw [letters_moveSel h (T.σ a * l) rest]

/-- At one lift the move of a selected word is the move of the datum. -/
theorem selWord_moveSel (h : R.Perms) : ∀ (l : H) (tw : TSel readers),
    T.selWord readers hreaders (T.moveSel readers hreaders h l tw) l = SelWord.move h (T.selWord readers hreaders tw l)
  | _, [] => rfl
  | l, ⟨a, i⟩ :: rest => by
      change ⟨T.lo l a, finCongr (hreaders l a).symm (finCongr (hreaders l a)
          (R.readerAct h (T.lo l a) (finCongr (hreaders l a).symm i)))⟩ ::
          T.selWord readers hreaders (T.moveSel readers hreaders h (T.σ a * l) rest) (T.σ a * l) =
        ⟨T.lo l a, R.readerAct h (T.lo l a) (finCongr (hreaders l a).symm i)⟩ ::
          SelWord.move h (T.selWord readers hreaders rest (T.σ a * l))
      rw [selWord_moveSel h (T.σ a * l) rest]
      rfl

/-- Moving a typed selection moves its positions. -/
theorem pos_moveSel (h : R.Perms) (l : H) (tw : TSel readers) {u : List (Fin n)} (e : tw.letters = u) :
    (T.moveSel readers hreaders h l tw).pos = R.movePos h (T.word u l) tw.pos := by
  rw [← T.posOf_selWord readers hreaders, T.selWord_moveSel, posOf_move, T.posOf_selWord readers hreaders,
    T.letters_selWord readers hreaders tw l e]

/-- **The lifts act on the sorts as on the slot permutations** (Section 14): `h` on the sort of a typed letter at
the lift `b` is `act (d⁻¹ b) h` on its sort at the lift `d`. -/
def ActsOnSorts (act : H → R.Perms → R.Perms) : Prop :=
  ∀ (b d : H) (h : R.Perms) (a : Fin n) (i : Fin (readers a)),
    (R.readerAct h (T.lo b a) (finCongr (hreaders b a).symm i)).val =
      (R.readerAct (act (d⁻¹ * b) h) (T.lo d a) (finCongr (hreaders d a).symm i)).val

/-- **Moves at two lifts compose in `G ⋊ H`**: moving by `h` at `b` and then by `h'` at `d` is moving by
`h' · act (d⁻¹ b) h` at `d`. -/
theorem moveSel_moveSel {act : H → R.Perms → R.Perms} (hS : T.ActsOnSorts readers hreaders act) (h' h : R.Perms)
    (t : H) : ∀ (tw : TSel readers) (b d : H), d⁻¹ * b = t →
      T.moveSel readers hreaders h' d (T.moveSel readers hreaders h b tw) =
        T.moveSel readers hreaders (h' * act t h) d tw
  | [], _, _, _ => rfl
  | ⟨a, i⟩ :: rest, b, d, hbd => by
      have ih := moveSel_moveSel hS h' h t rest (T.σ a * b) (T.σ a * d)
        (by rw [_root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left, hbd])
      have hx : finCongr (hreaders d a).symm (finCongr (hreaders b a)
          (R.readerAct h (T.lo b a) (finCongr (hreaders b a).symm i))) =
          R.readerAct (act t h) (T.lo d a) (finCongr (hreaders d a).symm i) := by
        apply Fin.ext
        rw [← hbd]
        simp only [finCongr_apply, Fin.val_cast]
        exact hS b d h a i
      change (⟨a, finCongr (hreaders d a) (R.readerAct h' (T.lo d a) (finCongr (hreaders d a).symm
          (finCongr (hreaders b a) (R.readerAct h (T.lo b a) (finCongr (hreaders b a).symm i)))))⟩ :
            Σ a, Fin (readers a)) ::
          T.moveSel readers hreaders h' (T.σ a * d) (T.moveSel readers hreaders h (T.σ a * b) rest) =
        ⟨a, finCongr (hreaders d a) (R.readerAct (h' * act t h) (T.lo d a) (finCongr (hreaders d a).symm i))⟩ ::
          T.moveSel readers hreaders (h' * act t h) (T.σ a * d) rest
      rw [hx, ih, RecordDatum.readerAct_mul]

/-- **The selected word of a concatenation** at a lift is the concatenation of the selected words, the second at
the lift after the first. -/
theorem selWord_append : ∀ (tw₁ tw₂ : TSel readers) (l l' : H), l' = wordPerm T.σ (TSel.letters tw₁) * l →
    T.selWord readers hreaders (tw₁ ++ tw₂) l = T.selWord readers hreaders tw₁ l ++ T.selWord readers hreaders tw₂ l'
  | [], tw₂, l, l', hl => by
      have h : l' = l := by simpa using hl
      subst h
      rfl
  | ⟨a, i⟩ :: rest, tw₂, l, l', hl => by
      have hl' : l' = wordPerm T.σ (TSel.letters rest) * (T.σ a * l) := by
        rw [hl]
        change wordPerm T.σ (a :: TSel.letters rest) * l = _
        rw [wordPerm_cons, mul_assoc]
      change ⟨T.lo l a, finCongr (hreaders l a).symm i⟩ :: T.selWord readers hreaders (rest ++ tw₂) (T.σ a * l) =
        ⟨T.lo l a, finCongr (hreaders l a).symm i⟩ :: (T.selWord readers hreaders rest (T.σ a * l) ++
          T.selWord readers hreaders tw₂ l')
      rw [selWord_append rest tw₂ (T.σ a * l) l' hl']

/-- The typed word of a concatenation, the second word at a given lift after the first. -/
theorem word_append' (u₁ u₂ : List (Fin n)) (l l' : H) (hl : l' = wordPerm T.σ u₁ * l) :
    T.word (u₁ ++ u₂) l = T.word u₁ l ++ T.word u₂ l' := by
  subst hl
  exact T.word_append u₁ u₂ l

/-- **The coordinates of the typed word of a concatenation** are those of the two typed words side by side. -/
theorem wordEquiv_symm_append : ∀ (u₁ u₂ : List (Fin n)) (l l' : H) (hl : l' = wordPerm T.σ u₁ * l)
    (idx : WordIdx T.dim (u₁ ++ u₂)),
    appendEquiv R.letterDim (T.word u₁ l) (T.word u₂ l')
        (castIdx (T.word_append' u₁ u₂ l l' hl) ((T.wordEquiv (u₁ ++ u₂) l).symm idx)) =
      ((T.wordEquiv u₁ l).symm (appendEquiv T.dim u₁ u₂ idx).1,
        (T.wordEquiv u₂ l').symm (appendEquiv T.dim u₁ u₂ idx).2)
  | [], u₂, l, l', hl, idx => by
      have h : l' = l := by simpa using hl
      subst h
      rfl
  | a :: u₁, u₂, l, l', hl, (y, idx) => by
      have hl' : l' = wordPerm T.σ u₁ * (T.σ a * l) := by rw [hl, wordPerm_cons, mul_assoc]
      have ih := wordEquiv_symm_append u₁ u₂ (T.σ a * l) l' hl' idx
      change appendEquiv R.letterDim (T.lo l a :: T.word u₁ (T.σ a * l)) (T.word u₂ l')
          (castIdx (congrArg (List.cons (T.lo l a)) (T.word_append' u₁ u₂ (T.σ a * l) l' hl'))
            ((T.letterEquiv l a).symm y, (T.wordEquiv (u₁ ++ u₂) (T.σ a * l)).symm idx)) = _
      rw [castIdx_cons _ (T.word_append' u₁ u₂ (T.σ a * l) l' hl'), appendEquiv_cons_apply, ih,
        appendEquiv_cons_apply]
      rfl

end LiftedLetters

namespace RecordDatum

/-- At the trivial lifts the readers of a typed letter are those of the letter. -/
theorem trivialLetters_readerCount : ∀ (l : Unit) (a : Fin R.letters),
    R.readerCount (R.trivialLetters.lo l a) = R.readerCount a := fun _ _ => rfl

/-- At the trivial lifts the selected word of a selected word is itself. -/
theorem selWord_trivial : ∀ (tw : SelWord R) (l : Unit),
    R.trivialLetters.selWord R.readerCount trivialLetters_readerCount tw l = tw
  | [], _ => rfl
  | ⟨a, i⟩ :: rest, l => by
      change ⟨a, finCongr rfl i⟩ :: R.trivialLetters.selWord R.readerCount trivialLetters_readerCount rest _ =
        ⟨a, i⟩ :: rest
      rw [selWord_trivial rest]
      rfl

/-- At the trivial lifts the move of a selected word is the move of the datum. -/
theorem moveSel_trivial (h : R.Perms) : ∀ (l : Unit) (tw : SelWord R),
    R.trivialLetters.moveSel R.readerCount trivialLetters_readerCount h l tw = SelWord.move h tw
  | _, [] => rfl
  | l, ⟨a, i⟩ :: rest => by
      change ⟨a, finCongr rfl (R.readerAct h a (finCongr rfl i))⟩ ::
          R.trivialLetters.moveSel R.readerCount trivialLetters_readerCount h _ rest = ⟨a, R.readerAct h a i⟩ ::
            SelWord.move h rest
      rw [moveSel_trivial h _ rest]
      rfl

/-- The lifts act trivially on the sorts of the datum at the trivial lifts. -/
theorem actsOnSorts_trivial :
    R.trivialLetters.ActsOnSorts R.readerCount trivialLetters_readerCount (fun _ g => g) := fun _ _ _ _ _ => rfl

/-- At the trivial lifts the coordinates of a typed word are those of the word, along the equality of the words. -/
theorem trivialLetters_wordEquiv_symm : ∀ (u : List (Fin R.letters)) (l : Unit) (x : WordIdx R.letterDim u),
    (R.trivialLetters.wordEquiv u l).symm (x : WordIdx R.trivialLetters.dim u) =
      castIdx (dim := R.letterDim) (trivialLetters_word u l).symm x
  | [], _, _ => rfl
  | a :: u, l, (y, x) => by
      have ih := trivialLetters_wordEquiv_symm u (R.trivialLetters.σ a * l) x
      change ((finCongr rfl).symm y, (R.trivialLetters.wordEquiv u (R.trivialLetters.σ a * l)).symm
          (x : WordIdx R.trivialLetters.dim u)) =
        castIdx (dim := R.letterDim) (congrArg (List.cons a) (trivialLetters_word u (R.trivialLetters.σ a * l)).symm)
          (y, x)
      rw [castIdx_cons _ (trivialLetters_word u (R.trivialLetters.σ a * l)).symm, ih]
      rfl

end RecordDatum

/-! ## The lines of a selected word at a lift -/

namespace WordLines

open RecordDatum

variable {laws : R.Laws} {M : MoritaLines R laws} (W : WordLines M)
  (T : LiftedLetters R n H) (readers : Fin n → ℕ) (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)

/-- **A line of a selected word at a lift**: the line of its selected word of the datum, read in the coordinates of
the untyped word. -/
def castLineL (tw : TSel readers) (l : H) {u : List (Fin n)} (e : tw.letters = u) (b c : Fin M.blocks)
    (j : Fin (M.size b)) (k : Fin (M.size c)) : R.Reg × WordIdx T.dim u → L.K :=
  fun q => W.castLine (T.selWord readers hreaders tw l) (T.letters_selWord readers hreaders tw l e) b c j k
    (q.1, (T.wordEquiv u l).symm q.2)

/-- **The coefficient of a line of a selected word at a lift** in a vector: the coefficient of the datum line in the
vector read in the coordinates of the typed word. -/
def coefOfL (tw : TSel readers) (l : H) {u : List (Fin n)} (e : tw.letters = u) (y : R.Reg × WordIdx T.dim u → L.K)
    (b c : Fin M.blocks) (j : Fin (M.size b)) (k : Fin (M.size c)) : L.K :=
  W.coefOf (T.selWord readers hreaders tw l) (T.letters_selWord readers hreaders tw l e)
    (fun q => y (q.1, T.wordEquiv u l q.2)) b c j k

/-- The lines of a selected word at a lift are selected at its positions. -/
theorem castLineL_sel (tw : TSel readers) (l : H) {u : List (Fin n)} (e : tw.letters = u) (b c : Fin M.blocks)
    (j : Fin (M.size b)) (k : Fin (M.size c)) :
    T.selAtL laws u l tw.pos *ᵥ W.castLineL T readers hreaders tw l e b c j k =
      W.castLineL T readers hreaders tw l e b c j k := by
  have hd : R.selAt laws (T.word u l) (R.posOf (T.selWord readers hreaders tw l)) *ᵥ
      W.castLine (T.selWord readers hreaders tw l) (T.letters_selWord readers hreaders tw l e) b c j k =
      W.castLine (T.selWord readers hreaders tw l) (T.letters_selWord readers hreaders tw l e) b c j k := by
    have h0 := W.line_sel (T.selWord readers hreaders tw l) b c j k
    rw [R.selProj_eq_selAt laws] at h0
    unfold castLine
    rw [selAt_mulVec_cast (T.letters_selWord readers hreaders tw l e)]
    exact congrArg (fun x : (T.selWord readers hreaders tw l).Coords → L.K =>
      fun q : R.Reg × WordIdx R.letterDim (T.word u l) =>
        x (q.1, castIdx (T.letters_selWord readers hreaders tw l e).symm q.2)) h0
  rw [T.posOf_selWord readers hreaders] at hd
  unfold castLineL LiftedLetters.selAtL
  rw [show (Prod.map id ⇑(T.wordEquiv u l).symm : R.Reg × WordIdx T.dim u → _) =
      ⇑((Equiv.refl R.Reg).prodCongr (T.wordEquiv u l).symm) from rfl, Matrix.submatrix_mulVec_equiv]
  funext q
  simp only [Function.comp_apply]
  rw [show ((fun q : R.Reg × WordIdx T.dim u => W.castLine (T.selWord readers hreaders tw l)
      (T.letters_selWord readers hreaders tw l e) b c j k (q.1, (T.wordEquiv u l).symm q.2)) ∘
      ⇑((Equiv.refl R.Reg).prodCongr (T.wordEquiv u l).symm).symm) =
      W.castLine (T.selWord readers hreaders tw l) (T.letters_selWord readers hreaders tw l e) b c j k from by
    funext r; simp]
  rw [hd]
  rfl

/-- **A selected vector at a lift is the combination of the lines with its coefficients.** -/
theorem expand_coefOfL (tw : TSel readers) (l : H) (hl : ∀ s ∈ T.selWord readers hreaders tw l, M.isLine s.1)
    {u : List (Fin n)} (e : tw.letters = u) (y : R.Reg × WordIdx T.dim u → L.K)
    (hy : T.selAtL laws u l tw.pos *ᵥ y = y) :
    y = ∑ b, ∑ c, ∑ j, ∑ k, W.coefOfL T readers hreaders tw l e y b c j k •
      W.castLineL T readers hreaders tw l e b c j k := by
  have hy' : R.selAt laws (T.word u l) (R.posOf (T.selWord readers hreaders tw l)) *ᵥ
      (fun q => y (q.1, T.wordEquiv u l q.2)) = fun q => y (q.1, T.wordEquiv u l q.2) := by
    rw [T.posOf_selWord readers hreaders]
    have h2 := hy
    unfold LiftedLetters.selAtL at h2
    rw [show (Prod.map id ⇑(T.wordEquiv u l).symm : R.Reg × WordIdx T.dim u → _) =
        ⇑((Equiv.refl R.Reg).prodCongr (T.wordEquiv u l).symm) from rfl, Matrix.submatrix_mulVec_equiv] at h2
    funext q
    have h3 := congrFun h2 (q.1, T.wordEquiv u l q.2)
    simpa [Function.comp_def, Prod.map] using h3
  have ex := W.expand_coefOf (T.selWord readers hreaders tw l) hl (T.letters_selWord readers hreaders tw l e) _ hy'
  funext q
  have := congrFun ex (q.1, (T.wordEquiv u l).symm q.2)
  simp only [Equiv.apply_symm_apply] at this
  rw [this]
  simp only [Finset.sum_apply, Pi.smul_apply, castLineL, coefOfL]

/-- **The coefficients of an expansion at a lift** on the pairs of the partial bijection. -/
theorem coefOfL_expansion (tw : TSel readers) (l : H) (hl : ∀ s ∈ T.selWord readers hreaders tw l, M.isLine s.1)
    {u : List (Fin n)} (e : tw.letters = u) (D : (b c : Fin M.blocks) → Fin (M.size b) → Fin (M.size c) → L.K)
    (b c : Fin M.blocks) (hb : M.leftOf (T.selWord readers hreaders tw l) c = some b) (j : Fin (M.size b))
    (k : Fin (M.size c)) :
    W.coefOfL T readers hreaders tw l e (∑ b, ∑ c, ∑ j, ∑ k, D b c j k • W.castLineL T readers hreaders tw l e b c j k)
      b c j k = D b c j k := by
  have h := W.coefOf_expansion (T.selWord readers hreaders tw l) hl (T.letters_selWord readers hreaders tw l e) D b c
    hb j k
  unfold coefOfL
  convert h using 2
  funext q
  simp [castLineL, Finset.sum_apply]

/-- The coefficients of a vector vanish off the partial bijection of the word. -/
theorem coefOf_off (sw : SelWord R) {u : List (Fin R.letters)} (e : sw.letters = u)
    (y : R.Reg × WordIdx R.letterDim u → L.K) (b c : Fin M.blocks) (hb : M.leftOf sw c ≠ some b)
    (j : Fin (M.size b)) (k : Fin (M.size c)) : W.coefOf sw e y b c j k = 0 := by
  have z : W.castLine sw e b c j k = 0 := by
    funext q
    unfold castLine
    rw [W.line_off sw b c j k hb]
    rfl
  unfold coefOf
  rw [z]
  simp [RecordDatum.inner]

/-- The coefficients at a lift vanish off the partial bijection of the word. -/
theorem coefOfL_off (tw : TSel readers) (l : H) {u : List (Fin n)} (e : tw.letters = u)
    (y : R.Reg × WordIdx T.dim u → L.K) (b c : Fin M.blocks)
    (hb : M.leftOf (T.selWord readers hreaders tw l) c ≠ some b) (j : Fin (M.size b)) (k : Fin (M.size c)) :
    W.coefOfL T readers hreaders tw l e y b c j k = 0 :=
  W.coefOf_off _ _ _ b c hb j k

/-- The lines at a lift vanish off the partial bijection of the word. -/
theorem castLineL_off (tw : TSel readers) (l : H) {u : List (Fin n)} (e : tw.letters = u) (b c : Fin M.blocks)
    (hb : M.leftOf (T.selWord readers hreaders tw l) c ≠ some b) (j : Fin (M.size b)) (k : Fin (M.size c)) :
    W.castLineL T readers hreaders tw l e b c j k = 0 := by
  funext q
  unfold castLineL castLine
  rw [W.line_off _ b c j k hb]
  rfl

/-- A line of the datum read along an equality of words is the line read on the equal word. -/
theorem castLine_castIdx (sw : SelWord R) {w w' : List (Fin R.letters)} (h : w = w') (e : sw.letters = w)
    (e' : sw.letters = w') (b c : Fin M.blocks) (j : Fin (M.size b)) (k : Fin (M.size c))
    (q : R.Reg × WordIdx R.letterDim w') :
    W.castLine sw e b c j k (q.1, castIdx h.symm q.2) = W.castLine sw e' b c j k q := by
  subst h
  rfl

/-- The cast lines of equal selected words agree. -/
theorem castLine_congr {s s' : SelWord R} (hs : s = s') {u : List (Fin R.letters)} (e : s.letters = u)
    (e' : s'.letters = u) (b c : Fin M.blocks) (j : Fin (M.size b)) (k : Fin (M.size c)) :
    W.castLine s e b c j k = W.castLine s' e' b c j k := by
  subst hs; rfl

/-- **At the trivial lifts the lines of a selected word are those of the datum.** -/
theorem castLineL_trivial (tw : SelWord R) (l : Unit) {u : List (Fin R.letters)} (e : tw.letters = u)
    (b c : Fin M.blocks) (j : Fin (M.size b)) (k : Fin (M.size c)) :
    W.castLineL R.trivialLetters R.readerCount trivialLetters_readerCount tw l e b c j k = W.castLine tw e b c j k := by
  funext q
  have e₂ : (R.trivialLetters.selWord R.readerCount trivialLetters_readerCount tw l).letters = u := by
    rw [selWord_trivial]; exact e
  have h1 : W.castLineL R.trivialLetters R.readerCount trivialLetters_readerCount tw l e b c j k q =
      W.castLine (R.trivialLetters.selWord R.readerCount trivialLetters_readerCount tw l)
        (R.trivialLetters.letters_selWord R.readerCount trivialLetters_readerCount tw l e) b c j k
        (q.1, castIdx (dim := R.letterDim) (trivialLetters_word u l).symm (q.2 : WordIdx R.letterDim u)) := by
    unfold castLineL
    rw [← trivialLetters_wordEquiv_symm u l (q.2 : WordIdx R.letterDim u)]
  rw [h1, W.castLine_castIdx _ (trivialLetters_word u l) _ e₂]
  exact congrFun (W.castLine_congr (selWord_trivial tw l) e₂ e b c j k) q

/-- **At the trivial lifts the coefficients of a selected word are those of the datum.** -/
theorem coefOfL_trivial (tw : SelWord R) (l : Unit) {u : List (Fin R.letters)} (e : tw.letters = u)
    (y : R.Reg × WordIdx R.letterDim u → L.K) (b c : Fin M.blocks) (j : Fin (M.size b)) (k : Fin (M.size c)) :
    W.coefOfL R.trivialLetters R.readerCount trivialLetters_readerCount tw l e y b c j k = W.coefOf tw e y b c j k := by
  have hn : W.norm (R.trivialLetters.selWord R.readerCount trivialLetters_readerCount tw l) c = W.norm tw c := by
    rw [selWord_trivial]
  have hi : R.inner (W.castLine (R.trivialLetters.selWord R.readerCount trivialLetters_readerCount tw l)
      (R.trivialLetters.letters_selWord R.readerCount trivialLetters_readerCount tw l e) b c j k)
      (fun q : R.Reg × WordIdx R.letterDim (R.trivialLetters.word u l) => y (q.1, R.trivialLetters.wordEquiv u l q.2)) =
      R.inner (W.castLineL R.trivialLetters R.readerCount trivialLetters_readerCount tw l e b c j k) y := by
    unfold RecordDatum.inner castLineL
    exact Fintype.sum_equiv ((Equiv.refl R.Reg).prodCongr (R.trivialLetters.wordEquiv u l)) _ _
      fun q => by simp only [Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id, Equiv.symm_apply_apply]
  unfold coefOfL coefOf
  rw [hn, hi, W.castLineL_trivial]

/-- A relative tensor product over a renumbered passage, read in renumbered coordinates. -/
theorem relTensorP_reindex {Y Y' W : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y'] [Fintype W]
    [DecidableEq W] (P : RefPassage R.Reg Y L.K) (eY : Y' ≃ Y) (v : R.Reg × Y → L.K) (v' : R.Reg × W → L.K)
    (p : R.Reg) (y' : Y') (w : W) :
    relTensorP (R.regAlgebra laws) (P.reindex eY) (fun q => v (q.1, eY q.2)) v' (p, (y', w)) =
      relTensorP (R.regAlgebra laws) P v v' (p, (eY y', w)) := by
  simp only [relTensorP]
  refine Finset.sum_congr rfl fun t _ => ?_
  congr 1
  rw [passRightAct_reindex (R.regAlgebra laws) P (P.reindex eY) eY rfl rfl, Matrix.submatrix_mulVec_equiv]
  simp [Function.comp_def]

/-- A relative tensor product of lines at lifts is the relative tensor product of the datum lines. -/
theorem relTensorP_castLineL (tw₁ tw₂ : TSel readers) (l l' : H) {u₁ u₂ : List (Fin n)} (e₁ : tw₁.letters = u₁)
    (e₂ : tw₂.letters = u₂) (b₁ c₁ : Fin M.blocks) (j₁ : Fin (M.size b₁)) (k₁ : Fin (M.size c₁)) (b₂ c₂ : Fin M.blocks)
    (j₂ : Fin (M.size b₂)) (k₂ : Fin (M.size c₂)) (p : R.Reg) (y : WordIdx T.dim u₁) (w : WordIdx T.dim u₂) :
    relTensorP (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) u₁ l)
        (W.castLineL T readers hreaders tw₁ l e₁ b₁ c₁ j₁ k₁) (W.castLineL T readers hreaders tw₂ l' e₂ b₂ c₂ j₂ k₂)
        (p, (y, w)) =
      relTensorP (R.regAlgebra laws) (wordPassage (R.refPassage laws) (T.word u₁ l))
        (W.castLine (T.selWord readers hreaders tw₁ l) (T.letters_selWord readers hreaders tw₁ l e₁) b₁ c₁ j₁ k₁)
        (W.castLine (T.selWord readers hreaders tw₂ l') (T.letters_selWord readers hreaders tw₂ l' e₂) b₂ c₂ j₂ k₂)
        (p, ((T.wordEquiv u₁ l).symm y, (T.wordEquiv u₂ l').symm w)) := by
  rw [T.wordPassageAt_eq_reindex laws u₁ l]
  have h := relTensorP_reindex (laws := laws) (wordPassage (R.refPassage laws) (T.word u₁ l)) (T.wordEquiv u₁ l).symm
    (W.castLine (T.selWord readers hreaders tw₁ l) (T.letters_selWord readers hreaders tw₁ l e₁) b₁ c₁ j₁ k₁)
    (W.castLineL T readers hreaders tw₂ l' e₂ b₂ c₂ j₂ k₂) p y w
  refine h.trans ?_
  simp only [relTensorP, castLineL]

/-- **The lines of a concatenation at a lift** are the relative tensor products of the lines of the parts, the second
at the lift after the first, at the partner block of the second part. -/
theorem castLineL_append (hsize : ∀ b, 0 < M.size b) (tw₁ tw₂ : TSel readers) (l l' : H)
    (hl : l' = wordPerm T.σ (TSel.letters tw₁) * l) (hl₁ : ∀ s ∈ T.selWord readers hreaders tw₁ l, M.isLine s.1)
    {u₁ u₂ : List (Fin n)} (e₁ : tw₁.letters = u₁) (e₂ : tw₂.letters = u₂) (e : (tw₁ ++ tw₂).letters = u₁ ++ u₂)
    (b c c₁ : Fin M.blocks) (hc : M.leftOf (T.selWord readers hreaders tw₂ l') c = some c₁) (j : Fin (M.size b))
    (k : Fin (M.size c)) (p : R.Reg) (idx : WordIdx T.dim (u₁ ++ u₂)) :
    W.castLineL T readers hreaders (tw₁ ++ tw₂) l e b c j k (p, idx) =
      relTensorP (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) u₁ l)
        (W.castLineL T readers hreaders tw₁ l e₁ b c₁ j ⟨0, hsize c₁⟩)
        (W.castLineL T readers hreaders tw₂ l' e₂ c₁ c ⟨0, hsize c₁⟩ k) (p, appendEquiv T.dim u₁ u₂ idx) := by
  have hl' : l' = wordPerm T.σ u₁ * l := by rw [hl, e₁]
  have hs := T.selWord_append readers hreaders tw₁ tw₂ l l' hl
  have hw := T.word_append' u₁ u₂ l l' hl'
  have e₁' := T.letters_selWord readers hreaders tw₁ l e₁
  have e₂' := T.letters_selWord readers hreaders tw₂ l' e₂
  have ec : (T.selWord readers hreaders tw₁ l ++ T.selWord readers hreaders tw₂ l').letters =
      T.word u₁ l ++ T.word u₂ l' := by rw [SelWord.letters_append, e₁', e₂']
  have e₀ : (T.selWord readers hreaders tw₁ l ++ T.selWord readers hreaders tw₂ l').letters = T.word (u₁ ++ u₂) l := by
    rw [hw]; exact ec
  have step1 : W.castLineL T readers hreaders (tw₁ ++ tw₂) l e b c j k (p, idx) =
      W.castLine (T.selWord readers hreaders tw₁ l ++ T.selWord readers hreaders tw₂ l') ec b c j k
        (p, castIdx hw ((T.wordEquiv (u₁ ++ u₂) l).symm idx)) := by
    unfold castLineL
    rw [W.castLine_congr hs _ e₀]
    have := W.castLine_castIdx (T.selWord readers hreaders tw₁ l ++ T.selWord readers hreaders tw₂ l') hw e₀ ec
      b c j k (p, castIdx hw ((T.wordEquiv (u₁ ++ u₂) l).symm idx))
    rw [castIdx_trans] at this
    exact this
  rw [step1, W.castLine_append hsize _ _ hl₁ e₁' e₂' ec b c c₁ hc j k p, T.wordEquiv_symm_append u₁ u₂ l l' hl' idx]
  rw [W.relTensorP_castLineL T readers hreaders tw₁ tw₂ l l' e₁ e₂]

/-- **Lines at lifts multiply as matrix units** through the relative tensor product. -/
theorem relTensorP_castLinesL (tw₁ tw₂ : TSel readers) (l l' : H) {u₁ u₂ : List (Fin n)} (e₁ : tw₁.letters = u₁)
    (e₂ : tw₂.letters = u₂) (b c₁ c₂ : Fin M.blocks) (j : Fin (M.size b)) (k j₂ m : Fin (M.size c₁))
    (k₂ : Fin (M.size c₂)) :
    relTensorP (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) u₁ l)
        (W.castLineL T readers hreaders tw₁ l e₁ b c₁ j k) (W.castLineL T readers hreaders tw₂ l' e₂ c₁ c₂ j₂ k₂) =
      if k = j₂ then relTensorP (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) u₁ l)
        (W.castLineL T readers hreaders tw₁ l e₁ b c₁ j m) (W.castLineL T readers hreaders tw₂ l' e₂ c₁ c₂ m k₂)
      else 0 := by
  funext ⟨p, y, w⟩
  have hd := W.relTensorP_castLines (T.selWord readers hreaders tw₁ l) (T.selWord readers hreaders tw₂ l')
    (T.letters_selWord readers hreaders tw₁ l e₁) (T.letters_selWord readers hreaders tw₂ l' e₂) b c₁ c₂ j k j₂ m k₂
  rw [W.relTensorP_castLineL T readers hreaders tw₁ tw₂ l l' e₁ e₂, hd]
  split_ifs
  · rw [W.relTensorP_castLineL T readers hreaders tw₁ tw₂ l l' e₁ e₂]
  · rfl

/-- Lines at lifts on different common blocks multiply to zero. -/
theorem relTensorP_castLinesL_off (tw₁ tw₂ : TSel readers) (l l' : H) {u₁ u₂ : List (Fin n)}
    (e₁ : tw₁.letters = u₁) (e₂ : tw₂.letters = u₂) (b c₁ : Fin M.blocks) (j : Fin (M.size b)) (k : Fin (M.size c₁))
    (b₂ c₂ : Fin M.blocks) (j₂ : Fin (M.size b₂)) (k₂ : Fin (M.size c₂)) (hb : b₂ ≠ c₁) :
    relTensorP (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) u₁ l)
        (W.castLineL T readers hreaders tw₁ l e₁ b c₁ j k) (W.castLineL T readers hreaders tw₂ l' e₂ b₂ c₂ j₂ k₂) =
      0 := by
  funext ⟨p, y, w⟩
  rw [W.relTensorP_castLineL T readers hreaders tw₁ tw₂ l l' e₁ e₂,
    W.relTensorP_castLines_off _ _ (T.letters_selWord readers hreaders tw₁ l e₁)
      (T.letters_selWord readers hreaders tw₂ l' e₂) b c₁ j k b₂ c₂ j₂ k₂ hb]
  rfl

end WordLines

end SymPlGH.Evaluation.Odd.Record
