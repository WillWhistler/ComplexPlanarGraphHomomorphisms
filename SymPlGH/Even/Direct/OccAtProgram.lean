module

public import SymPlGH.Even.Direct.Cut.CutLetterProgram
public import SymPlGH.Even.Direct.Leaf.LeafWords

/-!
# The leaf occurrence at a position of a word of a decorated program, by one descent

See Lemmas 14.34 and 14.37. The leaf occurrence at a position of the word of a node (its letter node
and the orientation in which it
is read, `DecoProgram.occs`) is found by the descent of `decoLetterAt`: the descent stops at the letter node holding
the position, and the orientation it accumulated is the orientation of the occurrence (`occAt`, `occAt_eq`). The
program is the fold of the descent followed by a read of the state it stopped in (`occAtProgram`,
`occAtProgram_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CompileProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.Record.Direct.DecoProgram

/-! ## The descent to an occurrence -/

/-- **The occurrence where a descent stopped**: a letter node at position zero, read forward unless the descent turned
an odd number of times. -/
def dresultO (ps : DecoProgram) (st : LState) : Option (ℕ × Bool) :=
  match node ps st.2.1 with
  | .letter _ => if st.2.2.1 = 0 then some (st.2.1, !st.2.2.2) else none
  | _ => none

/-- **The descent to an occurrence with fuel** (semantic form). -/
def descendO (ps : DecoProgram) (lens : ℕ → ℕ) : ℕ → ℕ → ℕ → Bool → Option (ℕ × Bool)
  | 0, a, j, b => dresultO ps (false, (a, j, b))
  | f + 1, a, j, b =>
      match node ps a with
      | .cat l r =>
          if l < a ∧ j < lens l then descendO ps lens f l j b
          else if r < a then descendO ps lens f r (j - (if l < a then lens l else 0)) b
          else none
      | .dual c => if c < a ∧ j < lens c then descendO ps lens f c (lens c - 1 - j) (!b) else none
      | .deco _ c => if c < a then descendO ps lens f c j b else none
      | .letter _ => if j = 0 then some (a, !b) else none
      | .empty => none

/-- **The fold of the steps computes the descent to an occurrence.** -/
theorem dresultO_dfoldL (ps : DecoProgram) (lens : ℕ → ℕ) : ∀ (f a j : ℕ) (b : Bool),
    dresultO ps (dfoldL ps lens f (false, (a, j, b))) = descendO ps lens f a j b
  | 0, a, j, b => rfl
  | f + 1, a, j, b => by
    unfold dfoldL
    rw [Function.iterate_succ_apply]
    have hstop : ∀ st : LState, st.1 = true → dresultO ps (Nat.iterate (dstepL ps lens) f st) = dresultO ps st :=
      fun st h => by
        rw [show Nat.iterate (dstepL ps lens) f st = dfoldL ps lens f st from rfl, dfoldL_done ps lens f st h]
    have hgo : ∀ a' j' b', dresultO ps (Nat.iterate (dstepL ps lens) f (false, (a', j', b'))) =
        descendO ps lens f a' j' b' := fun a' j' b' => dresultO_dfoldL ps lens f a' j' b'
    cases hn : node ps a with
    | empty =>
        simp only [descendO, hn]
        have : dstepL ps lens (false, (a, j, b)) = (true, (a, j, b)) := by simp [dstepL, hn]
        rw [this, hstop _ rfl]
        simp [dresultO, hn]
    | letter t =>
        simp only [descendO, hn]
        have : dstepL ps lens (false, (a, j, b)) = (true, (a, j, b)) := by simp [dstepL, hn]
        rw [this, hstop _ rfl]
        simp [dresultO, hn]
    | cat l r =>
        simp only [descendO, hn]
        by_cases h1 : l < a ∧ j < lens l
        · have : dstepL ps lens (false, (a, j, b)) = (false, (l, j, b)) := by simp [dstepL, hn, h1]
          rw [this, hgo, ite_eq_left h1]
        · by_cases h2 : r < a
          · have : dstepL ps lens (false, (a, j, b)) = (false, (r, j - (if l < a then lens l else 0), b)) := by
              simp only [dstepL, hn, Bool.false_eq_true, ↓reduceIte, ite_eq_right h1, ite_eq_left h2]
            rw [this, hgo, ite_eq_right h1, ite_eq_left h2]
          · have : dstepL ps lens (false, (a, j, b)) = (true, (a, j, b)) := by
              simp only [dstepL, hn, Bool.false_eq_true, ↓reduceIte, ite_eq_right h1, ite_eq_right h2]
            rw [this, hstop _ rfl, ite_eq_right h1, ite_eq_right h2]
            simp [dresultO, hn]
    | dual c =>
        simp only [descendO, hn]
        by_cases h1 : c < a ∧ j < lens c
        · have : dstepL ps lens (false, (a, j, b)) = (false, (c, lens c - 1 - j, !b)) := by simp [dstepL, hn, h1]
          rw [this, hgo, ite_eq_left h1]
        · have : dstepL ps lens (false, (a, j, b)) = (true, (a, j, b)) := by
            simp only [dstepL, hn, Bool.false_eq_true, ↓reduceIte, ite_eq_right h1]
          rw [this, hstop _ rfl, ite_eq_right h1]
          simp [dresultO, hn]
    | deco h c =>
        simp only [descendO, hn]
        by_cases h1 : c < a
        · have : dstepL ps lens (false, (a, j, b)) = (false, (c, j, b)) := by simp [dstepL, hn, h1]
          rw [this, hgo, ite_eq_left h1]
        · have : dstepL ps lens (false, (a, j, b)) = (true, (a, j, b)) := by
            simp only [dstepL, hn, Bool.false_eq_true, ↓reduceIte, ite_eq_right h1]
          rw [this, hstop _ rfl, ite_eq_right h1]
          simp [dresultO, hn]

/-- An occurrence read in the other orientation when `b`. -/
def flipOcc (b : Bool) (x : ℕ × Bool) : ℕ × Bool := (x.1, if b then !x.2 else x.2)

/-- **The descent reaches the occurrence at a position**: with fuel at least the address, at the lengths of the words
of the program. -/
theorem descendO_eq (ps : DecoProgram) : ∀ (f a : ℕ), a ≤ f → ∀ (j : ℕ) (b : Bool),
    descendO ps (len ps) f a j b = ((ps.occs a)[j]?).map (flipOcc b)
  | 0, a, ha, j, b => by
      obtain rfl : a = 0 := by omega
      simp only [descendO, dresultO]
      rw [occs]
      cases hn : node ps 0 with
      | letter t =>
          cases j with
          | zero => cases b <;> simp [flipOcc]
          | succ j => simp
      | empty => simp
      | cat l r => simp
      | dual c => simp
      | deco h c => simp
  | f + 1, a, ha, j, b => by
      simp only [descendO]
      rw [occs]
      cases hn : node ps a with
      | empty => simp
      | letter t =>
          cases j with
          | zero => cases b <;> simp [flipOcc]
          | succ j => simp
      | cat l r =>
          simp only
          have hlenl : (if _hl : l < a then ps.occs l else []).length = if l < a then len ps l else 0 := by
            split_ifs <;> simp [len, length_occs]
          by_cases h1 : l < a ∧ j < len ps l
          · rw [ite_eq_left h1, descendO_eq ps f l (by omega) j b, dite_eq_left_of_eq_true (eq_true h1.1),
              List.getElem?_append_left (by rw [length_occs]; exact h1.2)]
          · rw [ite_eq_right h1]
            have hj : (if _hl : l < a then ps.occs l else []).length ≤ j := by
              rw [hlenl]
              split_ifs with hl
              · exact Nat.le_of_not_lt fun h => h1 ⟨hl, h⟩
              · exact Nat.zero_le _
            rw [List.getElem?_append_right hj, hlenl]
            by_cases h2 : r < a
            · rw [ite_eq_left h2, descendO_eq ps f r (by omega), dite_eq_left_of_eq_true (eq_true h2)]
            · rw [ite_eq_right h2, dite_eq_right_of_eq_false (eq_false h2)]
              simp
      | dual c =>
          simp only
          by_cases h1 : c < a ∧ j < len ps c
          · rw [ite_eq_left h1, descendO_eq ps f c (by omega), dite_eq_left_of_eq_true (eq_true h1.1)]
            have hjl : j < (ps.occs c).length := by rw [length_occs]; exact h1.2
            have hl : len ps c = (ps.occs c).length := by rw [length_occs]; rfl
            rw [List.getElem?_map, List.getElem?_reverse hjl, hl]
            cases (ps.occs c)[(ps.occs c).length - 1 - j]? with
            | none => rfl
            | some t => cases b <;> simp [flipOcc]
          · rw [ite_eq_right h1]
            by_cases hc : c < a
            · rw [dite_eq_left_of_eq_true (eq_true hc)]
              have hjl : ¬ j < (ps.occs c).length := fun h => h1 ⟨hc, by rw [length_occs] at h; exact h⟩
              rw [List.getElem?_map, List.getElem?_eq_none (by simp; omega)]
              rfl
            · rw [dite_eq_right_of_eq_false (eq_false hc)]
              simp
      | deco h c =>
          simp only
          by_cases h1 : c < a
          · rw [ite_eq_left h1, descendO_eq ps f c (by omega), dite_eq_left_of_eq_true (eq_true h1)]
          · rw [ite_eq_right h1, dite_eq_right_of_eq_false (eq_false h1)]
            simp

/-- **The leaf occurrence at a position of the word of a node**, by one descent. -/
def occAt (ps : DecoProgram) (a j : ℕ) : Option (ℕ × Bool) :=
  dresultO ps (dfoldL ps (len ps) ps.length (false, (a, j, false)))

/-- **The descent reaches the occurrence at the position.** -/
theorem occAt_eq (ps : DecoProgram) (a j : ℕ) : occAt ps a j = (ps.occs a)[j]? := by
  unfold occAt
  rw [dresultO_dfoldL]
  by_cases ha : a ≤ ps.length
  · rw [descendO_eq ps ps.length a ha j false]
    cases (ps.occs a)[j]? <;> simp [flipOcc]
  · have ho : ps.occs a = [] := by
      rw [occs]
      have hn : node ps a = .empty := by
        unfold node
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
        rfl
      rw [hn]
    have hn : node ps a = .empty := by
      unfold node
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      rfl
    rw [ho]
    cases ps.length with
    | zero => simp [descendO, dresultO, hn]
    | succ f => simp [descendO, hn]

/-! ## The program -/

/-- The encoding of a leaf occurrence. -/
abbrev occB : BitEncoding (ℕ × Bool) := prodBitEncoding NB BB

/-- **The occurrence where a descent stopped**, input `(state, ps)`. -/
def dresultOProgram : Program (LState × DecoProgram) (Option (ℕ × Bool)) (prodBitEncoding LSB decoProgramBits)
    (optionBitEncoding occB) :=
  let I := prodBitEncoding LSB decoProgramBits
  let st : Program _ LState I LSB := projectFirst _ _
  let a : Program _ ℕ I NB := (projectFirst NB _).comp ((projectSecond BB _).comp st)
  let j : Program _ ℕ I NB := (projectFirst NB BB).comp ((projectSecond NB _).comp ((projectSecond BB _).comp st))
  let b : Program _ Bool I BB := (projectSecond NB BB).comp ((projectSecond NB _).comp ((projectSecond BB _).comp st))
  let ps : Program _ DecoProgram I decoProgramBits := projectSecond _ _
  let code : Program _ (ℕ × ℕ × ℕ × ℕ × Bool) I dCB :=
    decoCodeProgram.comp ((selectFramedListGetD decoNodeBits .empty).comp (a.fanout ps))
  let tag : Program _ ℕ I NB := (projectFirst NB _).comp code
  ifProgram (andP (eqP tag (constant I NB 1)) (eqP j (constant I NB 0)))
    ((optionSome occB).comp (a.fanout (notP b))) (constant I _ none)

/-- Running the program `dresultOProgram` on `(st, ps)` returns `dresultO ps st`. -/
theorem dresultOProgram_run (st : LState) (ps : DecoProgram) :
    dresultOProgram.run (st, ps) = dresultO ps st := by
  obtain ⟨d, a, j, b⟩ := st
  have hn : ps[a]?.getD DecoNode.empty = node ps a := by
    unfold node; rw [List.getD_eq_getElem?_getD]
  simp only [dresultOProgram, ifProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    andP_run, notP_run, eqP_run, constant_run, selectFramedListGetD_run, decoCodeProgram_run, hn]
  unfold dresultO
  rcases node ps a with _ | ⟨⟨x, o⟩, ⟨y, z⟩⟩ | ⟨l, r⟩ | c | ⟨h, c⟩
  · simp [decoNodeCode]
  · by_cases hj : j = 0 <;> simp [decoNodeCode, hj]
  · simp [decoNodeCode]
  · simp [decoNodeCode]
  · simp [decoNodeCode]

/-- **The leaf occurrence at a position of the word of a node** (`occAt`), input `(ps, (a, j))`. -/
def occAtProgram : Program (DecoProgram × (ℕ × ℕ)) (Option (ℕ × Bool)) lAtB (optionBitEncoding occB) :=
  let I := lAtB
  let ps : Program _ DecoProgram I decoProgramBits := projectFirst _ _
  let a : Program _ ℕ I NB := (projectFirst NB NB).comp (projectSecond _ _)
  let j : Program _ ℕ I NB := (projectSecond NB NB).comp (projectSecond _ _)
  let lens : Program _ (List ℕ) I LNB := lensProgram.comp ps
  let markers : Program _ (List Unit) I (listBitEncoding unitBitEncoding) :=
    (mapFramedList (constant decoNodeBits unitBitEncoding ())).comp ps
  let entries : Program _ (List (DecoProgram × List ℕ)) I (listBitEncoding PLB) :=
    (repeatFramedListByMarkers PLB).comp (((singletonFramedList PLB).comp (ps.fanout lens)).fanout markers)
  let init : Program _ LState I LSB := (constant I BB false).fanout (a.fanout (j.fanout (constant I BB false)))
  dresultOProgram.comp ((dfoldLProgram.comp (init.fanout entries)).fanout ps)

/-- **The program of the occurrence at a position computes it.** -/
theorem occAtProgram_run (ps : DecoProgram) (a j : ℕ) : occAtProgram.run (ps, (a, j)) = (ps.occs a)[j]? := by
  have rep : (List.replicate (ps.map fun _ => ()).length [(ps, lensOf ps)]).flatten =
      List.replicate ps.length (ps, lensOf ps) := by simp
  have hl : (fun j => (lensOf ps).getD j 0) = len ps := funext (lensOf_getD ps)
  simp only [occAtProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    lensProgram_run, mapFramedList_run, constant_run_fun, constant_run, singletonFramedList_run,
    repeatFramedListByMarkers_run, List.map_const', List.length_replicate]
  rw [List.length_map] at rep
  rw [rep, dfoldLProgram_run, dresultOProgram_run, hl, ← occAt_eq]
  rfl

end SymPlGH.Record.Direct.CompileProg
