module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenMemoNodesProgram

/-!
# Prefixes and suffixes of a node, along one path of the program

See Lemmas 14.34 and 14.37. The first `m` letters of a node
under an accumulated member (`DecoSel.refTake`) and all but the first `m` (`DecoSel.refDrop`) descend one path of the
decorated program: at a concatenation one child is cut and the other is kept as a reference, at a dual the
orientation changes, at a decoration the member is multiplied by its value. Their postfix tokens are therefore the
references kept on the way, the piece at the end of the path, and one concatenation per kept reference. Each is a
loop over the program with a state of the current node, member, orientation and number of letters and the kept
references (`refTakeStep`, `refDropStep`), finished after at most one step per node (`refTake_iterate`,
`refDrop_iterate`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold
open SymPlGH.Record.Direct (DecoProgram DecoNode DecoLetter DecoWord Letter Word decoNodeBits decoProgramBits
  decoNodeCode)
open SymPlGH.Record.Direct.CompileProg (NB BB LNB ifProgram ifProgram_run decoCodeProgram decoCodeProgram_run lensOf
  lensOf_getD)

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L}

/-- A token of a term over the slot permutations. -/
abbrev Tok (R : RecordDatum L) := DecoTok R R.Perms

/-- The encoding of a token. -/
abbrev tokBits (R : RecordDatum L) : BitEncoding (Tok R) := decoTokBits (R := R) permsBits

/-- The encoding of the tokens of a term. -/
abbrev termBits (R : RecordDatum L) : BitEncoding (List (Tok R)) := listBitEncoding (tokBits R)

/-- The token of a reference. -/
def refTok (i : ℕ) (g : R.Perms) (b : Bool) : Tok R := (1, [], i, g, b)

/-- The token of an explicit word. -/
def litTok (s : SelWord R) : Tok R := (0, s, 0, default, false)

/-- The token of a concatenation. -/
def catTok : Tok R := (2, [], 0, default, false)

/-- The tokens of a reference are its reference token. -/
@[simp] theorem tokens_ref (i : ℕ) (g : R.Perms) (b : Bool) :
    (DecoSel.ref i g b : DecoSel R R.Perms).tokens = [refTok i g b] := rfl

/-- The tokens of a literal are its literal token. -/
@[simp] theorem tokens_lit (s : SelWord R) : (DecoSel.lit s : DecoSel R R.Perms).tokens = [litTok s] := rfl

/-- The tokens of a concatenation are the tokens of its parts followed by a concatenation token. -/
@[simp] theorem tokens_cat (x y : DecoSel R R.Perms) :
    (DecoSel.cat x y).tokens = x.tokens ++ y.tokens ++ [catTok] := rfl

/-- The context of the descents: the program, the lengths of its nodes and the values of its decorations. -/
abbrev DCtx (R : RecordDatum L) := DecoProgram × List ℕ × List R.Perms

/-- The encoding of the context of the descents. -/
abbrev dctxBits (R : RecordDatum L) : BitEncoding (DCtx R) :=
  prodBitEncoding decoProgramBits (prodBitEncoding LNB (listBitEncoding (permsBits (R := R))))

/-- The context of a program at a reading: its lengths and the values of the decorations. -/
def DCtx.Fits (C : DCtx R) (D : DecoReading R) : Prop :=
  C.2.1 = lensOf C.1 ∧ ∀ h, D.decoVal h = C.2.2.getD h 1

/-- The state of a descent: finished, node, member, orientation, number of letters, kept references, final piece. -/
abbrev RState (R : RecordDatum L) := Bool × ℕ × R.Perms × Bool × ℕ × List (Tok R) × List (Tok R)

/-! ## The prefix of a node -/

section Take

variable (C : DCtx R)

/-- **One step of the descent of a prefix.** -/
def refTakeStep (st : RState R) : RState R :=
  if st.1 then st else
  let i := st.2.1; let g := st.2.2.1; let b := st.2.2.2.1; let m := st.2.2.2.2.1; let acc := st.2.2.2.2.2.1
  let fin := st.2.2.2.2.2.2
  if C.2.1.getD i 0 ≤ m then (true, i, g, b, m, acc, [refTok i g b]) else
  match C.1.getD i .empty with
  | .cat l r =>
      if l < i then
        if r < i then
          if b then
            if m ≤ C.2.1.getD l 0 then (false, l, g, true, m, acc, fin)
            else (false, r, g, true, m - C.2.1.getD l 0, acc ++ [refTok l g true], fin)
          else
            if m ≤ C.2.1.getD r 0 then (false, r, g, false, m, acc, fin)
            else (false, l, g, false, m - C.2.1.getD r 0, acc ++ [refTok r g false], fin)
        else (false, l, g, b, m, acc, fin)
      else if r < i then (false, r, g, b, m, acc, fin) else (true, i, g, b, m, acc, [litTok []])
  | .dual j => if j < i then (false, j, g, !b, m, acc, fin) else (true, i, g, b, m, acc, [litTok []])
  | .deco h j => if j < i then (false, j, g * C.2.2.getD h 1, b, m, acc, fin) else (true, i, g, b, m, acc, [litTok []])
  | _ => (true, i, g, b, m, acc, [litTok []])

/-- The tokens of a finished descent of a prefix: the kept references, the final piece, one concatenation per kept
reference. -/
def takeOut (st : RState R) : List (Tok R) := st.2.2.2.2.2.1 ++ st.2.2.2.2.2.2 ++ List.replicate st.2.2.2.2.2.1.length catTok

/-- A finished state is fixed by the step of the prefix of a node. -/
theorem refTakeStep_done (st : RState R) (h : st.1 = true) : refTakeStep C st = st := by
  simp [refTakeStep, h]

/-- A step that fixes finished states fixes them under every iteration. -/
theorem iterate_done (f : RState R → RState R) (hf : ∀ st : RState R, st.1 = true → f st = st) :
    ∀ (k : ℕ) (st : RState R), st.1 = true → f^[k] st = st
  | 0, _, _ => rfl
  | k + 1, st, h => by rw [Function.iterate_succ_apply, hf st h, iterate_done f hf k st h]

/-- A node of positive length lies in the program. -/
theorem len_pos_lt {P : DecoProgram} {i : ℕ} (h : 0 < P.len i) : i < P.length := by
  by_contra hi
  rw [SymPlGH.Record.Direct.CompileProg.len_of_length_le (Nat.le_of_not_lt hi)] at h
  exact lt_irrefl 0 h

/-- Moving one concatenation token from the replicated tail to the end of the middle part. -/
theorem replicate_cat_succ (acc t : List (Tok R)) (n : ℕ) :
    acc ++ t ++ List.replicate (n + 1) catTok = acc ++ (t ++ [catTok]) ++ List.replicate n catTok := by
  rw [List.replicate_succ]
  simp

variable {C}

/-- **The descent of a prefix gives the tokens of `refTake`**, after one step per node of its path. -/
theorem refTake_iterate (D : DecoReading R) (hC : C.Fits D) :
    ∀ (i : ℕ) (g : R.Perms) (b : Bool) (m : ℕ) (acc fin : List (Tok R)) (k : ℕ), min i C.1.length + 1 ≤ k →
      ((refTakeStep C)^[k] (false, i, g, b, m, acc, fin)).1 = true ∧
        takeOut ((refTakeStep C)^[k] (false, i, g, b, m, acc, fin)) =
          acc ++ (DecoSel.refTake C.1 D i g b m).tokens ++ List.replicate acc.length catTok := by
  obtain ⟨P, lens, vals⟩ := C
  obtain ⟨hlens, hvals⟩ := hC
  simp only at hlens hvals
  subst hlens
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro g b m acc fin k hk
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [Function.iterate_succ_apply]
  have hL : ∀ j, (lensOf P)[j]?.getD 0 = P.len j := fun j => by
    rw [← List.getD_eq_getElem?_getD]; exact lensOf_getD P j
  -- the done case
  have finish : ∀ (st : RState R), st.1 = true →
      ((refTakeStep (P, lensOf P, vals))^[k] st).1 = true ∧
        takeOut ((refTakeStep (P, lensOf P, vals))^[k] st) = takeOut st := by
    intro st hst
    rw [iterate_done _ (refTakeStep_done _) k st hst]
    exact ⟨hst, rfl⟩
  -- a step to a child with the same kept references
  have child : ∀ (j : ℕ) (g' : R.Perms) (b' : Bool), j < i → 0 < P.len i →
      DecoSel.refTake P D i g b m = DecoSel.refTake P D j g' b' m →
      refTakeStep (P, lensOf P, vals) (false, i, g, b, m, acc, fin) = (false, j, g', b', m, acc, fin) →
      ((refTakeStep (P, lensOf P, vals))^[k] (refTakeStep (P, lensOf P, vals) (false, i, g, b, m, acc, fin))).1 = true ∧
        takeOut ((refTakeStep (P, lensOf P, vals))^[k]
          (refTakeStep (P, lensOf P, vals) (false, i, g, b, m, acc, fin))) =
          acc ++ (DecoSel.refTake P D i g b m).tokens ++ List.replicate acc.length catTok := by
    intro j g' b' hj hpos he hs
    rw [hs, he]
    have hi := len_pos_lt hpos
    exact ih j hj g' b' m acc fin k (by simp at hk ⊢; omega)
  -- a step to the second child after keeping a reference
  have keep : ∀ (j x : ℕ) (g' : R.Perms) (b' : Bool) (m' : ℕ), j < i → 0 < P.len i →
      DecoSel.refTake P D i g b m = DecoSel.cat (DecoSel.ref x g' b') (DecoSel.refTake P D j g' b' m') →
      refTakeStep (P, lensOf P, vals) (false, i, g, b, m, acc, fin) =
        (false, j, g', b', m', acc ++ [refTok x g' b'], fin) →
      ((refTakeStep (P, lensOf P, vals))^[k] (refTakeStep (P, lensOf P, vals) (false, i, g, b, m, acc, fin))).1 = true ∧
        takeOut ((refTakeStep (P, lensOf P, vals))^[k]
          (refTakeStep (P, lensOf P, vals) (false, i, g, b, m, acc, fin))) =
          acc ++ (DecoSel.refTake P D i g b m).tokens ++ List.replicate acc.length catTok := by
    intro j x g' b' m' hj hpos he hs
    rw [hs, he]
    have hi := len_pos_lt hpos
    obtain ⟨h1, h2⟩ := ih j hj g' b' m' (acc ++ [refTok x g' b']) fin k (by simp at hk ⊢; omega)
    refine ⟨h1, ?_⟩
    rw [h2, tokens_cat, tokens_ref, List.length_append, List.length_singleton, replicate_cat_succ]
    simp
  -- an end of the path
  have stop : ∀ (t : DecoSel R R.Perms), DecoSel.refTake P D i g b m = t → [t].length = 1 → t.tokens.length = 1 →
      refTakeStep (P, lensOf P, vals) (false, i, g, b, m, acc, fin) = (true, i, g, b, m, acc, t.tokens) →
      ((refTakeStep (P, lensOf P, vals))^[k] (refTakeStep (P, lensOf P, vals) (false, i, g, b, m, acc, fin))).1 = true ∧
        takeOut ((refTakeStep (P, lensOf P, vals))^[k]
          (refTakeStep (P, lensOf P, vals) (false, i, g, b, m, acc, fin))) =
          acc ++ (DecoSel.refTake P D i g b m).tokens ++ List.replicate acc.length catTok := by
    intro t he _ _ hs
    rw [hs]
    obtain ⟨f1, f2⟩ := finish (true, i, g, b, m, acc, t.tokens) rfl
    exact ⟨f1, by rw [f2, he]; rfl⟩
  by_cases hle : P.len i ≤ m
  · refine stop (.ref i g b) (by rw [DecoSel.refTake]; simp [hle]) rfl rfl ?_
    simp [refTakeStep, hL, hle]
  have hpos : 0 < P.len i := by omega
  have hnode : P[i]?.getD .empty = P.node i := by rw [← List.getD_eq_getElem?_getD]; rfl
  generalize hn : P.node i = nd at hnode
  cases nd with
  | empty =>
      refine stop (.lit []) (by rw [DecoSel.refTake]; simp [hle, hn]) rfl rfl ?_
      simp [refTakeStep, hL, hle, hnode]
  | letter p =>
      refine stop (.lit []) (by rw [DecoSel.refTake]; simp [hle, hn]) rfl rfl ?_
      simp [refTakeStep, hL, hle, hnode]
  | cat l r =>
      by_cases hl : l < i
      · by_cases hr : r < i
        · cases b
          · by_cases hm : m ≤ P.len r
            · exact child r g false hr hpos (by rw [DecoSel.refTake]; simp [hle, hn, hl, hr, hm])
                (by simp [refTakeStep, hL, hle, hnode, hl, hr, hm])
            · exact keep l r g false (m - P.len r) hl hpos (by rw [DecoSel.refTake]; simp [hle, hn, hl, hr, hm])
                (by simp [refTakeStep, hL, hle, hnode, hl, hr, hm])
          · by_cases hm : m ≤ P.len l
            · exact child l g true hl hpos (by rw [DecoSel.refTake]; simp [hle, hn, hl, hr, hm])
                (by simp [refTakeStep, hL, hle, hnode, hl, hr, hm])
            · exact keep r l g true (m - P.len l) hr hpos (by rw [DecoSel.refTake]; simp [hle, hn, hl, hr, hm])
                (by simp [refTakeStep, hL, hle, hnode, hl, hr, hm])
        · exact child l g b hl hpos (by rw [DecoSel.refTake]; simp [hle, hn, hl, hr])
            (by simp [refTakeStep, hL, hle, hnode, hl, hr])
      · by_cases hr : r < i
        · exact child r g b hr hpos (by rw [DecoSel.refTake]; simp [hle, hn, hl, hr])
            (by simp [refTakeStep, hL, hle, hnode, hl, hr])
        · refine stop (.lit []) (by rw [DecoSel.refTake]; simp [hle, hn, hl, hr]) rfl rfl ?_
          simp [refTakeStep, hL, hle, hnode, hl, hr]
  | dual j =>
      by_cases hj : j < i
      · exact child j g (!b) hj hpos (by rw [DecoSel.refTake]; simp [hle, hn, hj])
          (by simp [refTakeStep, hL, hle, hnode, hj])
      · refine stop (.lit []) (by rw [DecoSel.refTake]; simp [hle, hn, hj]) rfl rfl ?_
        simp [refTakeStep, hL, hle, hnode, hj]
  | deco h j =>
      by_cases hj : j < i
      · exact child j (g * D.decoVal h) b hj hpos (by rw [DecoSel.refTake]; simp [hle, hn, hj])
          (by simp [refTakeStep, hL, hle, hnode, hj, hvals])
      · refine stop (.lit []) (by rw [DecoSel.refTake]; simp [hle, hn, hj]) rfl rfl ?_
        simp [refTakeStep, hL, hle, hnode, hj]

end Take

/-! ## The suffix of a node -/

section Drop

variable (C : DCtx R)

/-- **One step of the descent of a suffix**: the kept field holds the tokens that follow the final piece (a kept
reference and a concatenation for every cut on the right). -/
def refDropStep (st : RState R) : RState R :=
  if st.1 then st else
  let i := st.2.1; let g := st.2.2.1; let b := st.2.2.2.1; let m := st.2.2.2.2.1; let acc := st.2.2.2.2.2.1
  let fin := st.2.2.2.2.2.2
  if m = 0 then (true, i, g, b, m, acc, [refTok i g b]) else
  if C.2.1.getD i 0 ≤ m then (true, i, g, b, m, acc, [litTok []]) else
  match C.1.getD i .empty with
  | .cat l r =>
      if l < i then
        if r < i then
          if b then
            if C.2.1.getD l 0 ≤ m then (false, r, g, true, m - C.2.1.getD l 0, acc, fin)
            else (false, l, g, true, m, refTok r g true :: catTok :: acc, fin)
          else
            if C.2.1.getD r 0 ≤ m then (false, l, g, false, m - C.2.1.getD r 0, acc, fin)
            else (false, r, g, false, m, refTok l g false :: catTok :: acc, fin)
        else (false, l, g, b, m, acc, fin)
      else if r < i then (false, r, g, b, m, acc, fin) else (true, i, g, b, m, acc, [litTok []])
  | .dual j => if j < i then (false, j, g, !b, m, acc, fin) else (true, i, g, b, m, acc, [litTok []])
  | .deco h j => if j < i then (false, j, g * C.2.2.getD h 1, b, m, acc, fin) else (true, i, g, b, m, acc, [litTok []])
  | _ => (true, i, g, b, m, acc, [litTok []])

/-- The tokens of a finished descent of a suffix: the final piece, then the kept tokens. -/
def dropOut (st : RState R) : List (Tok R) := st.2.2.2.2.2.2 ++ st.2.2.2.2.2.1

/-- A finished state is fixed by the step of the suffix of a node. -/
theorem refDropStep_done (st : RState R) (h : st.1 = true) : refDropStep C st = st := by
  simp [refDropStep, h]

variable {C}

/-- **The descent of a suffix gives the tokens of `refDrop`**, after one step per node of its path. -/
theorem refDrop_iterate (D : DecoReading R) (hC : C.Fits D) :
    ∀ (i : ℕ) (g : R.Perms) (b : Bool) (m : ℕ) (acc fin : List (Tok R)) (k : ℕ), min i C.1.length + 1 ≤ k →
      ((refDropStep C)^[k] (false, i, g, b, m, acc, fin)).1 = true ∧
        dropOut ((refDropStep C)^[k] (false, i, g, b, m, acc, fin)) = (DecoSel.refDrop C.1 D i g b m).tokens ++ acc := by
  obtain ⟨P, lens, vals⟩ := C
  obtain ⟨hlens, hvals⟩ := hC
  simp only at hlens hvals
  subst hlens
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro g b m acc fin k hk
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [Function.iterate_succ_apply]
  have hL : ∀ j, (lensOf P)[j]?.getD 0 = P.len j := fun j => by
    rw [← List.getD_eq_getElem?_getD]; exact lensOf_getD P j
  have finish : ∀ (st : RState R), st.1 = true →
      ((refDropStep (P, lensOf P, vals))^[k] st).1 = true ∧
        dropOut ((refDropStep (P, lensOf P, vals))^[k] st) = dropOut st := by
    intro st hst
    rw [iterate_done _ (refDropStep_done _) k st hst]
    exact ⟨hst, rfl⟩
  have child : ∀ (j : ℕ) (g' : R.Perms) (b' : Bool) (m' : ℕ), j < i → 0 < P.len i →
      DecoSel.refDrop P D i g b m = DecoSel.refDrop P D j g' b' m' →
      refDropStep (P, lensOf P, vals) (false, i, g, b, m, acc, fin) = (false, j, g', b', m', acc, fin) →
      ((refDropStep (P, lensOf P, vals))^[k] (refDropStep (P, lensOf P, vals) (false, i, g, b, m, acc, fin))).1 = true ∧
        dropOut ((refDropStep (P, lensOf P, vals))^[k]
          (refDropStep (P, lensOf P, vals) (false, i, g, b, m, acc, fin))) =
          (DecoSel.refDrop P D i g b m).tokens ++ acc := by
    intro j g' b' m' hj hpos he hs
    rw [hs, he]
    have hi := len_pos_lt hpos
    exact ih j hj g' b' m' acc fin k (by simp at hk ⊢; omega)
  have keep : ∀ (j x : ℕ) (g' : R.Perms) (b' : Bool), j < i → 0 < P.len i →
      DecoSel.refDrop P D i g b m = DecoSel.cat (DecoSel.refDrop P D j g' b' m) (DecoSel.ref x g' b') →
      refDropStep (P, lensOf P, vals) (false, i, g, b, m, acc, fin) =
        (false, j, g', b', m, refTok x g' b' :: catTok :: acc, fin) →
      ((refDropStep (P, lensOf P, vals))^[k] (refDropStep (P, lensOf P, vals) (false, i, g, b, m, acc, fin))).1 = true ∧
        dropOut ((refDropStep (P, lensOf P, vals))^[k]
          (refDropStep (P, lensOf P, vals) (false, i, g, b, m, acc, fin))) =
          (DecoSel.refDrop P D i g b m).tokens ++ acc := by
    intro j x g' b' hj hpos he hs
    rw [hs, he]
    have hi := len_pos_lt hpos
    obtain ⟨h1, h2⟩ := ih j hj g' b' m (refTok x g' b' :: catTok :: acc) fin k (by simp at hk ⊢; omega)
    refine ⟨h1, ?_⟩
    rw [h2, tokens_cat, tokens_ref]
    simp
  have stop : ∀ (t : DecoSel R R.Perms), DecoSel.refDrop P D i g b m = t →
      refDropStep (P, lensOf P, vals) (false, i, g, b, m, acc, fin) = (true, i, g, b, m, acc, t.tokens) →
      ((refDropStep (P, lensOf P, vals))^[k] (refDropStep (P, lensOf P, vals) (false, i, g, b, m, acc, fin))).1 = true ∧
        dropOut ((refDropStep (P, lensOf P, vals))^[k]
          (refDropStep (P, lensOf P, vals) (false, i, g, b, m, acc, fin))) =
          (DecoSel.refDrop P D i g b m).tokens ++ acc := by
    intro t he hs
    rw [hs]
    obtain ⟨f1, f2⟩ := finish (true, i, g, b, m, acc, t.tokens) rfl
    exact ⟨f1, by rw [f2, he]; rfl⟩
  by_cases h0 : m = 0
  · refine stop (.ref i g b) (by rw [DecoSel.refDrop]; simp [h0]) ?_
    simp [refDropStep, h0]
  by_cases hle : P.len i ≤ m
  · refine stop (.lit []) (by rw [DecoSel.refDrop]; simp [h0, hle]) ?_
    simp [refDropStep, hL, h0, hle]
  have hpos : 0 < P.len i := by omega
  have hnode : P[i]?.getD .empty = P.node i := by rw [← List.getD_eq_getElem?_getD]; rfl
  generalize hn : P.node i = nd at hnode
  cases nd with
  | empty =>
      refine stop (.lit []) (by rw [DecoSel.refDrop]; simp [h0, hle, hn]) ?_
      simp [refDropStep, hL, h0, hle, hnode]
  | letter p =>
      refine stop (.lit []) (by rw [DecoSel.refDrop]; simp [h0, hle, hn]) ?_
      simp [refDropStep, hL, h0, hle, hnode]
  | cat l r =>
      by_cases hl : l < i
      · by_cases hr : r < i
        · cases b
          · by_cases hm : P.len r ≤ m
            · exact child l g false (m - P.len r) hl hpos (by rw [DecoSel.refDrop]; simp [h0, hle, hn, hl, hr, hm])
                (by simp [refDropStep, hL, h0, hle, hnode, hl, hr, hm])
            · exact keep r l g false hr hpos (by rw [DecoSel.refDrop]; simp [h0, hle, hn, hl, hr, hm])
                (by simp [refDropStep, hL, h0, hle, hnode, hl, hr, hm])
          · by_cases hm : P.len l ≤ m
            · exact child r g true (m - P.len l) hr hpos (by rw [DecoSel.refDrop]; simp [h0, hle, hn, hl, hr, hm])
                (by simp [refDropStep, hL, h0, hle, hnode, hl, hr, hm])
            · exact keep l r g true hl hpos (by rw [DecoSel.refDrop]; simp [h0, hle, hn, hl, hr, hm])
                (by simp [refDropStep, hL, h0, hle, hnode, hl, hr, hm])
        · exact child l g b m hl hpos (by rw [DecoSel.refDrop]; simp [h0, hle, hn, hl, hr])
            (by simp [refDropStep, hL, h0, hle, hnode, hl, hr])
      · by_cases hr : r < i
        · exact child r g b m hr hpos (by rw [DecoSel.refDrop]; simp [h0, hle, hn, hl, hr])
            (by simp [refDropStep, hL, h0, hle, hnode, hl, hr])
        · refine stop (.lit []) (by rw [DecoSel.refDrop]; simp [h0, hle, hn, hl, hr]) ?_
          simp [refDropStep, hL, h0, hle, hnode, hl, hr]
  | dual j =>
      by_cases hj : j < i
      · exact child j g (!b) m hj hpos (by rw [DecoSel.refDrop]; simp [h0, hle, hn, hj])
          (by simp [refDropStep, hL, h0, hle, hnode, hj])
      · refine stop (.lit []) (by rw [DecoSel.refDrop]; simp [h0, hle, hn, hj]) ?_
        simp [refDropStep, hL, h0, hle, hnode, hj]
  | deco h j =>
      by_cases hj : j < i
      · exact child j (g * D.decoVal h) b m hj hpos (by rw [DecoSel.refDrop]; simp [h0, hle, hn, hj])
          (by simp [refDropStep, hL, h0, hle, hnode, hj, hvals])
      · refine stop (.lit []) (by rw [DecoSel.refDrop]; simp [h0, hle, hn, hj]) ?_
        simp [refDropStep, hL, h0, hle, hnode, hj]

end Drop

end SymPlGH.Evaluation.Odd.Record.EvenProg
