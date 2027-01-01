module

public import SymPlGH.Even.Direct.Compile.CompileProgramPiece

/-!
# The letter at a position of a word of a decorated program, by one descent

Lemmas 14.23 and 14.37 (no long word is expanded into letters; the evaluation reads the
position of a letter only inside the memoised handle of its node).

The labelled letter at a position of the word of a node is found by one descent of the program (`decoLetterAt`,
`decoLetterAt_eq`): at a concatenation into the child holding the position, at a dual into its child at the reflected
position with the orientation toggled, at a decoration into its child; at a letter the letter, read in the accumulated
orientation. The descent is a threaded fold of one step (`dstepLProgram`) over copies of the program and its lengths,
whose states are numbers of the input, so the fold is linear in the input (`dfoldL_prefixBound`); `decoLetterAtProgram`
is the program.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CompileProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.Record.Direct.DecoProgram

/-! ## The descent -/

/-- A labelled letter read in the other orientation when `b`. -/
def flipLabelled (b : Bool) (t : Letter × (ℕ × ℕ)) : Letter × (ℕ × ℕ) := if b then dualLabelled t else t

/-- The state of the descent to a letter: stopped, the current address, the position and the orientation. -/
abbrev LState := Bool × (ℕ × ℕ × Bool)

/-- **One step of the descent to a letter.** -/
def dstepL (ps : DecoProgram) (lens : ℕ → ℕ) (st : LState) : LState :=
  if st.1 then st
  else match node ps st.2.1 with
    | .cat l r =>
        if l < st.2.1 ∧ st.2.2.1 < lens l then (false, (l, st.2.2.1, st.2.2.2))
        else if r < st.2.1 then (false, (r, st.2.2.1 - (if l < st.2.1 then lens l else 0), st.2.2.2))
        else (true, st.2)
    | .dual c => if c < st.2.1 ∧ st.2.2.1 < lens c then (false, (c, lens c - 1 - st.2.2.1, !st.2.2.2)) else (true, st.2)
    | .deco _ c => if c < st.2.1 then (false, (c, st.2.2.1, st.2.2.2)) else (true, st.2)
    | _ => (true, st.2)

/-- `f` steps of the descent to a letter. -/
def dfoldL (ps : DecoProgram) (lens : ℕ → ℕ) (f : ℕ) (st : LState) : LState := Nat.iterate (dstepL ps lens) f st

/-- **The letter where a descent stopped**: the letter of a letter node at position zero, in the orientation
reached. -/
def dresultL (ps : DecoProgram) (st : LState) : Option (Letter × (ℕ × ℕ)) :=
  match node ps st.2.1 with
  | .letter t => if st.2.2.1 = 0 then some (flipLabelled st.2.2.2 t) else none
  | _ => none

/-- **The descent to a letter with fuel** (semantic form). -/
def descendL (ps : DecoProgram) (lens : ℕ → ℕ) : ℕ → ℕ → ℕ → Bool → Option (Letter × (ℕ × ℕ))
  | 0, a, j, b => dresultL ps (false, (a, j, b))
  | f + 1, a, j, b =>
      match node ps a with
      | .cat l r =>
          if l < a ∧ j < lens l then descendL ps lens f l j b
          else if r < a then descendL ps lens f r (j - (if l < a then lens l else 0)) b
          else none
      | .dual c => if c < a ∧ j < lens c then descendL ps lens f c (lens c - 1 - j) (!b) else none
      | .deco _ c => if c < a then descendL ps lens f c j b else none
      | .letter t => if j = 0 then some (flipLabelled b t) else none
      | .empty => none

/-- The letter descent fold leaves a finished state unchanged. -/
theorem dfoldL_done (ps : DecoProgram) (lens : ℕ → ℕ) : ∀ (f : ℕ) (st : LState), st.1 = true → dfoldL ps lens f st = st
  | 0, _, _ => rfl
  | f + 1, st, h => by
    unfold dfoldL
    rw [Function.iterate_succ_apply]
    have : dstepL ps lens st = st := by simp [dstepL, h]
    rw [this]
    exact dfoldL_done ps lens f st h

/-- **The fold of the steps computes the descent.** -/
theorem dresultL_dfoldL (ps : DecoProgram) (lens : ℕ → ℕ) : ∀ (f a j : ℕ) (b : Bool),
    dresultL ps (dfoldL ps lens f (false, (a, j, b))) = descendL ps lens f a j b
  | 0, a, j, b => rfl
  | f + 1, a, j, b => by
    unfold dfoldL
    rw [Function.iterate_succ_apply]
    have hstop : ∀ st : LState, st.1 = true → dresultL ps (Nat.iterate (dstepL ps lens) f st) = dresultL ps st :=
      fun st h => by
        rw [show Nat.iterate (dstepL ps lens) f st = dfoldL ps lens f st from rfl, dfoldL_done ps lens f st h]
    have hgo : ∀ a' j' b', dresultL ps (Nat.iterate (dstepL ps lens) f (false, (a', j', b'))) =
        descendL ps lens f a' j' b' := fun a' j' b' => dresultL_dfoldL ps lens f a' j' b'
    cases hn : node ps a with
    | empty =>
        simp only [descendL, hn]
        have : dstepL ps lens (false, (a, j, b)) = (true, (a, j, b)) := by simp [dstepL, hn]
        rw [this, hstop _ rfl]
        simp [dresultL, hn]
    | letter t =>
        simp only [descendL, hn]
        have : dstepL ps lens (false, (a, j, b)) = (true, (a, j, b)) := by simp [dstepL, hn]
        rw [this, hstop _ rfl]
        simp [dresultL, hn]
    | cat l r =>
        simp only [descendL, hn]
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
            simp [dresultL, hn]
    | dual c =>
        simp only [descendL, hn]
        by_cases h1 : c < a ∧ j < lens c
        · have : dstepL ps lens (false, (a, j, b)) = (false, (c, lens c - 1 - j, !b)) := by simp [dstepL, hn, h1]
          rw [this, hgo, ite_eq_left h1]
        · have : dstepL ps lens (false, (a, j, b)) = (true, (a, j, b)) := by
            simp only [dstepL, hn, Bool.false_eq_true, ↓reduceIte, ite_eq_right h1]
          rw [this, hstop _ rfl, ite_eq_right h1]
          simp [dresultL, hn]
    | deco h c =>
        simp only [descendL, hn]
        by_cases h1 : c < a
        · have : dstepL ps lens (false, (a, j, b)) = (false, (c, j, b)) := by simp [dstepL, hn, h1]
          rw [this, hgo, ite_eq_left h1]
        · have : dstepL ps lens (false, (a, j, b)) = (true, (a, j, b)) := by
            simp only [dstepL, hn, Bool.false_eq_true, ↓reduceIte, ite_eq_right h1]
          rw [this, hstop _ rfl, ite_eq_right h1]
          simp [dresultL, hn]

/-- **The descent reads the labelled letter at a position**: with fuel at least the address, at the lengths of the
words of the program. -/
theorem descendL_eq (ps : DecoProgram) : ∀ (f a : ℕ), a ≤ f → ∀ (j : ℕ) (b : Bool),
    descendL ps (len ps) f a j b = ((ps.word a)[j]?).map fun t => flipLabelled b t.erase
  | 0, a, ha, j, b => by
      obtain rfl : a = 0 := by omega
      simp only [descendL, dresultL]
      rw [word_eq_node ps 0]
      cases hn : node ps 0 with
      | letter t =>
          cases j with
          | zero => simp [DecoNode.read, DecoLetter.erase]
          | succ j => simp [DecoNode.read]
      | empty => simp [DecoNode.read]
      | cat l r => simp [DecoNode.read]
      | dual c => simp [DecoNode.read]
      | deco h c => simp [DecoNode.read]
  | f + 1, a, ha, j, b => by
      have hw := word_eq_node ps a
      simp only [descendL]
      cases hn : node ps a with
      | empty =>
          rw [hw, hn]
          simp [DecoNode.read]
      | letter t =>
          rw [hw, hn]
          cases j with
          | zero => simp [DecoNode.read, DecoLetter.erase]
          | succ j => simp [DecoNode.read]
      | cat l r =>
          rw [hw, hn]
          simp only [DecoNode.read]
          have hlenl : (if l < a then ps.word l else []).length = if l < a then len ps l else 0 := by
            split_ifs <;> simp [len]
          by_cases h1 : l < a ∧ j < len ps l
          · rw [ite_eq_left h1, descendL_eq ps f l (by omega) j b, ite_eq_left h1.1,
              List.getElem?_append_left (by unfold len at h1; exact h1.2)]
          · rw [ite_eq_right h1]
            have hj : (if l < a then ps.word l else []).length ≤ j := by
              rw [hlenl]
              split_ifs with hl
              · unfold len; exact Nat.le_of_not_lt fun h => h1 ⟨hl, h⟩
              · exact Nat.zero_le _
            rw [List.getElem?_append_right hj, hlenl]
            by_cases h2 : r < a
            · rw [ite_eq_left h2, descendL_eq ps f r (by omega), ite_eq_left h2]
            · rw [ite_eq_right h2, ite_eq_right h2]
              simp
      | dual c =>
          rw [hw, hn]
          simp only [DecoNode.read]
          by_cases h1 : c < a ∧ j < len ps c
          · rw [ite_eq_left h1, descendL_eq ps f c (by omega), ite_eq_left h1.1]
            have hjl : j < (ps.word c).length := h1.2
            rw [List.getElem?_map, List.getElem?_reverse hjl, show len ps c = (ps.word c).length from rfl]
            cases (ps.word c)[(ps.word c).length - 1 - j]? with
            | none => rfl
            | some t => cases b <;> simp [flipLabelled, dualLabelled]
          · rw [ite_eq_right h1]
            by_cases hc : c < a
            · rw [ite_eq_left hc]
              have hjl : ¬ j < (ps.word c).length := fun h => h1 ⟨hc, h⟩
              rw [List.getElem?_map, List.getElem?_eq_none (by simp; omega)]
              rfl
            · rw [ite_eq_right hc]
              simp
      | deco h c =>
          rw [hw, hn]
          simp only [DecoNode.read]
          by_cases h1 : c < a
          · rw [ite_eq_left h1, descendL_eq ps f c (by omega), ite_eq_left h1, List.getElem?_map, Option.map_map]
            rfl
          · rw [ite_eq_right h1, ite_eq_right h1]
            simp

/-- **The labelled letter at a position of the word of a node**, by one descent. -/
def decoLetterAt (ps : DecoProgram) (a j : ℕ) : Option (Letter × (ℕ × ℕ)) :=
  dresultL ps (dfoldL ps (len ps) ps.length (false, (a, j, false)))

/-- **The descent reads the labelled letter at the position.** -/
theorem decoLetterAt_eq (ps : DecoProgram) (a j : ℕ) :
    decoLetterAt ps a j = ((ps.word a)[j]?).map DecoLetter.erase := by
  unfold decoLetterAt
  rw [dresultL_dfoldL]
  by_cases ha : a ≤ ps.length
  · rw [descendL_eq ps ps.length a ha j false]
    rfl
  · have hw : ps.word a = [] := word_of_length_le ps (by omega)
    have hn : node ps a = .empty := by
      unfold node
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      rfl
    rw [hw]
    cases ps.length with
    | zero => simp [descendL, dresultL, hn]
    | succ f => simp [descendL, hn]

/-! ## The step as a program -/

/-- The bit encoding of a letter descent state. -/
abbrev LSB : BitEncoding LState := prodBitEncoding BB curB

/-- The encoding of a labelled letter. -/
abbrev LabB : BitEncoding (Letter × (ℕ × ℕ)) := prodBitEncoding PB (prodBitEncoding NB NB)

/-- **One step of the descent to a letter**, input `(state, (ps, lens))`. -/
def dstepLProgram : Program (LState × (DecoProgram × List ℕ)) LState (prodBitEncoding LSB PLB) LSB :=
  let I := prodBitEncoding LSB PLB
  let st : Program _ LState I LSB := projectFirst _ _
  let done : Program _ Bool I BB := (projectFirst BB _).comp st
  let a : Program _ ℕ I NB := (projectFirst NB _).comp ((projectSecond BB _).comp st)
  let j : Program _ ℕ I NB := (projectFirst NB BB).comp ((projectSecond NB _).comp ((projectSecond BB _).comp st))
  let b : Program _ Bool I BB := (projectSecond NB BB).comp ((projectSecond NB _).comp ((projectSecond BB _).comp st))
  let ps : Program _ DecoProgram I decoProgramBits := (projectFirst _ LNB).comp (projectSecond _ _)
  let lens : Program _ (List ℕ) I LNB := (projectSecond _ LNB).comp (projectSecond _ _)
  let lenOf (x : Program _ ℕ I NB) : Program _ ℕ I NB := (selectFramedListGetD NB 0).comp (x.fanout lens)
  let code : Program _ (ℕ × ℕ × ℕ × ℕ × Bool) I dCB :=
    decoCodeProgram.comp ((selectFramedListGetD decoNodeBits .empty).comp (a.fanout ps))
  let tag : Program _ ℕ I NB := (projectFirst NB _).comp code
  let a1 : Program _ ℕ I NB := (projectFirst NB _).comp ((projectSecond NB _).comp code)
  let a2 : Program _ ℕ I NB := (projectFirst NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp code))
  let mk (d : Program _ Bool I BB) (x y : Program _ ℕ I NB) (fl : Program _ Bool I BB) : Program _ LState I LSB :=
    d.fanout (x.fanout (y.fanout fl))
  let stop : Program _ LState I LSB := mk (constant I BB true) a j b
  let catBr : Program _ LState I LSB :=
    ifProgram (andP (ltP a1 a) (ltP j (lenOf a1))) (mk (constant I BB false) a1 j b)
      (ifProgram (ltP a2 a) (mk (constant I BB false) a2
          (subtract.comp (j.fanout (ifProgram (ltP a1 a) (lenOf a1) (constant I NB 0)))) b) stop)
  let dualBr : Program _ LState I LSB :=
    ifProgram (andP (ltP a1 a) (ltP j (lenOf a1)))
      (mk (constant I BB false) a1 (subtract.comp ((subtract.comp ((lenOf a1).fanout (constant I NB 1))).fanout j))
        (notP b)) stop
  let decoBr : Program _ LState I LSB := ifProgram (ltP a2 a) (mk (constant I BB false) a2 j b) stop
  ifProgram done st (ifProgram (eqP tag (constant I NB 2)) catBr (ifProgram (eqP tag (constant I NB 3)) dualBr
    (ifProgram (eqP tag (constant I NB 4)) decoBr stop)))

/-- Running the program `dstepLProgram` on `(st, (ps, lens))` returns `dstepL ps (fun j => lens.getD
j 0) st`. -/
theorem dstepLProgram_run (st : LState) (ps : DecoProgram) (lens : List ℕ) :
    dstepLProgram.run (st, (ps, lens)) = dstepL ps (fun j => lens.getD j 0) st := by
  obtain ⟨d, a, j, b⟩ := st
  have hn : ps[a]?.getD DecoNode.empty = node ps a := by
    unfold node; rw [List.getD_eq_getElem?_getD]
  simp only [dstepLProgram, ifProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    andP_run, notP_run, ltP_run, eqP_run, constant_run, selectFramedListGetD_run, decoCodeProgram_run,
    subtract_run, hn]
  unfold dstepL
  simp only [List.getD_eq_getElem?_getD]
  cases d
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rcases node ps a with _ | ⟨⟨x, o⟩, ⟨y, z⟩⟩ | ⟨l, r⟩ | c | ⟨h, c⟩
    · simp [decoNodeCode]
    · simp [decoNodeCode]
    · by_cases hl : l < a <;> by_cases hr : r < a <;> by_cases hj : j < lens[l]?.getD 0 <;>
        simp [decoNodeCode, hl, hr, hj]
    · by_cases hc : c < a <;> by_cases hj : j < lens[c]?.getD 0 <;> simp [decoNodeCode, hc, hj]
    · by_cases hc : c < a <;> simp [decoNodeCode, hc]
  · rfl

/-! ## The size of the descent -/

/-- The numbers of a descent state have at most `m` bits. -/
def LOK (m : ℕ) (st : LState) : Prop := natBitEncoding.size st.2.1 ≤ m ∧ natBitEncoding.size st.2.2.1 ≤ m

/-- A letter descent step with a bounded context keeps the state bounded. -/
theorem dstepL_ok {m : ℕ} {ps : DecoProgram} {lens : List ℕ} (hc : CtxOKd m ps lens) {st : LState} (h : LOK m st) :
    LOK m (dstepL ps (fun j => lens.getD j 0) st) := by
  obtain ⟨d, a, j, b⟩ := st
  obtain ⟨ha, hj⟩ := h
  obtain ⟨h3, hn, hl⟩ := hc
  have nf := node_ok h3 hn a
  have gl := getD_ok h3 hl
  unfold dstepL
  cases d
  · simp only [Bool.false_eq_true, ↓reduceIte]
    revert nf
    cases node ps a with
    | empty => intro _; exact ⟨ha, hj⟩
    | letter t => intro _; exact ⟨ha, hj⟩
    | cat l r =>
        intro nf
        simp only [decoNodeCode] at nf
        dsimp only
        split_ifs <;> first | exact ⟨nf.1, hj⟩ | exact ⟨nf.2, sub_ok hj⟩ | exact ⟨ha, hj⟩
    | dual c =>
        intro nf
        simp only [decoNodeCode] at nf
        dsimp only
        split_ifs
        · exact ⟨nf.1, sub_ok (sub_ok (gl c))⟩
        · exact ⟨ha, hj⟩
    | deco h c =>
        intro nf
        simp only [decoNodeCode] at nf
        dsimp only
        split_ifs
        · exact ⟨nf.2, hj⟩
        · exact ⟨ha, hj⟩
  · exact ⟨ha, hj⟩

/-- Folding the letter descent step keeps the state bounded. -/
theorem dfoldlL_ok {m : ℕ} : ∀ (cs : List (DecoProgram × List ℕ)) (st : LState), (∀ c ∈ cs, CtxOKd m c.1 c.2) →
    LOK m st → LOK m (cs.foldl (fun st c => dstepL c.1 (fun j => c.2.getD j 0) st) st)
  | [], _, _, h => h
  | c :: cs, st, hc, h => by
    rw [List.foldl_cons]
    exact dfoldlL_ok cs _ (fun c' hc' => hc c' (by simp [hc'])) (dstepL_ok (hc c (by simp)) h)

/-- A bounded letter descent state has size at most `4 m + 6`. -/
theorem lstateSize_le {m : ℕ} {st : LState} (h : LOK m st) : LSB.size st ≤ 4 * m + 6 := by
  obtain ⟨d, a, j, b⟩ := st
  obtain ⟨ha, hj⟩ := h
  have e1 : LSB.size (d, a, j, b) =
      2 * 1 + 1 + (2 * natBitEncoding.size a + 1 + (2 * natBitEncoding.size j + 1 + 1)) := by
    simp only [prodBitEncoding_size, boolBitEncoding_size]
  simp only at ha hj
  omega

/-- The constant of the prefix bound of the descent to a letter. -/
def descentLConstant : ℕ := 18

/-- The intermediate states of the letter descent fold are bounded by a monomial in the input size. -/
theorem dfoldL_prefixBound :
    TM2ThreadedListFold.IntermediateStateSizeBound LSB PLB
      (fun x => dstepL x.2.1 (fun j => x.2.2.getD j 0) x.1) (monomialMajorant descentLConstant 1) := by
  intro st entries consumed remaining hsplit
  have hin : (TM2ThreadedListFold.inputEncoding LSB PLB).size (st, entries) =
      2 * LSB.size st + 1 + (listBitEncoding PLB).size entries := prodBitEncoding_size _ _ _
  generalize (TM2ThreadedListFold.inputEncoding LSB PLB).size (st, entries) = n at hin ⊢
  have run : TM2ThreadedListFold.stateAfter (fun x => dstepL x.2.1 (fun j => x.2.2.getD j 0) x.1) st consumed =
      consumed.foldl (fun st c => dstepL c.1 (fun j => c.2.getD j 0) st) st := rfl
  rw [run]
  have h3 : natBitEncoding.size 3 ≤ n + 3 := size_le_of_lt_two_pow (by
    calc 3 < 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (n + 3) := Nat.pow_le_pow_right (by norm_num) (by omega))
  have hst : LOK (n + 3) st := by
    obtain ⟨d, a, j, b⟩ := st
    have e1 : LSB.size (d, a, j, b) =
        2 * 1 + 1 + (2 * natBitEncoding.size a + 1 + (2 * natBitEncoding.size j + 1 + 1)) :=
      by simp only [prodBitEncoding_size, boolBitEncoding_size]
    refine ⟨by simp only; omega, by simp only; omega⟩
  have hc : ∀ c ∈ consumed, CtxOKd (n + 3) c.1 c.2 := by
    intro c hc
    have hc' : c ∈ entries := by rw [hsplit]; exact List.mem_append_left _ hc
    have h1 : PLB.size c ≤ (listBitEncoding PLB).size entries := elementSize_le_listBitEncodingSize PLB hc'
    have e1 : PLB.size c = 2 * decoProgramBits.size c.1 + 1 + LNB.size c.2 := prodBitEncoding_size _ _ _
    refine ⟨h3, fun x hx => ?_, fun v hv => ?_⟩
    · have h2 : decoNodeBits.size x ≤ decoProgramBits.size c.1 := elementSize_le_listBitEncodingSize decoNodeBits hx
      have e2 : decoNodeBits.size x = dCB.size (decoNodeCode x) := rfl
      have e3 : dCB.size (decoNodeCode x) = 2 * natBitEncoding.size (decoNodeCode x).1 + 1 +
          (2 * natBitEncoding.size (decoNodeCode x).2.1 + 1 + (2 * natBitEncoding.size (decoNodeCode x).2.2.1 + 1 +
            (2 * natBitEncoding.size (decoNodeCode x).2.2.2.1 + 1 +
              boolBitEncoding.size (decoNodeCode x).2.2.2.2))) := by
        simp only [prodBitEncoding_size]
      omega
    · have : natBitEncoding.size v ≤ LNB.size c.2 := elementSize_le_listBitEncodingSize NB hv
      omega
  have hsz := lstateSize_le (dfoldlL_ok consumed st hc hst)
  calc LSB.size (consumed.foldl (fun st c => dstepL c.1 (fun j => c.2.getD j 0) st) st)
      ≤ 4 * (n + 3) + 6 := hsz
    _ ≤ 18 * (n + 1) ^ 1 := by rw [pow_one]; omega
    _ = (monomialMajorant descentLConstant 1).eval n := by rw [monomialMajorant_eval, descentLConstant]

/-- The client of the descent to a letter. -/
def dstepLClient : Program (LState × (DecoProgram × List ℕ)) LState (prodBitEncoding LSB PLB) LSB :=
  dstepLProgram.transport (fun x => dstepL x.2.1 (fun j => x.2.2.getD j 0) x.1) fun x => by
    obtain ⟨st, ps, lens⟩ := x
    exact dstepLProgram_run st ps lens

/-- **The fold of the descent to a letter.** -/
def dfoldLProgram : Program (LState × List (DecoProgram × List ℕ)) LState
    (TM2ThreadedListFold.inputEncoding LSB PLB) LSB :=
  threadedListFold LSB PLB dstepLClient descentLConstant 1 dfoldL_prefixBound

/-- Folding the letter descent client over `f` copies is the letter descent fold. -/
theorem foldl_replicate_dstepL (ps : DecoProgram) (lens : List ℕ) : ∀ (f : ℕ) (st : LState),
    (List.replicate f (ps, lens)).foldl (fun st x => dstepLClient.run (st, x)) st =
      dfoldL ps (fun j => lens.getD j 0) f st
  | 0, _ => rfl
  | f + 1, st => by
    rw [List.replicate_succ, List.foldl_cons, foldl_replicate_dstepL ps lens f]
    unfold dfoldL
    rw [Function.iterate_succ_apply]
    rfl

/-- Running the program `dfoldLProgram` on `(st, List.replicate f (ps, lens))` returns `dfoldL ps
(fun j => lens.getD j 0) f st`. -/
theorem dfoldLProgram_run (ps : DecoProgram) (lens : List ℕ) (f : ℕ) (st : LState) :
    dfoldLProgram.run (st, List.replicate f (ps, lens)) = dfoldL ps (fun j => lens.getD j 0) f st :=
  foldl_replicate_dstepL ps lens f st

/-- **The letter where a descent stopped**, input `(state, ps)`. -/
def dresultLProgram : Program (LState × DecoProgram) (Option (Letter × (ℕ × ℕ))) (prodBitEncoding LSB decoProgramBits)
    (optionBitEncoding LabB) :=
  let I := prodBitEncoding LSB decoProgramBits
  let st : Program _ LState I LSB := projectFirst _ _
  let a : Program _ ℕ I NB := (projectFirst NB _).comp ((projectSecond BB _).comp st)
  let j : Program _ ℕ I NB := (projectFirst NB BB).comp ((projectSecond NB _).comp ((projectSecond BB _).comp st))
  let b : Program _ Bool I BB := (projectSecond NB BB).comp ((projectSecond NB _).comp ((projectSecond BB _).comp st))
  let ps : Program _ DecoProgram I decoProgramBits := projectSecond _ _
  let code : Program _ (ℕ × ℕ × ℕ × ℕ × Bool) I dCB :=
    decoCodeProgram.comp ((selectFramedListGetD decoNodeBits .empty).comp (a.fanout ps))
  let tag : Program _ ℕ I NB := (projectFirst NB _).comp code
  let x : Program _ ℕ I NB := (projectFirst NB _).comp ((projectSecond NB _).comp code)
  let y : Program _ ℕ I NB := (projectFirst NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp code))
  let z : Program _ ℕ I NB := (projectFirst NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp
    ((projectSecond NB _).comp code)))
  let o : Program _ Bool I BB := (projectSecond NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp
    ((projectSecond NB _).comp code)))
  let ob : Program _ Bool I BB := ifProgram b (notP o) o
  ifProgram (andP (eqP tag (constant I NB 1)) (eqP j (constant I NB 0)))
    ((optionSome LabB).comp ((x.fanout ob).fanout (y.fanout z))) (constant I _ none)

/-- Running the program `dresultLProgram` on `(st, ps)` returns `dresultL ps st`. -/
theorem dresultLProgram_run (st : LState) (ps : DecoProgram) :
    dresultLProgram.run (st, ps) = dresultL ps st := by
  obtain ⟨d, a, j, b⟩ := st
  have hn : ps[a]?.getD DecoNode.empty = node ps a := by
    unfold node; rw [List.getD_eq_getElem?_getD]
  simp only [dresultLProgram, ifProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    andP_run, notP_run, eqP_run, constant_run, selectFramedListGetD_run, decoCodeProgram_run, hn]
  unfold dresultL
  rcases node ps a with _ | ⟨⟨x, o⟩, ⟨y, z⟩⟩ | ⟨l, r⟩ | c | ⟨h, c⟩
  · simp [decoNodeCode]
  · by_cases hj : j = 0 <;> cases b <;> simp [decoNodeCode, hj, flipLabelled, dualLabelled]
  · simp [decoNodeCode]
  · simp [decoNodeCode]
  · simp [decoNodeCode]

/-- The bit encoding of a program with a position. -/
abbrev lAtB : BitEncoding (DecoProgram × (ℕ × ℕ)) := prodBitEncoding decoProgramBits (prodBitEncoding NB NB)

/-- **The labelled letter at a position of the word of a node** (`decoLetterAt`), input `(ps, (a, j))`. -/
def decoLetterAtProgram : Program (DecoProgram × (ℕ × ℕ)) (Option (Letter × (ℕ × ℕ))) lAtB (optionBitEncoding LabB) :=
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
  dresultLProgram.comp ((dfoldLProgram.comp (init.fanout entries)).fanout ps)

/-- **The program of the labelled letter at a position computes it.** -/
theorem decoLetterAtProgram_run (ps : DecoProgram) (a j : ℕ) :
    decoLetterAtProgram.run (ps, (a, j)) = ((ps.word a)[j]?).map DecoLetter.erase := by
  have rep : (List.replicate (ps.map fun _ => ()).length [(ps, lensOf ps)]).flatten =
      List.replicate ps.length (ps, lensOf ps) := by simp
  have hl : (fun j => (lensOf ps).getD j 0) = len ps := funext (lensOf_getD ps)
  simp only [decoLetterAtProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    lensProgram_run, mapFramedList_run, constant_run_fun, constant_run, singletonFramedList_run,
    repeatFramedListByMarkers_run, List.map_const', List.length_replicate]
  rw [List.length_map] at rep
  rw [rep, dfoldLProgram_run, dresultLProgram_run, hl, ← decoLetterAt_eq]
  rfl

end SymPlGH.Record.Direct.CompileProg
