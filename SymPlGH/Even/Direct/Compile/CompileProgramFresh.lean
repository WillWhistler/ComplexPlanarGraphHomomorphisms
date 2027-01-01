module

public import SymPlGH.Even.Direct.Compile.CompileProgramReads
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProgramFold
public import SymPlGH.Complexity.Structured.FramedListDropPrefix

/-!
# The program of the readers of the fresh outputs of the tables

See Section 14. The readers of the fresh
outputs of a table of list `1` (`freshReadOf`) are computed from the word program:

* the pieces of the spine of a word by a walk down its concatenations (`spineStep`, `spineProgram`), a fold over the
  nodes of the program as fuel, every state bounded by the size of the program (`spineProgram_run`);
* the tokens of the readers from the pieces, their flags (a program of the node tables) and the letters of the fresh
  pieces read from the windows of the word program (`freshTokensT`, `freshTokensProgram`, run lemma
  `freshTokensProgram_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CompileProg

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct
open SymPlGH.Evaluation.Odd.Record.EvenProg (boundedFold boundedFold_run)
open SymPlGH.Complexity.TM2ThreadedListFold (stateAfter)

/-! ## The walk down a spine -/

/-- **One step of the walk down a spine**: at a concatenation of two earlier nodes, the left child is a piece and the
walk goes on at the right child; at the empty word the walk stops; at any other node the node is the last piece. -/
def spineStep (ws : WordProgram) (st : ℕ × List ℕ × Bool) : ℕ × List ℕ × Bool :=
  if st.2.2 then st else
    match ws.getD st.1 .empty with
    | .cat c r => if c < st.1 ∧ r < st.1 then (r, st.2.1 ++ [c], false) else (st.1, st.2.1 ++ [st.1], true)
    | .empty => (st.1, st.2.1, true)
    | _ => (st.1, st.2.1 ++ [st.1], true)

/-- The pieces found by a walk, and the node reached when the walk has not stopped. -/
def spineResult (st : ℕ × List ℕ × Bool) : List ℕ := if st.2.2 then st.2.1 else st.2.1 ++ [st.1]

/-- Iterating the spine step on a finished state leaves it unchanged. -/
theorem spineStep_done (ws : WordProgram) (a : ℕ) (acc : List ℕ) :
    ∀ k, (spineStep ws)^[k] (a, acc, true) = (a, acc, true)
  | 0 => rfl
  | k + 1 => by
      rw [Function.iterate_succ_apply]
      simp only [spineStep, ↓reduceIte]
      exact spineStep_done ws a acc k

/-- **The walk finds the pieces of the spine.** -/
theorem spineResult_iterate (ws : WordProgram) : ∀ (f a : ℕ) (acc : List ℕ),
    spineResult ((spineStep ws)^[f] (a, acc, false)) = acc ++ catSpine ws f a
  | 0, a, acc => by simp [spineResult, catSpine]
  | f + 1, a, acc => by
      rw [Function.iterate_succ_apply]
      simp only [spineStep, Bool.false_eq_true, ↓reduceIte, catSpine]
      cases ws.getD a .empty with
      | cat c r =>
          simp only
          split_ifs with hcr
          · rw [spineResult_iterate ws f r]
            simp
          · rw [spineStep_done]
            simp [spineResult]
      | empty =>
          simp only
          rw [spineStep_done]
          simp [spineResult]
      | letter x o =>
          simp only
          rw [spineStep_done]
          simp [spineResult]
      | dual x =>
          simp only
          rw [spineStep_done]
          simp [spineResult]

/-- One step of the walk from the code of the node reached. -/
def spineCode (cur : ℕ) (acc : List ℕ) (code : ℕ × ℕ × ℕ) : ℕ × List ℕ × Bool :=
  if code.1 = 3 ∧ code.2.1 < cur ∧ code.2.2 < cur then (code.2.2, acc ++ [code.2.1], false)
  else if code.1 = 0 then (cur, acc, true)
  else (cur, acc ++ [cur], true)

/-- The spine step on a node code is the spine step on the node. -/
theorem spineCode_eq (ws : WordProgram) (cur : ℕ) (acc : List ℕ) :
    spineCode cur acc (wordNodeCode (ws.getD cur .empty)) = spineStep ws (cur, acc, false) := by
  simp only [spineStep, Bool.false_eq_true, ↓reduceIte]
  cases ws.getD cur .empty with
  | empty => simp [spineCode, wordNodeCode]
  | letter a o => cases o <;> simp [spineCode, wordNodeCode]
  | cat c r =>
      by_cases h : c < cur ∧ r < cur
      · simp [spineCode, wordNodeCode, h]
      · simp [spineCode, wordNodeCode, h]
  | dual x => simp [spineCode, wordNodeCode]

/-- The bit encoding of a spine state. -/
abbrev spSB : BitEncoding (ℕ × List ℕ × Bool) := prodBitEncoding NB (prodBitEncoding LNB BB)
/-- The bit encoding of a word program with a spine state. -/
abbrev spB : BitEncoding (WordProgram × (ℕ × List ℕ × Bool)) := prodBitEncoding WPB spSB

/-- **The client of the walk**: the word program kept in the state, the entry of the fold ignored. -/
def spineClientProgram : Program ((WordProgram × (ℕ × List ℕ × Bool)) × WordNode ℕ ℕ) (WordProgram × (ℕ × List ℕ × Bool))
    (prodBitEncoding spB wordNodeBits) spB :=
  let I := prodBitEncoding spB wordNodeBits
  let st : Program _ (WordProgram × (ℕ × List ℕ × Bool)) I spB := projectFirst spB wordNodeBits
  let ws : Program _ WordProgram I WPB := (projectFirst WPB spSB).comp st
  let inner : Program _ (ℕ × List ℕ × Bool) I spSB := (projectSecond WPB spSB).comp st
  let cur : Program _ ℕ I NB := (projectFirst NB _).comp inner
  let acc : Program _ (List ℕ) I LNB := (projectFirst LNB BB).comp ((projectSecond NB _).comp inner)
  let done : Program _ Bool I BB := (projectSecond LNB BB).comp ((projectSecond NB _).comp inner)
  let code : Program _ (ℕ × ℕ × ℕ) I CodeB :=
    wordNodeCodeProgram.comp ((selectFramedListGetD wordNodeBits .empty).comp (cur.fanout ws))
  let tag : Program _ ℕ I NB := (projectFirst NB _).comp code
  let x : Program _ ℕ I NB := (projectFirst NB NB).comp ((projectSecond NB _).comp code)
  let y : Program _ ℕ I NB := (projectSecond NB NB).comp ((projectSecond NB _).comp code)
  let isCat : Program _ Bool I BB := andP (equal.comp (tag.fanout (constant I NB 3)))
    (andP (lessThan.comp (x.fanout cur)) (lessThan.comp (y.fanout cur)))
  let isEmpty : Program _ Bool I BB := equal.comp (tag.fanout (constant I NB 0))
  let snoc (v : Program _ ℕ I NB) : Program _ (List ℕ) I LNB :=
    (appendFramedList NB).comp (acc.fanout ((singletonFramedList NB).comp v))
  ws.fanout (ifProgram done inner
    (ifProgram isCat (y.fanout ((snoc x).fanout (constant I BB false)))
      (ifProgram isEmpty (cur.fanout (acc.fanout (constant I BB true)))
        (cur.fanout ((snoc cur).fanout (constant I BB true))))))

/-- Running the program `spineClientProgram` on `((ws, st), e)` returns `(ws, spineStep ws st)`. -/
theorem spineClientProgram_run (ws : WordProgram) (st : ℕ × List ℕ × Bool) (e : WordNode ℕ ℕ) :
    spineClientProgram.run ((ws, st), e) = (ws, spineStep ws st) := by
  obtain ⟨cur, acc, done⟩ := st
  cases done with
  | true => simp [spineClientProgram, spineStep, ifProgram_run, projectFirst_run, projectSecond_run]
  | false =>
      rw [← spineCode_eq]
      simp only [spineClientProgram, Program.fanout_run, Program.comp_run, projectFirst_run, projectSecond_run, ifProgram_run,
        Bool.false_eq_true, ↓reduceIte, selectFramedListGetD_run, wordNodeCodeProgram_run, andP_run, equal_run,
        lessThan_run, constant_run, appendFramedList_run, singletonFramedList_run]
      unfold spineCode
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.getD_eq_getElem?_getD]

/-- Folding the spine client over nodes iterates the spine step. -/
theorem foldl_spineClient (ws : WordProgram) : ∀ (es : List (WordNode ℕ ℕ)) (st : ℕ × List ℕ × Bool),
    es.foldl (fun s x => spineClientProgram.run (s, x)) (ws, st) = (ws, (spineStep ws)^[es.length] st)
  | [], _ => rfl
  | e :: es, st => by
      rw [List.foldl_cons, spineClientProgram_run, foldl_spineClient ws es, List.length_cons, Function.iterate_succ_apply]

/-! ### The size of the walk -/

/-- A child of a concatenation of a program has at most the bits of the program. -/
theorem size_child_le {ws : WordProgram} {i c r : ℕ} (h : ws.getD i .empty = .cat c r) :
    natBitEncoding.size c ≤ WPB.size ws ∧ natBitEncoding.size r ≤ WPB.size ws := by
  have hi : i < ws.length := lt_length_of_getD_ne_empty (by rw [h]; simp)
  have hmem : WordNode.cat c r ∈ ws := by
    rw [List.getD_eq_getElem _ _ hi] at h
    rw [← h]
    exact List.getElem_mem hi
  have h1 : wordNodeBits.size (.cat c r) ≤ WPB.size ws := elementSize_le_listBitEncodingSize wordNodeBits hmem
  have e : wordNodeBits.size (.cat c r) = CodeB.size (wordNodeCode (.cat c r)) := rfl
  have e2 : CodeB.size (wordNodeCode (.cat c r)) = 2 * natBitEncoding.size 3 + 1 +
      (2 * natBitEncoding.size c + 1 + natBitEncoding.size r) := by
    simp only [wordNodeCode, prodBitEncoding_size]
  omega

/-- The numbers of a state of the walk have at most `m` bits. -/
def SpOK (m : ℕ) (st : ℕ × List ℕ × Bool) : Prop := natBitEncoding.size st.1 ≤ m ∧ ∀ x ∈ st.2.1, natBitEncoding.size x ≤ m

/-- A spine step keeps the state bounded and adds at most one address. -/
theorem spineStep_ok {ws : WordProgram} {m : ℕ} (hm : WPB.size ws ≤ m) {st : ℕ × List ℕ × Bool} (h : SpOK m st) :
    SpOK m (spineStep ws st) ∧ (spineStep ws st).2.1.length ≤ st.2.1.length + 1 := by
  obtain ⟨cur, acc, done⟩ := st
  obtain ⟨hc, ha⟩ := h
  cases done with
  | true =>
      rw [show spineStep ws (cur, acc, true) = (cur, acc, true) by simp [spineStep]]
      exact ⟨⟨hc, ha⟩, Nat.le_succ _⟩
  | false =>
      simp only [spineStep, Bool.false_eq_true, ↓reduceIte]
      cases hn : ws.getD cur .empty with
      | cat c r =>
          obtain ⟨h1, h2⟩ := size_child_le hn
          simp only
          split_ifs
          · refine ⟨⟨by simp only; omega, fun x hx => ?_⟩, by simp⟩
            simp only [List.mem_append, List.mem_singleton] at hx
            rcases hx with hx | rfl
            · exact ha x hx
            · omega
          · refine ⟨⟨hc, fun x hx => ?_⟩, by simp⟩
            simp only [List.mem_append, List.mem_singleton] at hx
            rcases hx with hx | rfl
            · exact ha x hx
            · exact hc
      | empty => exact ⟨⟨hc, ha⟩, by simp⟩
      | letter x o =>
          refine ⟨⟨hc, fun y hy => ?_⟩, by simp⟩
          simp only [List.mem_append, List.mem_singleton] at hy
          rcases hy with hy | rfl
          · exact ha y hy
          · exact hc
      | dual x =>
          refine ⟨⟨hc, fun y hy => ?_⟩, by simp⟩
          simp only [List.mem_append, List.mem_singleton] at hy
          rcases hy with hy | rfl
          · exact ha y hy
          · exact hc

/-- Iterating the spine step keeps the state bounded and adds at most one address per step. -/
theorem spineIterate_ok {ws : WordProgram} {m : ℕ} (hm : WPB.size ws ≤ m) :
    ∀ (k : ℕ) (st : ℕ × List ℕ × Bool), SpOK m st →
      SpOK m ((spineStep ws)^[k] st) ∧ ((spineStep ws)^[k] st).2.1.length ≤ st.2.1.length + k
  | 0, st, h => ⟨h, by simp⟩
  | k + 1, st, h => by
      rw [Function.iterate_succ_apply]
      obtain ⟨h1, l1⟩ := spineStep_ok hm h
      obtain ⟨h2, l2⟩ := spineIterate_ok hm k _ h1
      exact ⟨h2, by omega⟩

/-- The constant of the cap of the walk. -/
def spineCapC : ℕ := 20

/-- The intermediate states of the spine fold are bounded. -/
theorem spine_bound (ws : WordProgram) (a : ℕ) :
    ∀ consumed remaining, ws = consumed ++ remaining →
      spB.size (stateAfter spineClientProgram.run (ws, (a, ([] : List ℕ), false)) consumed) ≤
        spineCapC * ((prodBitEncoding spB (listBitEncoding wordNodeBits)).size ((ws, (a, [], false)), ws) + 1) ^ 2 := by
  intro consumed remaining hsplit
  rw [stateAfter, foldl_spineClient]
  set n := (prodBitEncoding spB (listBitEncoding wordNodeBits)).size ((ws, (a, ([] : List ℕ), false)), ws) with hn
  have e1 : n = 2 * spB.size (ws, (a, ([] : List ℕ), false)) + 1 + WPB.size ws := prodBitEncoding_size _ _ _
  have e2 : spB.size (ws, (a, ([] : List ℕ), false)) = 2 * WPB.size ws + 1 + spSB.size (a, ([] : List ℕ), false) :=
    prodBitEncoding_size _ _ _
  have e3 : spSB.size (a, ([] : List ℕ), false) = 2 * natBitEncoding.size a + 1 + (prodBitEncoding LNB BB).size
      (([] : List ℕ), false) := prodBitEncoding_size _ _ _
  have hm : WPB.size ws ≤ n := by omega
  have ha : natBitEncoding.size a ≤ n := by omega
  have hl : consumed.length ≤ n := by
    have h1 : consumed.length ≤ ws.length := by rw [hsplit]; simp
    have h2 : ws.length ≤ WPB.size ws := length_le_listBitEncodingSize wordNodeBits ws
    omega
  obtain ⟨⟨hc, hacc⟩, hlen⟩ := spineIterate_ok hm consumed.length (a, [], false) ⟨ha, fun x hx => by simp at hx⟩
  set st := (spineStep ws)^[consumed.length] (a, ([] : List ℕ), false) with hst
  obtain ⟨cur, acc, done⟩ := st
  simp only at hc hacc hlen
  have f1 : spB.size (ws, (cur, acc, done)) = 2 * WPB.size ws + 1 + spSB.size (cur, acc, done) :=
    prodBitEncoding_size _ _ _
  have f2 : spSB.size (cur, acc, done) = 2 * natBitEncoding.size cur + 1 + (prodBitEncoding LNB BB).size (acc, done) :=
    prodBitEncoding_size _ _ _
  have f3 : (prodBitEncoding LNB BB).size (acc, done) = 2 * LNB.size acc + 1 + boolBitEncoding.size done :=
    prodBitEncoding_size _ _ _
  have f4 : LNB.size acc ≤ 2 * ((acc.map natBitEncoding.size).sum + acc.length + 1) :=
    listSize_le_sum NB natBitEncoding.size (fun _ => le_refl _) acc
  have f5 : (acc.map natBitEncoding.size).sum ≤ acc.length * n := sum_map_le_mul _ _ _ hacc
  have f6 : boolBitEncoding.size done ≤ 1 := by cases done <;> simp [boolBitEncoding_size]
  have hal : acc.length ≤ n := by simp at hlen; omega
  have k1 : acc.length * n ≤ n * n := Nat.mul_le_mul hal (le_refl _)
  have k2 : 2 * n + 1 + (2 * n + 1 + (2 * (2 * (n * n + n + 1)) + 1 + 1)) ≤ spineCapC * (n + 1) ^ 2 := by
    unfold spineCapC; nlinarith
  calc spB.size (ws, (cur, acc, done))
      ≤ 2 * n + 1 + (2 * n + 1 + (2 * (2 * (n * n + n + 1)) + 1 + 1)) := by
        rw [f1, f2, f3]; omega
    _ ≤ spineCapC * (n + 1) ^ 2 := k2

/-- The pieces of a state of the walk, as a program. -/
def spineResultProgram : Program (ℕ × List ℕ × Bool) (List ℕ) spSB LNB :=
  let I := spSB
  let cur : Program _ ℕ I NB := projectFirst NB _
  let acc : Program _ (List ℕ) I LNB := (projectFirst LNB BB).comp (projectSecond NB _)
  let done : Program _ Bool I BB := (projectSecond LNB BB).comp (projectSecond NB _)
  ifProgram done acc ((appendFramedList NB).comp (acc.fanout ((singletonFramedList NB).comp cur)))

/-- Running the program `spineResultProgram` on `st` returns `spineResult st`. -/
theorem spineResultProgram_run (st : ℕ × List ℕ × Bool) : spineResultProgram.run st = spineResult st := by
  obtain ⟨cur, acc, done⟩ := st
  cases done <;> simp [spineResultProgram, spineResult, ifProgram_run, projectFirst_run, projectSecond_run]

/-- **The pieces of the spine of the word at an address**, input `(ws, a)`. -/
def spineProgram : Program (WordProgram × ℕ) (List ℕ) (prodBitEncoding WPB NB) LNB :=
  let I := prodBitEncoding WPB NB
  let ws : Program _ WordProgram I WPB := projectFirst WPB NB
  let a : Program _ ℕ I NB := projectSecond WPB NB
  let init : Program _ (WordProgram × (ℕ × List ℕ × Bool)) I spB :=
    ws.fanout (a.fanout ((constant I LNB []).fanout (constant I BB false)))
  let fold : Program _ (WordProgram × (ℕ × List ℕ × Bool)) I spB :=
    (boundedFold spB wordNodeBits spineClientProgram ([], (0, [], true)) spineCapC 2).comp (init.fanout ws)
  spineResultProgram.comp ((projectSecond WPB spSB).comp fold)

/-- Running the program `spineProgram` on `(ws, a)` returns `spinePieces ws a`. -/
theorem spineProgram_run (ws : WordProgram) (a : ℕ) : spineProgram.run (ws, a) = spinePieces ws a := by
  simp only [spineProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, constant_run]
  rw [boundedFold_run _ _ _ _ _ _ _ _ (spine_bound ws a), foldl_spineClient]
  simp only [spineResultProgram_run]
  rw [spineResult_iterate]
  rfl

/-! ## The tokens of the readers -/

variable {n : ℕ} {S : CouponSignature n}

/-- The tokens of one piece of the readers: the identity of the piece, followed by the reader of its letter when it is
fresh. -/
def pieceTokens (letter : ℕ) (b : Bool) (c : ℕ) : List CToken :=
  if b then [idTok (c,false), (1, letter, (0,false), (0,false)), compTok] else [idTok (c,false)]

/-- The tokens of a fresh piece are the piece tokens of the number of the first letter of its word. -/
theorem tokens_freshPiece (rl : Letter → Fin n) (ws : WordProgram) (b : Bool) (c : ℕ) :
    (freshPiece (S := S) rl ws b c).tokens = pieceTokens (rl ((ws.word c).headD (0,false))).val b c := by
  unfold freshPiece pieceTokens
  cases b <;> simp [CExpr.tokens]

/-- **The tokens of expressions side by side**: their tokens, then one tensor product token less than there are
expressions. -/
theorem tokens_tensorList : ∀ (cs : List (CExpr S)), cs ≠ [] →
    (tensorList cs).map CExpr.tokens = some (cs.flatMap CExpr.tokens ++ List.replicate (cs.length - 1) tensTok)
  | [], h => absurd rfl h
  | [c], _ => by simp [tensorList]
  | c :: c' :: cs, _ => by
      have ih := tokens_tensorList (c' :: cs) (List.cons_ne_nil _ _)
      simp only [tensorList] at ih ⊢
      cases hr : tensorList (c' :: cs) with
      | none => rw [hr] at ih; simp at ih
      | some r =>
          rw [hr] at ih
          simp only [Option.map_some, Option.some.injEq] at ih ⊢
          simp only [CExpr.tokens, ih, List.flatMap_cons, List.length_cons, Nat.add_sub_cancel]
          rw [show (cs.length + 1) = cs.length + 1 from rfl, List.replicate_succ']
          simp

/-- **The tokens of the readers of the fresh outputs** from the flags of the pieces, the pieces and the letter of
every piece. -/
def freshTokensT (letter : ℕ → ℕ) (fl : List Bool) (ps : List ℕ) : Option (List CToken) :=
  if fl.any id ∧ (fl.zip ps) ≠ [] then
    some ((fl.zip ps).flatMap (fun p => pieceTokens (letter p.2) p.1 p.2) ++
      List.replicate ((fl.zip ps).length - 1) tensTok)
  else none

/-- The fresh tokens of a table are the tokens of its fresh read. -/
theorem freshTokensT_eq (NT : NodeTables S) (ws : WordProgram) (l s t : ℕ) :
    freshTokensT (fun c => (NT.readLetter ((ws.word c).headD (0,false))).val) (pieceFlags NT ws l s t)
        (spinePieces ws t) = (freshReadOf NT ws l s t).map CExpr.tokens := by
  unfold freshTokensT freshReadOf
  have hz : List.zipWith (freshPiece (S := S) NT.readLetter ws) (pieceFlags NT ws l s t) (spinePieces ws t) =
      (List.zip (pieceFlags NT ws l s t) (spinePieces ws t)).map fun p => freshPiece NT.readLetter ws p.1 p.2 := by
    rw [← List.map_uncurry_zip_eq_zipWith]
    rfl
  by_cases hany : (pieceFlags NT ws l s t).any id = true
  · simp only [hany, ↓reduceIte, true_and, hz]
    by_cases hnil : List.zip (pieceFlags NT ws l s t) (spinePieces ws t) = []
    · simp [hnil, tensorList]
    · simp only [ne_eq, hnil, not_false_eq_true, ↓reduceIte,
        tokens_tensorList _ (fun h => hnil (List.map_eq_nil_iff.mp h))]
      simp only [List.flatMap_map, List.length_map, tokens_freshPiece]
  · simp [hany]

/-- Taking a prefix and pairing with the entries of a list is zipping. -/
theorem take_mapIdx_getD_eq_zip {α β : Type} (d : β) : ∀ (as : List α) (bs : List β),
    (as.take bs.length).mapIdx (fun i a => (a, bs[i]?.getD d)) = as.zip bs
  | [], _ => by simp
  | _ :: _, [] => by simp
  | a :: as, b :: bs => by
      rw [List.length_cons, List.take_succ_cons, List.mapIdx_cons, List.zip_cons_cons]
      simp only [List.getElem?_cons_zero, Option.getD_some, List.getElem?_cons_succ]
      rw [take_mapIdx_getD_eq_zip d as bs]

/-- The tokens of one piece from its flag, its address and the windows, the letter read by `letterP`. -/
def pieceTokensProgram (b : ℕ) (letterP : Program (ℕ × Bool) ℕ PB NB) :
    Program ((Bool × ℕ) × List WInfo) (List CToken) (prodBitEncoding (prodBitEncoding BB NB) wIsB) TB :=
  let I := prodBitEncoding (prodBitEncoding BB NB) wIsB
  let fr : Program _ Bool I BB := (projectFirst BB NB).comp (projectFirst _ _)
  let c : Program _ ℕ I NB := (projectSecond BB NB).comp (projectFirst _ _)
  let wins : Program _ (List WInfo) I wIsB := projectSecond _ _
  let win : Program _ WInfo I WIB := (selectFramedListGetD WIB (winfo b [])).comp (c.fanout wins)
  let first : Program _ (ℕ × Bool) I PB := (optionGetD PB (0,false)).comp
    ((selectOptionalFramedList PB).comp ((constant I NB 0).fanout ((projectFirst RB _).comp win)))
  let letter : Program _ ℕ I NB := letterP.comp first
  ifProgram fr (consP (tokOn 3 (plainPort c)) (consP (tokP (constant I NB 1) letter (constant I PB (0,false))
      (constant I PB (0,false))) (consP (tokC compTok) nilProgram)))
    (consP (tokOn 3 (plainPort c)) nilProgram)

/-- Running the program `pieceTokensProgram b letterP` on `(p, wins)` returns `pieceTokens
(letterP.run (firstLetter b wins p.2)) p.1 p.2`. -/
theorem pieceTokensProgram_run (b : ℕ) (letterP : Program (ℕ × Bool) ℕ PB NB) (p : Bool × ℕ)
    (wins : List WInfo) :
    (pieceTokensProgram b letterP).run (p, wins) = pieceTokens (letterP.run (firstLetter b wins p.2)) p.1 p.2 := by
  obtain ⟨fr, c⟩ := p
  unfold pieceTokens firstLetter
  cases fr <;>
    simp [pieceTokensProgram, ifProgram_run, projectFirst_run, projectSecond_run, constant_run, selectFramedListGetD_run,
      selectOptionalFramedList_run, optionGetD_run, List.getD_eq_getElem?_getD, List.headD_eq_head?_getD,
      List.head?_eq_getElem?]

/-- The bit encoding of the input of the flag writer. -/
abbrev flagsInB : BitEncoding (ℕ × (List ℕ × List ℕ)) := prodBitEncoding NB (prodBitEncoding LNB LNB)
/-- The bit encoding of the input of the fresh read writer. -/
abbrev FreshInB : BitEncoding (WordProgram × (ℕ × (ℕ × ℕ))) := prodBitEncoding WPB (prodBitEncoding NB (prodBitEncoding NB NB))

/-- **The tokens of the readers of the fresh outputs of a table**, input `(ws, (l, (s, t)))`: the pieces of the spines
of the source and the target, the flags of the pieces by `flagsP`, the letters by `letterP` from the windows. -/
def freshTokensProgram (b : ℕ) (letterP : Program (ℕ × Bool) ℕ PB NB)
    (flagsP : Program (ℕ × (List ℕ × List ℕ)) (List Bool) flagsInB (listBitEncoding BB)) :
    Program (WordProgram × (ℕ × (ℕ × ℕ))) (Option (List CToken)) FreshInB (optionBitEncoding TB) :=
  let I := FreshInB
  let ws : Program _ WordProgram I WPB := projectFirst _ _
  let l : Program _ ℕ I NB := (projectFirst NB _).comp (projectSecond _ _)
  let s : Program _ ℕ I NB := (projectFirst NB NB).comp ((projectSecond NB _).comp (projectSecond _ _))
  let t : Program _ ℕ I NB := (projectSecond NB NB).comp ((projectSecond NB _).comp (projectSecond _ _))
  let wins : Program _ (List WInfo) I wIsB := (windowsProgram b).comp ws
  let ps : Program _ (List ℕ) I LNB := spineProgram.comp (ws.fanout t)
  let ss : Program _ (List ℕ) I LNB := spineProgram.comp (ws.fanout s)
  let fl : Program _ (List Bool) I (listBitEncoding BB) := flagsP.comp (l.fanout (ss.fanout ps))
  let pairs : Program _ (List (Bool × ℕ)) I (listBitEncoding (prodBitEncoding BB NB)) :=
    (zipFramedListsWithDefault BB NB 0).comp
      (((takeFramedList BB).comp (((lengthFramedList NB).comp ps).fanout fl)).fanout ps)
  let toks : Program _ (List CToken) I TB :=
    (flattenFramedList ctokenBits).comp ((mapFramedList (pieceTokensProgram b letterP)).comp
      ((attachRetainedToFramedList (prodBitEncoding BB NB) wIsB).comp (pairs.fanout wins)))
  let tens : Program _ (List CToken) I TB :=
    (mapFramedList (constant (prodBitEncoding BB NB) ctokenBits tensTok)).comp
      ((dropFirstFramedList (prodBitEncoding BB NB)).comp pairs)
  let any : Program _ Bool I BB := anyBoolFramedListProgram.comp fl
  let some : Program _ Bool I BB := lessThan.comp ((constant I NB 0).fanout ((lengthFramedList _).comp pairs))
  ifProgram (andP any some) ((optionSome TB).comp (appP toks tens)) (constant I _ none)

/-- **The program of the readers of the fresh outputs computes their tokens**, given the node tables' letters and
flags as programs and windows of at least one letter. -/
theorem freshTokensProgram_run {b : ℕ} (hb : 1 ≤ b) (NT : NodeTables S) (letterP : Program (ℕ × Bool) ℕ PB NB)
    (letter_run : ∀ x, letterP.run x = (NT.readLetter x).val)
    (flagsP : Program (ℕ × (List ℕ × List ℕ)) (List Bool) flagsInB (listBitEncoding BB))
    (flags_run : ∀ l ss ts, flagsP.run (l, (ss, ts)) = NT.freshFlags l ss.length ts.length)
    (ws : WordProgram) (l s t : ℕ) :
    (freshTokensProgram b letterP flagsP).run (ws, (l, (s, t))) = (freshReadOf NT ws l s t).map CExpr.tokens := by
  rw [← freshTokensT_eq]
  simp only [freshTokensProgram, ifProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    windowsProgram_run, spineProgram_run, flags_run, zipFramedListsWithDefault_run, takeFramedList_run,
    lengthFramedList_run, take_mapIdx_getD_eq_zip, andP_run, anyBoolFramedListProgram_run, foldl_or_eq_any,
    lessThan_run, constant_run, optionSome_run, appP_run, flattenFramedList_run, mapFramedList_run,
    attachRetainedToFramedList_run, List.map_map, Function.comp_def, pieceTokensProgram_run, letter_run,
    firstLetter_eq hb, dropFirstFramedList_run]
  unfold freshTokensT
  have hp : pieceFlags NT ws l s t = NT.freshFlags l (spinePieces ws s).length (spinePieces ws t).length := rfl
  rw [← hp]
  by_cases h1 : (pieceFlags NT ws l s t).any id = true <;>
    by_cases h2 : List.zip (pieceFlags NT ws l s t) (spinePieces ws t) = [] <;>
    simp [h1, h2, List.flatMap_def, List.length_pos_iff]
  refine ⟨?_, ?_⟩
  · rw [List.zip_eq_nil_iff, not_or] at h2
    exact h2
  · rw [constant_run_fun, List.map_const', List.length_zip, List.length_tail, List.length_tail]
    congr 1
    omega

end SymPlGH.Record.Direct.CompileProg
