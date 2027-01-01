module

public import SymPlGH.Paper.Section14RecordPlusDecoRunFlat
public import SymPlGH.Paper.Section14RecordPlusEntryDecoTurns

/-!
# The decorated program of the walk on `D⁺` as a program (Section 14.10, Lemma 14.47)

The word nodes of a compressed expression, with their offsets and the numbers of their leaves (`wordNodesFrom`), are
read off its postfix tokens: the tokens of the tables, identities, cups and caps, each with the numbers of such tokens
and of the tokens of leaves before it (`wordToksFrom_tokens`). The leaves of their own of the word nodes
(`extrasOf`) are then a map over these tokens, their letters read off the windows of length one of the words of the
program (`extrasP`). The decorated program of the walk on the expansion of a closed record (`Record.plusP0`) is the
decorated program of the expansion followed by these leaves (`plusP0P`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity
  SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct.CompileProg (TB RB PB ifProgram ifProgram_run andP andP_run matePort matePort_run eraseProgram
  eraseProgram_run windowsProgram windowsProgram_run WInfo WIB wIsB winfo windowsOf windowsOf_getD flipL)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run natProgram natProgram_run lengthProgram
  lengthProgram_run flatMapWithProgram flatMapWithProgram_run enumProgram enumProgram_run takeP takeP_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (appP appP_run singleProgram singleProgram_run addP addP_run getDP getDP_run
  isNatProgram isNatProgram_run leP leP_run tokensP tokensP_run)

/-! ## The word nodes from the tokens -/

section Toks

variable {n : ℕ} {S : CouponSignature n}

/-- A token of a word node: a table, an identity, a cup or a cap. -/
def isWordTok (t : CToken) : Bool := decide (2 ≤ t.1 ∧ t.1 ≤ 5)

/-- A token of a leaf. -/
def isLeafTok (t : CToken) : Bool := decide (t.1 ≤ 6)

/-- **The tokens of the word nodes** of a list of tokens, from the offset `off` and the leaf `o`. -/
def wordToksFrom : List CToken → ℕ → ℕ → List (ℕ × ℕ × CToken)
  | [], _, _ => []
  | t :: ts, off, o => (if isWordTok t then [(off, o, t)] else []) ++
      wordToksFrom ts (off + if isWordTok t then 1 else 0) (o + if isLeafTok t then 1 else 0)

theorem wordToksFrom_append : ∀ (a b : List CToken) (off o : ℕ),
    wordToksFrom (a ++ b) off o = wordToksFrom a off o ++ wordToksFrom b (off + a.countP isWordTok)
      (o + a.countP isLeafTok)
  | [], b, off, o => by simp [wordToksFrom]
  | t :: a, b, off, o => by
      rw [List.cons_append, wordToksFrom, wordToksFrom, wordToksFrom_append a b, List.append_assoc,
        List.countP_cons, List.countP_cons]
      have e1 : off + (if isWordTok t then 1 else 0) + a.countP isWordTok =
          off + (a.countP isWordTok + if isWordTok t then 1 else 0) := by omega
      have e2 : o + (if isLeafTok t then 1 else 0) + a.countP isLeafTok =
          o + (a.countP isLeafTok + if isLeafTok t then 1 else 0) := by omega
      rw [e1, e2]

theorem countP_letterToks (ls : List (Fin n)) (p : CToken → Bool) (h : p (7, 0, (0, false), (0, false)) = false)
    (hp : ∀ k : ℕ, p (7, k, (0, false), (0, false)) = p (7, 0, (0, false), (0, false))) :
    (ls.map CExpr.letterTok).countP p = 0 := by
  induction ls with
  | nil => rfl
  | cons a ls ih => simp [List.countP_cons, ih, hp, h]

theorem countP_word_tokens : ∀ c : CExpr S, c.tokens.countP isWordTok = nWord c
  | .comp f g => by simp [CExpr.tokens, nWord, countP_word_tokens f, countP_word_tokens g, isWordTok]
  | .tensor f g => by simp [CExpr.tokens, nWord, countP_word_tokens f, countP_word_tokens g, isWordTok]
  | .select ls => by
      simp only [CExpr.tokens, List.countP_cons, nWord]
      rw [countP_letterToks ls isWordTok (by decide) (fun _ => rfl)]
      decide
  | .occ _ => rfl
  | .read _ => rfl
  | .table _ _ _ => rfl
  | .identity _ => rfl
  | .cup _ => rfl
  | .cap _ => rfl

theorem countP_leaf_tokens : ∀ c : CExpr S, c.tokens.countP isLeafTok = leafCount c
  | .comp f g => by simp [CExpr.tokens, leafCount, countP_leaf_tokens f, countP_leaf_tokens g, isLeafTok]
  | .tensor f g => by simp [CExpr.tokens, leafCount, countP_leaf_tokens f, countP_leaf_tokens g, isLeafTok]
  | .select ls => by
      simp only [CExpr.tokens, List.countP_cons, leafCount]
      rw [countP_letterToks ls isLeafTok (by decide) (fun _ => rfl)]
      decide
  | .occ _ => rfl
  | .read _ => rfl
  | .table _ _ _ => rfl
  | .identity _ => rfl
  | .cup _ => rfl
  | .cap _ => rfl

theorem wordToksFrom_letterToks (ls : List (Fin n)) (off o : ℕ) :
    wordToksFrom (ls.map CExpr.letterTok) off o = [] := by
  induction ls generalizing off o with
  | nil => rfl
  | cons a ls ih => simp [wordToksFrom, ih, isWordTok, isLeafTok]

/-- The token of a word node. -/
def nodeTok (c : CExpr S) : CToken := c.tokens.headD (0, 0, (0, false), (0, false))

/-- **The word nodes from the tokens**: the tokens of the word nodes of an expression are those of its word nodes,
with their offsets and the numbers of their leaves. -/
theorem wordToksFrom_tokens : ∀ (c : CExpr S) (off o : ℕ),
    wordToksFrom c.tokens off o = (wordNodesFrom c off o).map fun e => (e.1, e.2.1, nodeTok e.2.2)
  | .comp f g, off, o => by
      rw [CExpr.tokens, wordToksFrom_append, wordToksFrom_append, wordToksFrom_tokens f, wordToksFrom_tokens g,
        countP_word_tokens, countP_leaf_tokens]
      simp [wordNodesFrom, wordToksFrom, isWordTok]
  | .tensor f g, off, o => by
      rw [CExpr.tokens, wordToksFrom_append, wordToksFrom_append, wordToksFrom_tokens f, wordToksFrom_tokens g,
        countP_word_tokens, countP_leaf_tokens]
      simp [wordNodesFrom, wordToksFrom, isWordTok]
  | .select ls, off, o => by
      simp [CExpr.tokens, wordToksFrom, wordNodesFrom, isWordTok, wordToksFrom_letterToks]
  | .occ _, _, _ => by simp [CExpr.tokens, wordToksFrom, wordNodesFrom, isWordTok]
  | .read _, _, _ => by simp [CExpr.tokens, wordToksFrom, wordNodesFrom, isWordTok]
  | .table _ _ _, _, _ => by simp [CExpr.tokens, wordToksFrom, wordNodesFrom, isWordTok, nodeTok]
  | .identity _, _, _ => by simp [CExpr.tokens, wordToksFrom, wordNodesFrom, isWordTok, nodeTok]
  | .cup _, _, _ => by simp [CExpr.tokens, wordToksFrom, wordNodesFrom, isWordTok, nodeTok]
  | .cap _, _, _ => by simp [CExpr.tokens, wordToksFrom, wordNodesFrom, isWordTok, nodeTok]

theorem countProgram_eq_sum (p : CToken → Bool) : ∀ l : List CToken, l.countP p = (l.map fun t => if p t then 1 else 0).sum
  | [] => rfl
  | t :: l => by
      rw [List.countP_cons, countProgram_eq_sum p l, List.map_cons, List.sum_cons]
      split <;> omega

/-- **The tokens of the word nodes, in closed form.** -/
theorem wordToksFrom_eq : ∀ (ts : List CToken) (off o : ℕ),
    wordToksFrom ts off o = (ts.mapIdx fun j t => (j, t)).flatMap fun p =>
      if isWordTok p.2 then [(off + (ts.take p.1).countP isWordTok, o + (ts.take p.1).countP isLeafTok, p.2)] else []
  | [], _, _ => rfl
  | t :: ts, off, o => by
      rw [wordToksFrom, wordToksFrom_eq ts, List.mapIdx_cons, List.flatMap_cons]
      refine congrArg₂ (· ++ ·) (by simp) ?_
      rw [flatMap_mapIdx_pair, List.flatMap_def, map_mapIdx']
      congr 1
      apply List.ext_getElem
      · simp
      · intro j h1 h2
        simp only [List.getElem_mapIdx, List.take_succ_cons, List.countP_cons]
        have hj : j < ts.length := by simpa using h1
        by_cases hw : isWordTok ts[j] <;> by_cases ht : isWordTok t <;> by_cases hl : isLeafTok t <;>
          simp [hw, ht, hl] <;> omega

end Toks

/-! ## The tokens of the word nodes as a program -/

section TokProg

variable {I : Type} {eI : BitEncoding I} (ts : Program I (List CToken) eI (listBitEncoding ctokenBits))

/-- The encoding of a word node by its token. -/
abbrev wTB : BitEncoding (ℕ × ℕ × CToken) := prodBitEncoding NB (prodBitEncoding NB ctokenBits)

/-- The tag of a token. -/
abbrev tagP {J : Type} {eJ : BitEncoding J} (t : Program J CToken eJ ctokenBits) : Program J ℕ eJ NB :=
  (projectFirst NB _).comp t

/-- A test of a token as a program. -/
abbrev isWordTokP {J : Type} {eJ : BitEncoding J} (t : Program J CToken eJ ctokenBits) : Program J Bool eJ BB :=
  andP (leP (natProgram 2) (tagP t)) (leP (tagP t) (natProgram 5))

/-- A test of a token as a program. -/
abbrev isLeafTokP {J : Type} {eJ : BitEncoding J} (t : Program J CToken eJ ctokenBits) : Program J Bool eJ BB :=
  leP (tagP t) (natProgram 6)

@[simp] theorem isWordTokP_run {J : Type} {eJ : BitEncoding J} (t : Program J CToken eJ ctokenBits) (j : J) :
    (isWordTokP t).run j = isWordTok (t.run j) := by
  simp [isWordTokP, isWordTok, tagP]

@[simp] theorem isLeafTokP_run {J : Type} {eJ : BitEncoding J} (t : Program J CToken eJ ctokenBits) (j : J) :
    (isLeafTokP t).run j = isLeafTok (t.run j) := by
  simp [isLeafTokP, isLeafTok, tagP]

/-- The number of the tokens before a position that pass a test. -/
abbrev countBeforeProgram (test : Program (CToken × ((ℕ × CToken) × I)) Bool
    (prodBitEncoding ctokenBits (prodBitEncoding (prodBitEncoding NB ctokenBits) eI)) BB) :
    Program ((ℕ × CToken) × I) ℕ (prodBitEncoding (prodBitEncoding NB ctokenBits) eI) NB :=
  naturalListSum.comp (mapWithProgram (takeP ((projectFirst NB ctokenBits).comp (entProgram _)) (inProgram ts))
    (ifProgram test (natProgram 1) (natProgram 0)))

/-- **The tokens of the word nodes as a program**, with their offsets and the numbers of their leaves. -/
def wordToksP : Program I (List (ℕ × ℕ × CToken)) eI (listBitEncoding wTB) :=
  flatMapWithProgram (enumProgram ts)
    (ifProgram (isWordTokP ((projectSecond NB ctokenBits).comp (entProgram _)))
      (singleProgram ((countBeforeProgram ts (isWordTokP (entProgram _))).fanout ((countBeforeProgram ts (isLeafTokP (entProgram _))).fanout
        ((projectSecond NB ctokenBits).comp (entProgram _)))))
      (constant _ (listBitEncoding wTB) []))

theorem wordToksP_run (i : I) : (wordToksP ts).run i = wordToksFrom (ts.run i) 0 0 := by
  rw [wordToksFrom_eq]
  simp only [wordToksP, flatMapWithProgram_run, enumProgram_run]
  congr 1
  funext p
  simp only [ifProgram_run, isWordTokP_run, Program.comp_run, projectSecond_run, entProgram_run]
  split
  · simp [countBeforeProgram, singleProgram_run, countProgram_eq_sum, List.map_take, isWordTok, isLeafTok]
  · simp [constant_run]

end TokProg

/-! ## The leaves of their own of the word nodes -/

/-- **The letter of the leaf of its own of a word node, from its token.** -/
def extraLetterT (ws : WordProgram) (t : CToken) : Letter :=
  if t.1 = 4 then (portWordAt ws (t.2.2.1.1, false)).headD (0, false)
  else if t.1 = 2 then (portWordAt ws t.2.2.1).getLastD (0, false)
  else (0, false)

theorem extraLetter_nodeTok {L : PlanarCounting.Statement.ExactFieldPresentation}
    {R₀ : SymPlGH.Evaluation.Odd.Record.RecordDatum L} (ws : WordProgram) :
    ∀ (c : CExpr R₀.signature) (off o : ℕ), ∀ e ∈ wordNodesFrom c off o,
      extraLetterT ws (nodeTok e.2.2) = extraLetter ws e.2.2
  | .comp f g, off, o, e, he => by
      rcases List.mem_append.mp he with h | h
      · exact extraLetter_nodeTok ws f _ _ e h
      · exact extraLetter_nodeTok ws g _ _ e h
  | .tensor f g, off, o, e, he => by
      rcases List.mem_append.mp he with h | h
      · exact extraLetter_nodeTok ws f _ _ e h
      · exact extraLetter_nodeTok ws g _ _ e h
  | .table _ _ _, _, _, e, he => by
      simp [wordNodesFrom] at he; subst he; simp [extraLetterT, nodeTok, extraLetter, CExpr.tokens]
  | .identity _, _, _, e, he => by
      simp [wordNodesFrom] at he; subst he; simp [extraLetterT, nodeTok, extraLetter, CExpr.tokens]
  | .cup _, _, _, e, he => by
      simp [wordNodesFrom] at he; subst he; simp [extraLetterT, nodeTok, extraLetter, CExpr.tokens]
  | .cap _, _, _, e, he => by
      simp [wordNodesFrom] at he; subst he; simp [extraLetterT, nodeTok, extraLetter, CExpr.tokens]
  | .occ _, _, _, e, he => by simp [wordNodesFrom] at he
  | .read _, _, _, e, he => by simp [wordNodesFrom] at he
  | .select _, _, _, e, he => by simp [wordNodesFrom] at he

/-! ## The leaves of their own as a program -/

section ExtrasProg

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R₀ : SymPlGH.Evaluation.Odd.Record.RecordDatum L}
  {I : Type} {eI : BitEncoding I}
  (cP : Program I (CExpr R₀.signature) eI compressBits) (wsP : Program I WordProgram eI (listBitEncoding wordNodeBits))
  (xlabP : Program (ℕ × I) ℕ (prodBitEncoding NB eI) NB)

/-- The label of the leaf of its own of a word node from its token and the number of its leaf. -/
def extraLabT (xlab : ℕ → ℕ) (t : CToken) (o : ℕ) : ℕ × ℕ := if t.1 = 2 then (0, 1) else (xlab o, 0)

theorem headD_take_one (w : Word) (d : Letter) : (w.take 1).headD d = w.headD d := by
  cases w <;> rfl

theorem getLastD_eq_rev (w : Word) (d : Letter) : (w.reverse.take 1).headD d = w.getLastD d := by
  rw [headD_take_one, List.headD_eq_head?_getD, List.head?_reverse, List.getLastD_eq_getLast?]

theorem getLastD_dual (w : Word) (d : Letter) (hd : d = (0, false)) :
    ((w.take 1).map flipL).headD d = (WordNode.dualWord w).getLastD d := by
  subst hd
  rw [CompileProg.dualWord_eq]
  cases w with
  | nil => rfl
  | cons a w =>
      simp [List.getLast?_reverse]

/-- The context of a word node. -/
abbrev EX (I : Type) : Type := (ℕ × ℕ × CToken) × I

/-- The encoding of the context of a word node. -/
abbrev EXB (eI : BitEncoding I) : BitEncoding (EX I) := prodBitEncoding wTB eI

/-- The token of the context. -/
abbrev exTok : Program (EX I) CToken (EXB eI) ctokenBits :=
  (projectSecond NB ctokenBits).comp ((projectSecond NB _).comp (entProgram _))

/-- The port of the token. -/
abbrev exPort : Program (EX I) (ℕ × Bool) (EXB eI) PB :=
  (projectFirst PB PB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp (exTok (eI := eI))))

/-- The window of length one of the node of the port. -/
def exWin : Program (EX I) WInfo (EXB eI) WIB :=
  getDP ((projectFirst NB BB).comp exPort) (inProgram ((windowsProgram 1).comp wsP)) (winfo 1 [])

/-- **The letter of the leaf of its own** in the context of a word node. -/
def exLetterP : Program (EX I) Letter (EXB eI) PB :=
  ifProgram (isNatProgram (tagP exTok) 4) (getDP (natProgram 0) ((projectFirst RB _).comp (exWin wsP)) (0, false))
    (ifProgram (isNatProgram (tagP exTok) 2)
      (ifProgram ((projectSecond NB BB).comp exPort)
        (getDP (natProgram 0) ((mapFramedList matePort).comp ((projectFirst RB _).comp (exWin wsP))) (0, false))
        (getDP (natProgram 0) ((projectFirst RB BB).comp ((projectSecond RB _).comp (exWin wsP))) (0, false)))
      (constant _ PB (0, false)))

/-- **The label of the leaf of its own** in the context of a word node. -/
def exLabP : Program (EX I) (ℕ × ℕ) (EXB eI) LabB :=
  ifProgram (isNatProgram (tagP exTok) 2) (constant _ LabB (0, 1))
    ((xlabP.comp (((projectFirst NB _).comp ((projectSecond NB _).comp (entProgram _))).fanout (projectSecond _ eI))).fanout
      (natProgram 0))

/-- **The leaves of their own of the word nodes as a program.** -/
def extrasP : Program I DecoProgram eI decoProgramBits :=
  mapWithProgram (wordToksP ((tokensP (R := R₀)).comp cP)) (letterNP (exLetterP wsP) (exLabP xlabP))

theorem getD_zero_headD (w : Word) (d : Letter) : w.getD 0 d = w.headD d := by
  cases w <;> rfl

theorem exWin_run (i : I) (e : ℕ × ℕ × CToken) :
    (exWin wsP).run (e, i) = winfo 1 ((wsP.run i).word e.2.2.2.2.1.1) := by
  simp only [exWin, getDP_run, Program.comp_run, projectFirst_run, projectSecond_run, entProgram_run, inProgram_run,
    windowsProgram_run, exPort, exTok]
  exact windowsOf_getD 1 _ _

theorem matePort_flip (p : ℕ × Bool) : matePort.run p = flipL p := by
  rw [matePort_run]

theorem exLetterP_run (i : I) (e : ℕ × ℕ × CToken) :
    (exLetterP wsP).run (e, i) = extraLetterT (wsP.run i) e.2.2 := by
  unfold exLetterP extraLetterT
  simp only [ifProgram_run, isNatProgram_run, getDP_run, Program.comp_run, exWin_run, projectFirst_run, projectSecond_run,
    entProgram_run, natProgram_run, constant_run, mapFramedList_run, exPort, exTok, tagP, winfo, getD_zero_headD]
  by_cases h4 : e.2.2.1 = 4
  · simp (config := { decide := true }) only [h4, decide_true, ite_true, portWordAt, Bool.false_eq_true,
      ite_false]
    exact headD_take_one _ _
  · by_cases h2 : e.2.2.1 = 2
    · simp (config := { decide := true }) only [h4, h2, decide_true, decide_false, ite_true, ite_false,
        Bool.false_eq_true]
      cases hb : e.2.2.2.2.1.2
      · simp only [portWordAt, hb, Bool.false_eq_true, ite_false]
        exact getLastD_eq_rev _ _
      · simp only [portWordAt, hb, ite_true]
        rw [← getLastD_dual _ _ rfl, List.map_congr_left (fun p _ => matePort_flip p)]
    · simp (config := { decide := true }) only [h4, h2, decide_false, ite_false, Bool.false_eq_true]

theorem exLabP_run (i : I) (e : ℕ × ℕ × CToken) :
    (exLabP xlabP).run (e, i) = extraLabT (fun o => xlabP.run (o, i)) e.2.2 e.2.1 := by
  unfold exLabP extraLabT
  by_cases h2 : e.2.2.1 = 2 <;> simp [h2, constant_run]

theorem extraLab_nodeTok (xlab : ℕ → ℕ) :
    ∀ (c : CExpr R₀.signature) (off o : ℕ), ∀ e ∈ wordNodesFrom c off o,
      extraLabT xlab (nodeTok e.2.2) e.2.1 =
        (match e.2.2 with | .table _ _ _ => ((0 : ℕ), (1 : ℕ)) | _ => (xlab e.2.1, 0))
  | .comp f g, off, o, e, he => by
      rcases List.mem_append.mp he with h | h
      · exact extraLab_nodeTok xlab f _ _ e h
      · exact extraLab_nodeTok xlab g _ _ e h
  | .tensor f g, off, o, e, he => by
      rcases List.mem_append.mp he with h | h
      · exact extraLab_nodeTok xlab f _ _ e h
      · exact extraLab_nodeTok xlab g _ _ e h
  | .table _ _ _, _, _, e, he => by
      simp [wordNodesFrom] at he; subst he; simp [extraLabT, nodeTok, CExpr.tokens]
  | .identity _, _, _, e, he => by
      simp [wordNodesFrom] at he; subst he; simp [extraLabT, nodeTok, CExpr.tokens]
  | .cup _, _, _, e, he => by
      simp [wordNodesFrom] at he; subst he; simp [extraLabT, nodeTok, CExpr.tokens]
  | .cap _, _, _, e, he => by
      simp [wordNodesFrom] at he; subst he; simp [extraLabT, nodeTok, CExpr.tokens]
  | .occ _, _, _, e, he => by simp [wordNodesFrom] at he
  | .read _, _, _, e, he => by simp [wordNodesFrom] at he
  | .select _, _, _, e, he => by simp [wordNodesFrom] at he

/-- **The program prints the leaves of their own of the word nodes**, labelled at a table entry by `(0, 1)` and
elsewhere by the variable `xlab o` of the leaf `o`. -/
theorem extrasP_run (i : I) :
    (extrasP cP wsP xlabP).run i = extrasOf (wsP.run i)
      (fun e => match e.2.2 with | .table _ _ _ => (0, 1) | _ => (xlabP.run (e.2.1, i), 0)) (cP.run i) := by
  unfold extrasP extrasOf
  rw [mapWithProgram_run, wordToksP_run, Program.comp_run, tokensP_run, wordToksFrom_tokens, List.map_map]
  apply List.map_congr_left
  intro e he
  simp only [Function.comp_apply, letterNP_run, exLetterP_run, exLabP_run]
  rw [extraLetter_nodeTok (wsP.run i) (cP.run i) 0 0 e he,
    extraLab_nodeTok (fun o => xlabP.run (o, i)) (cP.run i) 0 0 e he]

end ExtrasProg

end SymPlGH.Paper.Section14Record
