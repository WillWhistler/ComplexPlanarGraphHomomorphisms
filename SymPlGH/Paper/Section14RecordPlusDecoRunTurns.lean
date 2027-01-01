module

public import SymPlGH.Paper.Section14RecordPlusDecoRunMain
public import SymPlGH.Paper.Section14RecordPlusEntrySlotFlowTurns

/-!
# The oracle table of the walk on `D⁺` as a program (Section 14.10, Lemma 14.47)

The oracle table of an expression (`wordTurns`) is a value at every word node, read off its token
(`turnT`, `wordTurns_tokens`): at a cup the read cup of its port, at a cap the read cup of the dual of its port, at a
transport entry the reference to its leaf of its own, nothing elsewhere. It is computed by a program on the tokens
(`wordTurnsP`), and the oracle table of the walk on the expansion of a closed record (`Record.plusTurnsR`) by
`plusTurnsRP`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity
  SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct.CompileProg (PB ifProgram ifProgram_run eraseProgram eraseProgram_run wordNodeCodeProgram
  wordNodeCodeProgram_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run natProgram natProgram_run lengthProgram
  lengthProgram_run wordLensProgram wordLensProgram_run word_length)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run isNatProgram isNatProgram_run addP addP_run tokensP tokensP_run
  DecoTok decoTokBits decoSelBits notP notP_run)

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R₀ : RecordDatum L}

/-! ## The value at a word node from its token -/

/-- **The value of the oracle table at the word node of a token** at the offset `off`. -/
def turnT (ws : WordProgram) (trL base off : ℕ) (t : CToken) : DecoSel R₀ ℕ :=
  if t.1 = 4 then cupSegs [(segNode ws base off t.2.2.1, t.2.2.1.2, off)]
  else if t.1 = 5 then cupSegs [(segNode ws base off t.2.2.1, !t.2.2.1.2, off)]
  else if t.1 = 2 then (if t.2.1 = trL then .ref (base + off) off true else .lit [])
  else .lit []

theorem turnT_nodeTok (ws : WordProgram) (trL base : ℕ) :
    ∀ (c : CExpr R₀.signature) (off o : ℕ), ∀ e ∈ wordNodesFrom c off o,
      turnT (R₀ := R₀) ws trL base e.1 (nodeTok e.2.2) = wordTurnAt ws trL base e.1 e.2.2
  | .comp f g, off, o, e, he => by
      rcases List.mem_append.mp he with h | h
      · exact turnT_nodeTok ws trL base f _ _ e h
      · exact turnT_nodeTok ws trL base g _ _ e h
  | .tensor f g, off, o, e, he => by
      rcases List.mem_append.mp he with h | h
      · exact turnT_nodeTok ws trL base f _ _ e h
      · exact turnT_nodeTok ws trL base g _ _ e h
  | .table _ _ _, _, _, e, he => by
      simp [wordNodesFrom] at he; subst he; simp [turnT, nodeTok, wordTurnAt, CExpr.tokens]
  | .identity _, _, _, e, he => by
      simp [wordNodesFrom] at he; subst he; simp [turnT, nodeTok, wordTurnAt, CExpr.tokens]
  | .cup _, _, _, e, he => by
      simp [wordNodesFrom] at he; subst he; simp [turnT, nodeTok, wordTurnAt, CExpr.tokens]
  | .cap _, _, _, e, he => by
      simp [wordNodesFrom] at he; subst he; simp [turnT, nodeTok, wordTurnAt, CExpr.tokens]
  | .occ _, _, _, e, he => by simp [wordNodesFrom] at he
  | .read _, _, _, e, he => by simp [wordNodesFrom] at he
  | .select _, _, _, e, he => by simp [wordNodesFrom] at he

/-- **The oracle table from the tokens.** -/
theorem wordTurns_tokens (ws : WordProgram) (trL base : ℕ) (c : CExpr R₀.signature) :
    wordTurns ws trL base c = (wordToksFrom c.tokens 0 0).map fun e => (e.1, turnT (R₀ := R₀) ws trL base e.1 e.2.2) := by
  rw [wordToksFrom_tokens, List.map_map]
  unfold wordTurns
  apply List.map_congr_left
  intro e he
  simp only [Function.comp_apply]
  rw [turnT_nodeTok ws trL base c 0 0 e he]

/-! ## The program -/

section Prog

open SymPlGH.Evaluation.Odd.Record.EvenProg (selWordBits)

variable {I : Type} {eI : BitEncoding I}

/-- The encoding of a token of a term over the decorated program. -/
abbrev dTB : BitEncoding (DecoTok R₀ ℕ) := decoTokBits (R := R₀) NB

/-- A token from programs of its fields. -/
abbrev dtokP {J : Type} {eJ : BitEncoding J} (t : ℕ) (i g : Program J ℕ eJ NB) (b : Program J Bool eJ BB) :
    Program J (DecoTok R₀ ℕ) eJ dTB :=
  (natProgram t).fanout ((constant eJ (selWordBits (R := R₀)) []).fanout (i.fanout (g.fanout b)))

/-- The tokens of the value of the oracle table at a word node, in its context. -/
def turnToksP (wsP : Program I WordProgram eI (listBitEncoding wordNodeBits)) (BaseP : Program I ℕ eI NB) (trL : ℕ) :
    Program (EX I) (List (DecoTok R₀ ℕ)) (EXB eI) (listBitEncoding (dTB (R₀ := R₀))) :=
  let t := exTok (eI := eI)
  let off := (projectFirst NB _).comp (entProgram wTB)
  let q := exPort (eI := eI)
  let qn := (projectFirst NB BB).comp q
  let qb := (projectSecond NB BB).comp q
  let tg := (projectFirst NB _).comp (nodeCodeProgram (getDP qn (inProgram wsP) WordNode.empty))
  let lit := ifProgram (isNatProgram tg 1) (constant _ BB true) (isNatProgram tg 2)
  let seg := ifProgram lit (ifProgram (isNatProgram (getDP qn (inProgram (wordLensProgram.comp wsP)) 0) 1) (addP (inProgram BaseP) off) qn) qn
  let litT := dtokP (R₀ := R₀) 0 (natProgram 0) (natProgram 0) (constant _ BB false)
  let catT := dtokP (R₀ := R₀) 2 (natProgram 0) (natProgram 0) (constant _ BB false)
  let segs (b : Program (EX I) Bool (EXB eI) BB) :=
    EvenProg.consP (dtokP 1 seg off (notP b)) (EvenProg.consP (dtokP 1 seg off b)
      (EvenProg.consP litT (EvenProg.consP catT (EvenProg.singleProgram catT))))
  ifProgram (isNatProgram (tagP t) 4) (segs qb)
    (ifProgram (isNatProgram (tagP t) 5) (segs (notP qb))
      (ifProgram (isNatProgram (tagP t) 2)
        (ifProgram (isNatProgram ((projectFirst NB _).comp ((projectSecond NB _).comp t)) trL)
          (EvenProg.singleProgram (dtokP 1 (addP (inProgram BaseP) off) off (constant _ BB true)))
          (EvenProg.singleProgram litT))
        (EvenProg.singleProgram litT)))

theorem turnToksP_run (wsP : Program I WordProgram eI (listBitEncoding wordNodeBits)) (BaseP : Program I ℕ eI NB)
    (trL : ℕ) (e : ℕ × ℕ × CToken) (i : I) :
    (turnToksP (R₀ := R₀) wsP BaseP trL).run (e, i) =
      (turnT (R₀ := R₀) (wsP.run i) trL (BaseP.run i) e.1 e.2.2).tokens := by
  obtain ⟨off, o, tg, k, ⟨s1, s2⟩, ⟨u1, u2⟩⟩ := e
  unfold turnToksP turnT
  simp only [ifProgram_run, isNatProgram_run, Program.comp_run, projectFirst_run, projectSecond_run, entProgram_run, exTok, exPort,
    tagP, getDP_run, inProgram_run, wordLensProgram_run, addP_run, natProgram_run, constant_run, EvenProg.consP_run,
    EvenProg.singleProgram_run, Program.fanout_run, notP_run, nodeCodeProgram, wordNodeCodeProgram_run]
  have hseg : (if (if (Direct.wordNodeCode ((wsP.run i).getD s1 WordNode.empty)).1 = 1 then true
        else decide ((Direct.wordNodeCode ((wsP.run i).getD s1 WordNode.empty)).1 = 2)) = true then
        (if (CoreProg.wordLens (wsP.run i)).getD s1 0 = 1 then BaseP.run i + off else s1) else s1) =
      segNode (wsP.run i) (BaseP.run i) off (s1, s2) := by
    unfold segNode isLitNode
    rw [word_length]
    cases (wsP.run i).getD s1 WordNode.empty with
    | letter a b => cases b <;> simp [Direct.wordNodeCode]
    | _ => simp [Direct.wordNodeCode]
  by_cases h4 : tg = 4
  · subst h4; simp [hseg, cupSegs, DecoSel.catAll, DecoSel.tokens, refTokW, nilTokW, catTokW, List.getD_eq_getElem?_getD] at hseg ⊢; exact hseg
  · by_cases h5 : tg = 5
    · subst h5; simp [hseg, cupSegs, DecoSel.catAll, DecoSel.tokens, refTokW, nilTokW, catTokW, List.getD_eq_getElem?_getD] at hseg ⊢; exact hseg
    · by_cases h2 : tg = 2
      · subst h2
        by_cases hl : k = trL <;> simp [hl, DecoSel.tokens, refTokW, nilTokW, catTokW]
      · simp [h4, h5, h2, DecoSel.tokens, nilTokW]

/-- **The value of the oracle table at a word node, in its context, as a program.** -/
def turnAtProgram (wsP : Program I WordProgram eI (listBitEncoding wordNodeBits)) (BaseP : Program I ℕ eI NB) (trL : ℕ) :
    Program (EX I) (DecoSel R₀ ℕ) (EXB eI) (decoSelBits (R := R₀) NB) :=
  Program.ofEncodedWord (decoSelBits (R := R₀) NB)
    ((encodeAsBits (listBitEncoding (dTB (R₀ := R₀)))).comp (turnToksP wsP BaseP trL))
    (fun x => turnT (R₀ := R₀) (wsP.run x.2) trL (BaseP.run x.2) x.1.1 x.1.2.2)
    fun x => by
      rw [Program.comp_run, encodeAsBits_run, turnToksP_run]
      rfl

/-- **The oracle table of an expression as a program**, from its tokens. -/
def wordTurnsP (tokP : Program I (List CToken) eI (listBitEncoding ctokenBits))
    (wsP : Program I WordProgram eI (listBitEncoding wordNodeBits)) (BaseP : Program I ℕ eI NB) (trL : ℕ) :
    Program I (List (ℕ × DecoSel R₀ ℕ)) eI (listBitEncoding (prodBitEncoding NB (decoSelBits (R := R₀) NB))) :=
  mapWithProgram (wordToksP tokP) (((projectFirst NB _).comp (entProgram wTB)).fanout (turnAtProgram wsP BaseP trL))

theorem wordTurnsP_run (tokP : Program I (List CToken) eI (listBitEncoding ctokenBits))
    (wsP : Program I WordProgram eI (listBitEncoding wordNodeBits)) (BaseP : Program I ℕ eI NB) (trL : ℕ)
    (c : CExpr R₀.signature) (i : I) (hc : tokP.run i = c.tokens) :
    (wordTurnsP (R₀ := R₀) tokP wsP BaseP trL).run i = wordTurns (wsP.run i) trL (BaseP.run i) c := by
  rw [wordTurns_tokens, wordTurnsP, mapWithProgram_run, wordToksP_run, hc]
  rfl

end Prog

/-! ## The leaves of their own of the cups, caps and table entries -/

section WX

open SymPlGH.Record.Direct.CompileProg (matePort matePort_run windowsProgram windowsProgram_run winfo windowsOf
  windowsOf_getD WInfo WIB flipL RB)

/-- **The letter of the leaf of its own of a word node, from its token.** -/
def wordExtraLetterT (ws : WordProgram) (t : CToken) : Letter :=
  if t.1 = 4 ∨ t.1 = 5 then (portWordAt ws (t.2.2.1.1, false)).headD (0, false)
  else if t.1 = 2 then (portWordAt ws t.2.2.2).headD (0, false)
  else (0, false)

theorem wordExtraLetter_nodeTok (ws : WordProgram) :
    ∀ (c : CExpr R₀.signature) (off o : ℕ), ∀ e ∈ wordNodesFrom c off o,
      wordExtraLetterT ws (nodeTok e.2.2) = wordExtraLetter ws e.2.2
  | .comp f g, off, o, e, he => by
      rcases List.mem_append.mp he with h | h
      · exact wordExtraLetter_nodeTok ws f _ _ e h
      · exact wordExtraLetter_nodeTok ws g _ _ e h
  | .tensor f g, off, o, e, he => by
      rcases List.mem_append.mp he with h | h
      · exact wordExtraLetter_nodeTok ws f _ _ e h
      · exact wordExtraLetter_nodeTok ws g _ _ e h
  | .table _ _ _, _, _, e, he => by
      simp [wordNodesFrom] at he; subst he; simp [wordExtraLetterT, nodeTok, wordExtraLetter, CExpr.tokens]
  | .identity _, _, _, e, he => by
      simp [wordNodesFrom] at he; subst he; simp [wordExtraLetterT, nodeTok, wordExtraLetter, CExpr.tokens]
  | .cup _, _, _, e, he => by
      simp [wordNodesFrom] at he; subst he; simp [wordExtraLetterT, nodeTok, wordExtraLetter, CExpr.tokens]
  | .cap _, _, _, e, he => by
      simp [wordNodesFrom] at he; subst he; simp [wordExtraLetterT, nodeTok, wordExtraLetter, CExpr.tokens]
  | .occ _, _, _, e, he => by simp [wordNodesFrom] at he
  | .read _, _, _, e, he => by simp [wordNodesFrom] at he
  | .select _, _, _, e, he => by simp [wordNodesFrom] at he

variable {I : Type} {eI : BitEncoding I} (cP : Program I (CExpr R₀.signature) eI compressBits)
  (wsP : Program I WordProgram eI (listBitEncoding wordNodeBits))
  (labP : Program (EX I) (ℕ × ℕ) (EXB eI) LabB)

/-- The window of length one of the node of the second port of a token. -/
def exWin2 : Program (EX I) WInfo (EXB eI) WIB :=
  getDP ((projectFirst NB BB).comp ((projectSecond PB PB).comp ((projectSecond NB _).comp
    ((projectSecond NB _).comp (exTok (eI := eI)))))) (inProgram ((windowsProgram 1).comp wsP)) (winfo 1 [])

theorem exWin2_run (i : I) (e : ℕ × ℕ × CToken) :
    (exWin2 wsP).run (e, i) = winfo 1 ((wsP.run i).word e.2.2.2.2.2.1) := by
  simp only [exWin2, getDP_run, Program.comp_run, projectFirst_run, projectSecond_run, entProgram_run, inProgram_run,
    windowsProgram_run, exTok]
  exact windowsOf_getD 1 _ _

/-- **The letter of the leaf of its own of a word node, in its context, as a program.** -/
def wordExLetterP : Program (EX I) Letter (EXB eI) PB :=
  ifProgram (orB (isNatProgram (tagP exTok) 4) (isNatProgram (tagP exTok) 5))
    (getDP (natProgram 0) ((projectFirst RB _).comp (exWin wsP)) (0, false))
    (ifProgram (isNatProgram (tagP exTok) 2)
      (ifProgram ((projectSecond NB BB).comp ((projectSecond PB PB).comp ((projectSecond NB _).comp
          ((projectSecond NB _).comp (exTok (eI := eI))))))
        (getDP (natProgram 0) ((mapFramedList matePort).comp ((projectFirst RB BB).comp ((projectSecond RB _).comp
          (exWin2 wsP)))) (0, false))
        (getDP (natProgram 0) ((projectFirst RB _).comp (exWin2 wsP)) (0, false)))
      (constant _ PB (0, false)))

theorem headD_dual (w : Word) (d : Letter) (hd : d = (0, false)) :
    ((w.reverse.take 1).map flipL).headD d = (WordNode.dualWord w).headD d := by
  subst hd
  rw [CompileProg.dualWord_eq]
  cases w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a => simp

theorem wordExLetterP_run (i : I) (e : ℕ × ℕ × CToken) :
    (wordExLetterP wsP).run (e, i) = wordExtraLetterT (wsP.run i) e.2.2 := by
  obtain ⟨off, o, tg, k, ⟨s1, s2⟩, ⟨u1, u2⟩⟩ := e
  unfold wordExLetterP wordExtraLetterT
  simp only [ifProgram_run, orB, isNatProgram_run, getDP_run, Program.comp_run, exWin_run, exWin2_run, projectFirst_run,
    projectSecond_run, entProgram_run, natProgram_run, constant_run, mapFramedList_run, exPort, exTok, tagP, winfo,
    getD_zero_headD]
  by_cases h45 : tg = 4 ∨ tg = 5
  · rcases h45 with h | h <;> subst h <;> simp [portWordAt] <;> cases (wsP.run i).word s1 <;> rfl
  · have h4 : tg ≠ 4 := fun h => h45 (Or.inl h)
    have h5 : tg ≠ 5 := fun h => h45 (Or.inr h)
    by_cases h2 : tg = 2
    · subst h2
      cases u2
      · simp [portWordAt]; cases (wsP.run i).word u1 <;> rfl
      · simp only [decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, Bool.or_false, if_true, portWordAt,
          show (2 : ℕ) ≠ 4 by decide, show (2 : ℕ) ≠ 5 by decide, or_self]
        rw [← headD_dual _ _ rfl, List.map_congr_left (fun p _ => matePort_flip p)]
    · simp [h4, h5, h2]

/-- **The leaves of their own of the cups, caps and table entries, as a program**, labelled by `labP`. -/
def wordExtrasP : Program I DecoProgram eI decoProgramBits :=
  mapWithProgram (wordToksP ((tokensP (R := R₀)).comp cP)) (letterNP (wordExLetterP wsP) labP)

theorem wordExtrasP_run (i : I) (lab : NodeLab R₀)
    (hlab : ∀ e ∈ wordNodesFrom (cP.run i) 0 0, labP.run ((e.1, e.2.1, nodeTok e.2.2), i) = lab e) :
    (wordExtrasP cP wsP labP).run i = wordExtras (wsP.run i) lab (cP.run i) := by
  unfold wordExtrasP wordExtras
  rw [mapWithProgram_run, wordToksP_run, Program.comp_run, tokensP_run, wordToksFrom_tokens, List.map_map]
  apply List.map_congr_left
  intro e he
  simp only [Function.comp_apply, letterNP_run, wordExLetterP_run]
  rw [wordExtraLetter_nodeTok (wsP.run i) (cP.run i) 0 0 e he, hlab e he]

end WX

/-! ## The marks of the variables -/

section Marks

variable {n : ℕ} {S : CouponSignature n}

theorem countP_var_letterToks (ls : List (Fin n)) : (ls.map CExpr.letterTok).countP isVarTok = ls.length := by
  induction ls with
  | nil => rfl
  | cons a ls ih => simp [List.countP_cons, ih, isVarTok, CExpr.letterTok]

/-- **The number of variables of an expression is the number of its tokens of variables.** -/
theorem length_varKinds_tokens : ∀ c : CExpr S, (SymPlGH.Record.Direct.CExpr.varKinds c).length =
    c.tokens.countP isVarTok
  | .comp f g => by
      simp [SymPlGH.Record.Direct.CExpr.varKinds, CExpr.tokens, length_varKinds_tokens f, length_varKinds_tokens g,
        isVarTok]
  | .tensor f g => by
      simp [SymPlGH.Record.Direct.CExpr.varKinds, CExpr.tokens, length_varKinds_tokens f, length_varKinds_tokens g,
        isVarTok]
  | .select ls => by
      simp only [SymPlGH.Record.Direct.CExpr.varKinds, CExpr.tokens, List.countP_cons, countP_var_letterToks,
        List.length_map]
      simp [isVarTok]
  | .occ _ => by simp [SymPlGH.Record.Direct.CExpr.varKinds, CExpr.tokens, isVarTok]
  | .read _ => by simp [SymPlGH.Record.Direct.CExpr.varKinds, CExpr.tokens, isVarTok]
  | .table _ _ _ => by simp [SymPlGH.Record.Direct.CExpr.varKinds, CExpr.tokens, isVarTok]
  | .identity _ => by simp [SymPlGH.Record.Direct.CExpr.varKinds, CExpr.tokens, isVarTok]
  | .cup _ => by simp [SymPlGH.Record.Direct.CExpr.varKinds, CExpr.tokens, isVarTok]
  | .cap _ => by simp [SymPlGH.Record.Direct.CExpr.varKinds, CExpr.tokens, isVarTok]

variable {I : Type} {eI : BitEncoding I} (tokP : Program I (List CToken) eI (listBitEncoding ctokenBits))

/-- The number of tokens of variables, as a program. -/
def varCountProgram : Program I ℕ eI NB :=
  naturalListSum.comp (mapWithProgram tokP
    (ifProgram (orB (isNatProgram (tagP (entProgram ctokenBits)) 0) (orB (isNatProgram (tagP (entProgram ctokenBits)) 1)
      (isNatProgram (tagP (entProgram ctokenBits)) 7))) (natProgram 1) (natProgram 0)))

theorem varCountProgram_run (c : CExpr S) (i : I) (hc : tokP.run i = c.tokens) :
    (varCountProgram tokP).run i = (SymPlGH.Record.Direct.CExpr.varKinds c).length := by
  rw [length_varKinds_tokens, countProgram_eq_sum, varCountProgram, Program.comp_run, naturalListSum_run, mapWithProgram_run, hc]
  congr 1
  apply List.map_congr_left
  intro t _
  simp only [ifProgram_run, orB, isNatProgram_run, tagP, Program.comp_run, projectFirst_run, entProgram_run, constant_run, natProgram_run,
    isVarTok]
  by_cases h0 : t.1 = 0 <;> by_cases h1 : t.1 = 1 <;> by_cases h7 : t.1 = 7 <;> simp [h0, h1, h7]

/-- **The marks of the first `N` variables, as a program**, from a list at least `N` long. -/
def varMarksP {A : Type} {eA : BitEncoding A} (nP : Program I ℕ eI NB) (wP : Program I (List A) eI (listBitEncoding eA)) :
    Program I (List ((ℕ × ℕ) × ℕ)) eI (listBitEncoding (prodBitEncoding (prodBitEncoding NB NB) NB)) :=
  mapWithProgram ((framedPrefixRange eA).comp (nP.fanout wP))
    (((entProgram NB).fanout (natProgram 0)).fanout (entProgram NB))

theorem varMarksP_run {A : Type} {eA : BitEncoding A} (nP : Program I ℕ eI NB)
    (wP : Program I (List A) eI (listBitEncoding eA)) (i : I) (h : nP.run i ≤ (wP.run i).length) :
    (varMarksP nP wP).run i = varMarks (nP.run i) := by
  simp [varMarksP, varMarks, Nat.min_eq_left h]

end Marks

/-! ## The oracle table of the walk on `D⁺` -/

section Plus

variable {P : PlusData} (Cat : PlusCatalogue P) (wl : ℕ → Word) (K : RecordKit)
  (withCP : Program Record (CExpr P.R.signature) recordData compressBits)
  (flLetterP : Program Letter Word PB (listBitEncoding PB))

/-- **The oracle table of the walk on the expansion of a record, as a program.** -/
def plusTurnsRP : Program Record (List (ℕ × DecoSel P.R ℕ)) recordData
    (listBitEncoding (prodBitEncoding NB (decoSelBits (R := P.R) NB))) :=
  wordTurnsP ((tokensP (R := P.R)).comp withCP) (plusWsRP Cat flLetterP) (lengthProgram (plusWsRP Cat flLetterP))
    Cat.transLabel

/-- **The program prints the oracle table of the walk on the expansion of a closed record** (`Record.plusTurnsR`). -/
theorem plusTurnsRP_run (r : Record)
    (hwith : withCP.run r = (Record.plusWith Cat (Record.runStarts Cat K r) K r).2)
    (hfl : ∀ a, flLetterP.run a = flatLetter wl a) (hflat : Cat.flat r.program = flatD wl r.program) :
    (plusTurnsRP Cat withCP flLetterP).run r = Record.plusTurnsR Cat wl K r := by
  have hws : (plusWsRP Cat flLetterP).run r = Cat.plusProgram r.program := by
    rw [plusWsRP, Program.comp_run, eraseProgram_run,
      plusDecoP_runG Cat wl flLetterP (natProgram 0) hfl r (fun _ _ => 0) (fun _ _ _ _ => by simp [natProgram_run]) hflat,
      eraseDecorated_plusDeco Cat wl _ r.program hflat]
  have hlen : (Record.plusDecoProgram Cat wl K r).length = (Cat.plusProgram r.program).length := by
    rw [← eraseDecorated_recordPlusDeco Cat wl K r hflat, eraseDecorated, List.length_mapIdx]
  unfold plusTurnsRP Record.plusTurnsR
  rw [wordTurnsP_run _ _ _ _ (Record.plusD Cat K r) r (by simp [hwith]), lengthProgram_run, hws, hlen]

/-- **The marks of the variables of the expansion `D⁺` of a record, as a program.** -/
def plusMarksP : Program Record (List ((ℕ × ℕ) × ℕ)) recordData
    (listBitEncoding (prodBitEncoding (prodBitEncoding NB NB) NB)) :=
  varMarksP (varCountProgram ((tokensP (R := P.R)).comp withCP)) ((tokensP (R := P.R)).comp withCP)

/-- **The program prints the marks of the variables of `D⁺`**: the label `(v, 0)` names the variable `v`, for every
variable of the expansion. -/
theorem plusMarksP_run (r : Record)
    (hwith : withCP.run r = (Record.plusWith Cat (Record.runStarts Cat K r) K r).2) :
    (plusMarksP withCP).run r =
      varMarks (SymPlGH.Record.Direct.CExpr.varKinds (Record.plusD Cat K r)).length := by
  have hc : ((tokensP (R := P.R)).comp withCP).run r = (Record.plusD Cat K r).tokens := by simp [hwith]
  rw [plusMarksP, varMarksP_run, varCountProgram_run _ (Record.plusD Cat K r) r hc]
  rw [varCountProgram_run _ (Record.plusD Cat K r) r hc, length_varKinds_tokens, hc]
  exact List.countP_le_length

end Plus

end SymPlGH.Paper.Section14Record
