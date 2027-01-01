module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivDecoTurns
public import SymPlGH.Paper.Section14RecordPlusDecoRunTurns
public import SymPlGH.Even.Direct.Route.RouteNormP
public import SymPlGH.Paper.Section14RecordPlusRunsChainOcc

/-!
# The oracle table of the evaluation expression as a program (Section 14.10, Lemma 14.47; Lemma 14.37)

The value of the oracle table of the evaluation expression at a word node is read off its token (`privTurnT`,
`privTurnT_nodeTok`), and so is the table (`privTurns_tokens`). Its tokens are a program in the context of the word
node (`privTurnToksP`): a cup as in `D⁺`, a cap with the test of its rail word on the window of its port, a transport
entry its leaf of its own, a strip the two runs of the word read at its decoration node, a leaf the letters of the copy of its target. So the oracle table is a program (`privTurnsP`, `privTurnsP_run`), when the cap words longer than the
windows are no rail words and the targets of the leaves fit the windows.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity
  SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct.CompileProg (PB ifProgram ifProgram_run wordNodeCodeProgram wordNodeCodeProgram_run)

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R₀ : RecordDatum L}

/-! ## The value at a word node from its token -/

section Tok

variable (ws : WordProgram) (rail : Letter → Bool) (trL : ℕ) (slL dlL : ℕ → Bool) (cb : ℕ → ℕ)

/-- The length of the word `Y` of a strip on a target of `n` letters. -/
def stripLenN (n : ℕ) : ℕ := (n - 3) / 2

theorem length_stripWord_portWordAt (q : ℕ × Bool) :
    (stripWord (portWordAt ws q)).length = stripLenN (ws.word q.1).length := by
  unfold stripWord stripLenN
  rw [List.length_take, length_portWordAt]
  omega

/-- **The value of a leaf on a target of `n` letters**, at the letters of the copy at `b`. -/
def leafSelN (b n m : ℕ) : DecoSel R₀ ℕ :=
  DecoSel.catAll ((List.range n).flatMap fun k => [.ref (copyLetter b k) m true,
    .ref (copyLetter b k) m false, .ref (copyLetter b k) m false, .ref (copyLetter b k) m true])

theorem leafSelC_eq (b : ℕ) (Z : Word) (m : ℕ) : (leafSelC b Z m : DecoSel R₀ ℕ) = leafSelN b Z.length m := rfl

/-- **The value of the oracle table of the evaluation expression at the word node of a token** at the offset `off`. -/
def privTurnT (base off : ℕ) (t : CToken) : DecoSel R₀ ℕ :=
  if t.1 = 4 then cupSegs [(segNode ws base off t.2.2.1, t.2.2.1.2, off)]
  else if t.1 = 5 then
    (if railWord rail (portWordAt ws t.2.2.1) = true then .lit []
      else cupSegs [(segNode ws base off t.2.2.1, !t.2.2.1.2, off)])
  else if t.1 = 2 then
    (if t.2.1 = trL then .ref (base + off) off true
      else if slL t.2.1 = true then stripSelN (stripLenN (ws.word t.2.2.2.1).length) (cb off) off
      else if dlL t.2.1 = true then leafSelN (cb off) (ws.word t.2.2.2.1).length off
      else .lit [])
  else .lit []

theorem privTurnT_nodeTok (base : ℕ) :
    ∀ (c : CExpr R₀.signature) (off o : ℕ), ∀ e ∈ wordNodesFrom c off o,
      privTurnT (R₀ := R₀) ws rail trL slL dlL cb base e.1 (nodeTok e.2.2) =
        privTurnAt ws rail trL slL dlL cb base e.1 e.2.2
  | .comp f g, off, o, e, he => by
      rcases List.mem_append.mp he with h | h
      · exact privTurnT_nodeTok base f _ _ e h
      · exact privTurnT_nodeTok base g _ _ e h
  | .tensor f g, off, o, e, he => by
      rcases List.mem_append.mp he with h | h
      · exact privTurnT_nodeTok base f _ _ e h
      · exact privTurnT_nodeTok base g _ _ e h
  | .table _ _ _, _, _, e, he => by
      simp [wordNodesFrom] at he; subst he
      simp [privTurnT, nodeTok, privTurnAt, CExpr.tokens, length_stripWord_portWordAt, leafSelC_eq,
        length_portWordAt]
  | .identity _, _, _, e, he => by
      simp [wordNodesFrom] at he; subst he; simp [privTurnT, nodeTok, privTurnAt, CExpr.tokens]
  | .cup _, _, _, e, he => by
      simp [wordNodesFrom] at he; subst he; simp [privTurnT, nodeTok, privTurnAt, CExpr.tokens, wordTurnAt]
  | .cap _, _, _, e, he => by
      simp [wordNodesFrom] at he; subst he; simp [privTurnT, nodeTok, privTurnAt, CExpr.tokens, wordTurnAt]
  | .occ _, _, _, e, he => by simp [wordNodesFrom] at he
  | .read _, _, _, e, he => by simp [wordNodesFrom] at he
  | .select _, _, _, e, he => by simp [wordNodesFrom] at he

/-- **The oracle table of the evaluation expression from the tokens.** -/
theorem privTurns_tokens (base : ℕ) (c : CExpr R₀.signature) :
    privTurns ws rail trL slL dlL cb base c =
      (wordToksFrom c.tokens 0 0).map fun e => (e.1, privTurnT (R₀ := R₀) ws rail trL slL dlL cb base e.1 e.2.2) := by
  rw [wordToksFrom_tokens, List.map_map]
  unfold privTurns
  apply List.map_congr_left
  intro e he
  simp only [Function.comp_apply]
  rw [privTurnT_nodeTok ws rail trL slL dlL cb base c 0 0 e he]

end Tok

/-! ## The values read on windows -/

section Win

variable (ws : WordProgram) (rail : Letter → Bool) (trL : ℕ) (slL dlL : ℕ → Bool) (cb : ℕ → ℕ) (b : ℕ)

/-- **The word of a port, cut after `b` letters.** -/
def pwWin (q : ℕ × Bool) : Word :=
  if q.2 then WordNode.dualWord ((ws.word q.1).take b) else (ws.word q.1).take b

theorem pwWin_eq {q : ℕ × Bool} (h : (ws.word q.1).length ≤ b) : pwWin ws b q = portWordAt ws q := by
  unfold pwWin portWordAt
  rw [List.take_of_length_le h]

/-- **The test of a rail word on the window of a port**: false at a word longer than the window. -/
def railWin (q : ℕ × Bool) : Bool := decide ((ws.word q.1).length ≤ b) && railWord rail (pwWin ws b q)

theorem railWin_eq {q : ℕ × Bool} (h : (ws.word q.1).length ≤ b ∨ railWord rail (portWordAt ws q) = false) :
    railWin ws rail b q = railWord rail (portWordAt ws q) := by
  unfold railWin
  by_cases hb : (ws.word q.1).length ≤ b
  · rw [decide_eq_true hb, Bool.true_and, pwWin_eq ws b hb]
  · rw [decide_eq_false hb, Bool.false_and]
    exact (h.resolve_left hb).symm

/-- **The value of the oracle table at the word node of a token, read on the windows.** -/
def privTurnTW (base off : ℕ) (t : CToken) : DecoSel R₀ ℕ :=
  if t.1 = 4 then cupSegs [(segNode ws base off t.2.2.1, t.2.2.1.2, off)]
  else if t.1 = 5 then
    (if railWin ws rail b t.2.2.1 = true then .lit []
      else cupSegs [(segNode ws base off t.2.2.1, !t.2.2.1.2, off)])
  else if t.1 = 2 then
    (if t.2.1 = trL then .ref (base + off) off true
      else if slL t.2.1 = true then stripSelN (stripLenN (ws.word t.2.2.2.1).length) (cb off) off
      else if dlL t.2.1 = true then leafSelN (cb off) (pwWin ws b t.2.2.2).length off
      else .lit [])
  else .lit []

/-- **On the windows the value is the value of the oracle table**, when the cap words longer than the windows are no
rail words and the targets of the leaves fit the windows. -/
theorem privTurnTW_eq (base off : ℕ) (t : CToken)
    (hcap : t.1 = 5 → (ws.word t.2.2.1.1).length ≤ b ∨ railWord rail (portWordAt ws t.2.2.1) = false)
    (hleaf : t.1 = 2 → t.2.1 ≠ trL → slL t.2.1 = false → dlL t.2.1 = true → (ws.word t.2.2.2.1).length ≤ b) :
    privTurnTW (R₀ := R₀) ws rail trL slL dlL cb b base off t = privTurnT ws rail trL slL dlL cb base off t := by
  unfold privTurnTW privTurnT
  by_cases h4 : t.1 = 4
  · simp [h4]
  · by_cases h5 : t.1 = 5
    · simp [h5, railWin_eq ws rail b (hcap h5)]
    · by_cases h2 : t.1 = 2
      · simp only [h4, h5, h2, ↓reduceIte]
        by_cases hl : t.2.1 = trL
        · simp [hl]
        · by_cases hs : slL t.2.1 = true
          · simp [hl, hs]
          · by_cases hd : dlL t.2.1 = true
            · simp [hl, hs, hd, pwWin_eq ws b (hleaf h2 hl (by simpa using hs) hd), length_portWordAt]
            · simp [hl, hs, hd]
      · simp [h4, h5, h2]

end Win

/-! ## The program -/

section Prog

open SymPlGH.Record.Direct.CompileProg (windowsProgram windowsProgram_run winfo windowsOf windowsOf_getD WInfo
  WIB wIsB RB)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run natProgram natProgram_run lengthProgram
  lengthProgram_run wordLensProgram wordLensProgram_run word_length revProgram revProgram_run flatMapWithProgram flatMapWithProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run isNatProgram isNatProgram_run addP addP_run DecoTok decoTokBits
  decoSelBits notP notP_run andBP andBP_run leP leP_run selWordBits)

variable {I : Type} {eI : BitEncoding I} (wsP : Program I WordProgram eI (listBitEncoding wordNodeBits))
  (BaseP : Program I ℕ eI NB) (railP : Program Letter Bool PB BB) (trL : ℕ) (slLP dlLP : Program ℕ Bool NB BB)
  (cbP : Program (ℕ × I) ℕ (prodBitEncoding NB eI) NB) (b : ℕ)

/-- The dual letter, as a program on a letter in a context. -/
abbrev flipLP {J : Type} {eJ : BitEncoding J} : Program (Letter × J) Letter (prodBitEncoding PB eJ) PB :=
  ((projectFirst NB BB).comp (projectFirst PB eJ)).fanout (notP ((projectSecond NB BB).comp (projectFirst PB eJ)))

/-- **The word of a port, cut after `b` letters**, in the context of a word node. -/
def pwWinP (q : Program (EX I) (ℕ × Bool) (EXB eI) PB) : Program (EX I) Word (EXB eI) RB :=
  let w : Program (EX I) Word (EXB eI) RB := (projectFirst RB _).comp (getDP ((projectFirst NB BB).comp q)
    (inProgram ((windowsProgram b).comp wsP)) (winfo b []))
  ifProgram ((projectSecond NB BB).comp q) (mapWithProgram (revProgram w) flipLP) w

theorem pwWinP_run (q : Program (EX I) (ℕ × Bool) (EXB eI) PB) (x : EX I) :
    (pwWinP wsP b q).run x = pwWin (wsP.run x.2) b (q.run x) := by
  have hw : ((projectFirst RB _).comp (getDP ((projectFirst NB BB).comp q)
      (inProgram ((windowsProgram b).comp wsP)) (winfo b []))).run x = ((wsP.run x.2).word (q.run x).1).take b := by
    rw [Program.comp_run, getDP_run, inProgram_run, Program.comp_run, windowsProgram_run, Program.comp_run,
      projectFirst_run, windowsOf_getD]
    simp [winfo]
  unfold pwWinP
  rw [ifProgram_run]
  cases hb : ((projectSecond NB BB).comp q).run x
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hw]
    simp only [Program.comp_run, projectSecond_run] at hb
    simp [pwWin, hb]
  · simp only [↓reduceIte, mapWithProgram_run, revProgram_run]
    rw [hw]
    simp only [Program.comp_run, projectSecond_run] at hb
    simp [pwWin, hb, WordNode.dualWord, Program.fanout_run, notP_run]

/-- **The test of a rail word at a port**, on the window of the port: false at a word longer than the windows. -/
def railTestP (q : Program (EX I) (ℕ × Bool) (EXB eI) PB) : Program (EX I) Bool (EXB eI) BB :=
  let len := getDP ((projectFirst NB BB).comp q) (inProgram (wordLensProgram.comp wsP)) 0
  let w := pwWinP wsP b q
  andBP (leP len (natProgram b)) (andBP (notP (isNatProgram (lengthProgram w) 0))
    (isNatProgram (naturalListSum.comp (mapWithProgram w (ifProgram (railP.comp (projectFirst PB _)) (natProgram 0) (natProgram 1)))) 0))

theorem sum_ite_eq_zero (p : Letter → Bool) : ∀ w : Word,
    (w.map fun a => if p a = true then 0 else 1).sum = 0 ↔ w.all p = true
  | [] => by simp
  | a :: w => by
      have := sum_ite_eq_zero p w
      cases ha : p a <;> simp [ha, this]

theorem railTestP_run (q : Program (EX I) (ℕ × Bool) (EXB eI) PB) (x : EX I) :
    (railTestP wsP railP b q).run x = railWin (wsP.run x.2) railP.run b (q.run x) := by
  have hlen : (getDP ((projectFirst NB BB).comp q) (inProgram (wordLensProgram.comp wsP)) 0).run x =
      ((wsP.run x.2).word (q.run x).1).length := by
    rw [getDP_run, inProgram_run, Program.comp_run, wordLensProgram_run, word_length]
    rfl
  unfold railTestP railWin
  simp only [andBP_run, leP_run, hlen, natProgram_run]
  congr 1
  rw [notP_run, isNatProgram_run, lengthProgram_run, isNatProgram_run, Program.comp_run, naturalListSum_run, mapWithProgram_run,
    pwWinP_run wsP b q x]
  simp only [ifProgram_run, Program.comp_run, projectFirst_run, natProgram_run]
  unfold railWord
  rw [Bool.eq_iff_iff]
  simp [sum_ite_eq_zero, List.isEmpty_iff, List.length_eq_zero_iff]

/-- The tokens of the value of a strip at the node `j` with the length `k` and the member `m`. -/
theorem tokens_stripSelN (k j m : ℕ) : (stripSelN k j m : DecoSel R₀ ℕ).tokens =
    if k = 0 then [nilTokW, refTokW j m true, refTokW j m false, nilTokW, catTokW, catTokW, catTokW]
    else [refTokW j m true, nilTokW, catTokW, refTokW j m false, nilTokW, catTokW, catTokW] := by
  unfold stripSelN
  split_ifs <;> rfl

/-- The references of the value of a leaf on `n` letters at the copy at `b` with the member `m`. -/
def leafRefsN (b n m : ℕ) : List (ℕ × ℕ × Bool) :=
  (List.range n).flatMap fun k => [(copyLetter b k, m, true), (copyLetter b k, m, false), (copyLetter b k, m, false),
    (copyLetter b k, m, true)]

theorem tokens_leafSelN (b n m : ℕ) :
    (leafSelN b n m : DecoSel R₀ ℕ).tokens = catAllToksW (leafRefsN b n m) := by
  have : ((List.range n).flatMap fun k => [(DecoSel.ref (copyLetter b k) m true : DecoSel R₀ ℕ),
      .ref (copyLetter b k) m false, .ref (copyLetter b k) m false, .ref (copyLetter b k) m true]) =
      (leafRefsN b n m).map fun r => DecoSel.ref r.1 r.2.1 r.2.2 := by
    simp [leafRefsN, List.map_flatMap]
  rw [leafSelN, this, tokens_catAll_refs_W]

/-- **The tokens of the value of the oracle table of the evaluation expression at a word node**, in its context. -/
def privTurnToksP : Program (EX I) (List (DecoTok R₀ ℕ)) (EXB eI) (listBitEncoding (dTB (R₀ := R₀))) :=
  let t := exTok (eI := eI)
  let off := (projectFirst NB _).comp (entProgram wTB)
  let q := exPort (eI := eI)
  let qn := (projectFirst NB BB).comp q
  let qb := (projectSecond NB BB).comp q
  let tq : Program (EX I) (ℕ × Bool) (EXB eI) PB :=
    (projectSecond PB PB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp t))
  let lab : Program (EX I) ℕ (EXB eI) NB := (projectFirst NB _).comp ((projectSecond NB _).comp t)
  let tg := (projectFirst NB _).comp (nodeCodeProgram (getDP qn (inProgram wsP) WordNode.empty))
  let lit := ifProgram (isNatProgram tg 1) (constant _ BB true) (isNatProgram tg 2)
  let seg := ifProgram lit (ifProgram (isNatProgram (getDP qn (inProgram (wordLensProgram.comp wsP)) 0) 1) (addP (inProgram BaseP) off) qn) qn
  let litT := dtokP (R₀ := R₀) 0 (natProgram 0) (natProgram 0) (constant _ BB false)
  let catT := dtokP (R₀ := R₀) 2 (natProgram 0) (natProgram 0) (constant _ BB false)
  let segs (b : Program (EX I) Bool (EXB eI) BB) :=
    EvenProg.consP (dtokP 1 seg off (notP b)) (EvenProg.consP (dtokP 1 seg off b)
      (EvenProg.consP litT (EvenProg.consP catT (EvenProg.singleProgram catT))))
  let n := getDP ((projectFirst NB BB).comp tq) (inProgram (wordLensProgram.comp wsP)) 0
  let k : Program (EX I) ℕ (EXB eI) NB :=
    (projectFirst NB NB).comp (naturalDivMod.comp ((EvenProg.subP n (natProgram 3)).fanout (natProgram 2)))
  let cbo : Program (EX I) ℕ (EXB eI) NB := cbP.comp (off.fanout (projectSecond wTB eI))
  let j : Program (EX I) ℕ (EXB eI) NB := cbo
  let rT (bb : Bool) := dtokP (R₀ := R₀) 1 j off (constant _ BB bb)
  let strip := ifProgram (isNatProgram k 0)
    (EvenProg.consP litT (EvenProg.consP (rT true) (EvenProg.consP (rT false) (EvenProg.consP litT
      (EvenProg.consP catT (EvenProg.consP catT (EvenProg.singleProgram catT)))))))
    (EvenProg.consP (rT true) (EvenProg.consP litT (EvenProg.consP catT (EvenProg.consP (rT false)
      (EvenProg.consP litT (EvenProg.consP catT (EvenProg.singleProgram catT)))))))
  let refsP : Program (EX I) (List (ℕ × ℕ × Bool)) (EXB eI) (listBitEncoding refWB) :=
    flatMapWithProgram (positionsP (pwWinP wsP b tq))
      (let y := projectFirst NB (EXB eI)
       let m := off.comp (projectSecond NB (EXB eI))
       let cl := addP (cbo.comp (projectSecond NB (EXB eI))) (addP (addP y y) (natProgram 1))
       let r (bb : Bool) := cl.fanout (m.fanout (constant _ BB bb))
       EvenProg.consP (r true) (EvenProg.consP (r false) (EvenProg.consP (r false) (EvenProg.singleProgram (r true)))))
  let leaf := catAllToksWP.comp refsP
  ifProgram (isNatProgram (tagP t) 4) (segs qb)
    (ifProgram (isNatProgram (tagP t) 5) (ifProgram (railTestP wsP railP b q) (EvenProg.singleProgram litT) (segs (notP qb)))
      (ifProgram (isNatProgram (tagP t) 2)
        (ifProgram (isNatProgram lab trL) (EvenProg.singleProgram (dtokP 1 (addP (inProgram BaseP) off) off (constant _ BB true)))
          (ifProgram (slLP.comp lab) strip (ifProgram (dlLP.comp lab) leaf (EvenProg.singleProgram litT))))
        (EvenProg.singleProgram litT)))

theorem privTurnToksP_run (e : ℕ × ℕ × CToken) (i : I) :
    (privTurnToksP (R₀ := R₀) wsP BaseP railP trL slLP dlLP cbP b).run (e, i) =
      (privTurnTW (R₀ := R₀) (wsP.run i) railP.run trL slLP.run dlLP.run (fun off => cbP.run (off, i)) b (BaseP.run i)
        e.1 e.2.2).tokens := by
  obtain ⟨off, o, tg, k, ⟨s1, s2⟩, ⟨u1, u2⟩⟩ := e
  have hseg : (if (if (Direct.wordNodeCode ((wsP.run i).getD s1 WordNode.empty)).1 = 1 then true
        else decide ((Direct.wordNodeCode ((wsP.run i).getD s1 WordNode.empty)).1 = 2)) = true then
        (if (CoreProg.wordLens (wsP.run i)).getD s1 0 = 1 then BaseP.run i + off else s1) else s1) =
      segNode (wsP.run i) (BaseP.run i) off (s1, s2) := by
    unfold segNode isLitNode
    rw [word_length]
    cases (wsP.run i).getD s1 WordNode.empty with
    | letter a b => cases b <;> simp [Direct.wordNodeCode]
    | _ => simp [Direct.wordNodeCode]
  unfold privTurnToksP privTurnTW
  by_cases h4 : tg = 4
  · subst h4
    simp only [ifProgram_run, isNatProgram_run, Program.comp_run, projectFirst_run, projectSecond_run, entProgram_run, exTok, exPort,
      tagP, getDP_run, inProgram_run, wordLensProgram_run, addP_run, natProgram_run, constant_run, EvenProg.consP_run,
      EvenProg.singleProgram_run, Program.fanout_run, notP_run, nodeCodeProgram, wordNodeCodeProgram_run]
    simp [hseg, cupSegs, DecoSel.catAll, DecoSel.tokens, refTokW, nilTokW, catTokW, List.getD_eq_getElem?_getD]
      at hseg ⊢
    exact hseg
  · by_cases h5 : tg = 5
    · subst h5
      have hrt := railTestP_run wsP railP b (exPort (eI := eI)) ((off, o, (5, k, (s1, s2), (u1, u2))), i)
      have hq : (exPort (eI := eI)).run ((off, o, (5, k, (s1, s2), (u1, u2))), i) = (s1, s2) := rfl
      rw [hq] at hrt
      simp only [ifProgram_run, isNatProgram_run, Program.comp_run, projectFirst_run, projectSecond_run, entProgram_run, exTok,
        tagP, decide_true, ↓reduceIte, hrt]
      simp only [show ((5 : ℕ) = 4) = False by decide, decide_false, Bool.false_eq_true, ↓reduceIte]
      split_ifs with hr
      · rfl
      · simp only [exPort, getDP_run, Program.comp_run, projectFirst_run, projectSecond_run, entProgram_run, exTok,
          inProgram_run, wordLensProgram_run, addP_run, natProgram_run, constant_run, EvenProg.consP_run, EvenProg.singleProgram_run,
          Program.fanout_run, notP_run, nodeCodeProgram, wordNodeCodeProgram_run, ifProgram_run, isNatProgram_run]
        simp [hseg, cupSegs, DecoSel.catAll, DecoSel.tokens, refTokW, nilTokW, catTokW, List.getD_eq_getElem?_getD]
          at hseg ⊢
        exact hseg
    · by_cases h2 : tg = 2
      · subst h2
        simp only [ifProgram_run, isNatProgram_run, Program.comp_run, projectFirst_run, projectSecond_run, entProgram_run, exTok,
          tagP, decide_true, ↓reduceIte, show ((2 : ℕ) = 4) = False by decide, show ((2 : ℕ) = 5) = False by decide,
          decide_false, Bool.false_eq_true]
        by_cases hl : k = trL
        · subst hl
          simp [EvenProg.singleProgram_run, Program.fanout_run, natProgram_run, constant_run, addP_run, inProgram_run, DecoSel.tokens]
          rfl
        · simp only [hl, decide_false, Bool.false_eq_true, ↓reduceIte]
          by_cases hs : slLP.run k = true
          · simp only [hs, ↓reduceIte]
            rw [tokens_stripSelN]
            simp only [getDP_run, inProgram_run, Program.comp_run, projectFirst_run, projectSecond_run, wordLensProgram_run,
              natProgram_run, ifProgram_run, isNatProgram_run, entProgram_run, naturalDivMod_run, EvenProg.subP_run, addP_run,
              Program.fanout_run, exTok]
            have hw : (CoreProg.wordLens (wsP.run i))[u1]?.getD 0 = ((wsP.run i).word u1).length := by
              rw [word_length, List.getD_eq_getElem?_getD]
            have hw' : (CoreProg.wordLens (wsP.run i)).getD u1 0 = ((wsP.run i).word u1).length :=
              (word_length _ _).symm
            simp only [hw', stripLenN]
            split_ifs <;>
              simp_all [EvenProg.consP_run, EvenProg.singleProgram_run, Program.fanout_run, natProgram_run, constant_run,
                refTokW, nilTokW, catTokW, ifProgram_run, isNatProgram_run, getDP_run, inProgram_run, wordLensProgram_run,
                naturalDivMod_run, EvenProg.subP_run, addP_run, Program.comp_run, projectFirst_run,
                projectSecond_run, entProgram_run] <;> (try split_ifs) <;> simp_all <;> omega
          · simp only [hs, Bool.false_eq_true, ↓reduceIte]
            by_cases hd : dlLP.run k = true
            · simp only [hd, ↓reduceIte]
              have hpw := pwWinP_run wsP b ((projectSecond PB PB).comp ((projectSecond NB _).comp
                ((projectSecond NB _).comp (exTok (eI := eI))))) ((off, o, (2, k, (s1, s2), (u1, u2))), i)
              rw [tokens_leafSelN, catAllToksWP_run]
              congr 1
              rw [flatMapWithProgram_run, positionsP_run, hpw]
              simp [leafRefsN, copyLetter, EvenProg.consP_run, EvenProg.singleProgram_run, Program.fanout_run,
                constant_run, entProgram_run, exTok, addP_run, natProgram_run]
              ring_nf
            · simp only [hd, Bool.false_eq_true, ↓reduceIte]
              simp [EvenProg.singleProgram_run, Program.fanout_run, natProgram_run, constant_run, DecoSel.tokens]
      · simp [ifProgram_run, isNatProgram_run, Program.comp_run, projectFirst_run, projectSecond_run, entProgram_run, exTok, tagP,
          h4, h5, h2, EvenProg.singleProgram_run, DecoSel.tokens, constant_run, natProgram_run, Program.fanout_run]
        rfl

/-- **The value of the oracle table at a word node, in its context, as a program** (on the windows). -/
def privTurnAtP : Program (EX I) (DecoSel R₀ ℕ) (EXB eI) (decoSelBits (R := R₀) NB) :=
  Program.ofEncodedWord (decoSelBits (R := R₀) NB)
    ((encodeAsBits (listBitEncoding (dTB (R₀ := R₀)))).comp (privTurnToksP wsP BaseP railP trL slLP dlLP cbP b))
    (fun x => privTurnTW (R₀ := R₀) (wsP.run x.2) railP.run trL slLP.run dlLP.run (fun off => cbP.run (off, x.2)) b
      (BaseP.run x.2) x.1.1
      x.1.2.2)
    fun x => by
      rw [Program.comp_run, encodeAsBits_run, privTurnToksP_run]
      rfl

/-- **The oracle table of the evaluation expression as a program**, from its tokens. -/
def privTurnsP (tokP : Program I (List CToken) eI (listBitEncoding ctokenBits)) :
    Program I (List (ℕ × DecoSel R₀ ℕ)) eI (listBitEncoding (prodBitEncoding NB (decoSelBits (R := R₀) NB))) :=
  mapWithProgram (wordToksP tokP) (((projectFirst NB _).comp (entProgram wTB)).fanout
    (privTurnAtP wsP BaseP railP trL slLP dlLP cbP b))

/-- **The program prints the oracle table of the evaluation expression**, when the cap words longer than the windows
are no rail words and the targets of the leaves off the strips fit the windows. -/
theorem privTurnsP_run (tokP : Program I (List CToken) eI (listBitEncoding ctokenBits)) (c : CExpr R₀.signature)
    (i : I) (hc : tokP.run i = c.tokens)
    (hcap : ∀ e ∈ wordNodesFrom c 0 0, ∀ q, e.2.2 = .cap q →
      ((wsP.run i).word q.1).length ≤ b ∨ railWord railP.run (portWordAt (wsP.run i) q) = false)
    (hleaf : ∀ e ∈ wordNodesFrom c 0 0, ∀ l s t, e.2.2 = .table l s t → l ≠ trL → slLP.run l = false →
      dlLP.run l = true → ((wsP.run i).word t.1).length ≤ b) :
    (privTurnsP (R₀ := R₀) wsP BaseP railP trL slLP dlLP cbP b tokP).run i =
      privTurns (wsP.run i) railP.run trL slLP.run dlLP.run (fun off => cbP.run (off, i)) (BaseP.run i) c := by
  rw [privTurns_tokens, privTurnsP, mapWithProgram_run, wordToksP_run, hc, wordToksFrom_tokens, List.map_map,
    List.map_map]
  apply List.map_congr_left
  intro e he
  simp only [Function.comp_apply, Program.fanout_run, Program.comp_run, projectFirst_run, entProgram_run, privTurnAtP,
    Program.ofEncodedWord_run]
  congr 1
  apply privTurnTW_eq
  · intro h5
    rcases isWord_of_mem_wordNodes c 0 0 e he with ⟨l, s, t, hJ⟩ | ⟨q, hJ⟩ | ⟨q, hJ⟩ | ⟨q, hJ⟩ <;>
      rw [hJ] at h5 ⊢ <;> simp [nodeTok, CExpr.tokens] at h5 ⊢
    exact hcap e he q hJ
  · intro h2 hl hs hd
    rcases isWord_of_mem_wordNodes c 0 0 e he with ⟨l, s, t, hJ⟩ | ⟨q, hJ⟩ | ⟨q, hJ⟩ | ⟨q, hJ⟩ <;>
      rw [hJ] at h2 hl hs hd ⊢ <;> simp [nodeTok, CExpr.tokens] at h2 hl hs hd ⊢
    exact hleaf e he l s t hJ hl hs hd

end Prog

end SymPlGH.Paper.Section14Record
