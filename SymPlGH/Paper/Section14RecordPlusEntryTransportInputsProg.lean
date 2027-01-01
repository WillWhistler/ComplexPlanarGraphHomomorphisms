module

public import SymPlGH.Paper.Section14RecordPlusDecoRunTurns
public import SymPlGH.Paper.Section14RecordPlusEntryTransportInputs

/-!
# The input table of the transports of `D⁺` as a program (Section 14.10, proof of Lemma 14.37)

The input table of an expression (`inTurns`) is read off its tokens (`inTurns_tokens`): at a table token of the
transport label whose source node is a concatenation, the reference of the fifth address of its word node; and it is
computed by a program from the tokens, the word program and the base (`inTurnsP`, `inTurnsP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity
  SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct.CompileProg (PB ifProgram ifProgram_run wordNodeCodeProgram wordNodeCodeProgram_run windowsProgram
  windowsProgram_run winfo windowsOf windowsOf_getD WInfo WIB RB andP andP_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run natProgram natProgram_run wordLensProgram
  wordLensProgram_run word_length flatMapWithProgram flatMapWithProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run isNatProgram isNatProgram_run addP addP_run DecoTok decoTokBits
  decoSelBits selWordBits)

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R₀ : RecordDatum L}

/-- **The input reference at the word node of a token** at the offset `off`. -/
def inTurnT (ws : WordProgram) (trL base off : ℕ) (t : CToken) : DecoSel R₀ ℕ :=
  if t.1 = 2 then
    (if t.2.1 = trL then
      (if (Direct.wordNodeCode (ws.getD t.2.2.1.1 .empty)).1 = 3 then .ref (base + 5 * off + 4) 0 true else .lit [])
    else .lit [])
  else .lit []

theorem inTurnT_table (ws : WordProgram) (trL base off l : ℕ) (s t : ℕ × Bool) :
    inTurnT (R₀ := R₀) ws trL base off (nodeTok (CExpr.table (S := R₀.signature) l s t)) =
      inTurnAt ws trL base off (CExpr.table (S := R₀.signature) l s t) := by
  simp only [inTurnT, nodeTok, CExpr.tokens, List.headD_cons, inTurnAt, ite_true]
  by_cases hl : l = trL
  · simp only [hl, ite_true]
    have key : ∀ w : WordNode ℕ ℕ, (if (Direct.wordNodeCode w).1 = 3 then
        (DecoSel.ref (base + 5 * off + 4) 0 true : DecoSel R₀ ℕ) else DecoSel.lit []) =
        (match w with
          | .cat _ _ => DecoSel.ref (base + 5 * off + 4) 0 true
          | _ => DecoSel.lit []) := by
      intro w
      rcases w with _ | ⟨a, _ | _⟩ | ⟨x, y⟩ | x <;> rfl
    exact key _
  · simp [hl]

theorem inTurnT_nodeTok (ws : WordProgram) (trL base : ℕ) :
    ∀ (c : CExpr R₀.signature) (off o : ℕ), ∀ e ∈ wordNodesFrom c off o,
      inTurnT (R₀ := R₀) ws trL base e.1 (nodeTok e.2.2) = inTurnAt ws trL base e.1 e.2.2
  | .comp f g, off, o, e, he => by
      rcases List.mem_append.mp he with h | h
      · exact inTurnT_nodeTok ws trL base f _ _ e h
      · exact inTurnT_nodeTok ws trL base g _ _ e h
  | .tensor f g, off, o, e, he => by
      rcases List.mem_append.mp he with h | h
      · exact inTurnT_nodeTok ws trL base f _ _ e h
      · exact inTurnT_nodeTok ws trL base g _ _ e h
  | .table _ _ _, _, _, e, he => by
      simp [wordNodesFrom] at he; subst he; exact inTurnT_table ws trL base _ _ _ _
  | .identity _, _, _, e, he => by
      simp [wordNodesFrom] at he; subst he; simp [inTurnT, nodeTok, inTurnAt, CExpr.tokens]
  | .cup _, _, _, e, he => by
      simp [wordNodesFrom] at he; subst he; simp [inTurnT, nodeTok, inTurnAt, CExpr.tokens]
  | .cap _, _, _, e, he => by
      simp [wordNodesFrom] at he; subst he; simp [inTurnT, nodeTok, inTurnAt, CExpr.tokens]
  | .occ _, _, _, e, he => by simp [wordNodesFrom] at he
  | .read _, _, _, e, he => by simp [wordNodesFrom] at he
  | .select _, _, _, e, he => by simp [wordNodesFrom] at he

/-- **The input table from the tokens.** -/
theorem inTurns_tokens (ws : WordProgram) (trL base : ℕ) (c : CExpr R₀.signature) :
    inTurns ws trL base c =
      (wordToksFrom c.tokens 0 0).map fun e => (e.1, inTurnT (R₀ := R₀) ws trL base e.1 e.2.2) := by
  rw [wordToksFrom_tokens, List.map_map]
  unfold inTurns
  apply List.map_congr_left
  intro e he
  simp only [Function.comp_apply]
  rw [inTurnT_nodeTok ws trL base c 0 0 e he]

section Prog

variable {I : Type} {eI : BitEncoding I}

/-- The tokens of the input reference at a word node, in its context. -/
def inToksP (wsP : Program I WordProgram eI (listBitEncoding wordNodeBits)) (BaseP : Program I ℕ eI NB) (trL : ℕ) :
    Program (EX I) (List (DecoTok R₀ ℕ)) (EXB eI) (listBitEncoding (dTB (R₀ := R₀))) :=
  let t := exTok (eI := eI)
  let off := (projectFirst NB _).comp (entProgram wTB)
  let qn := (projectFirst NB BB).comp (exPort (eI := eI))
  let tg := (projectFirst NB _).comp (wordNodeCodeProgram.comp (getDP qn (inProgram wsP) WordNode.empty))
  let addr := addP (addP (addP (addP (addP (addP (inProgram BaseP) off) off) off) off) off) (natProgram 4)
  let litT := dtokP (R₀ := R₀) 0 (natProgram 0) (natProgram 0) (constant _ BB false)
  ifProgram (isNatProgram (tagP t) 2)
    (ifProgram (isNatProgram ((projectFirst NB _).comp ((projectSecond NB _).comp t)) trL)
      (ifProgram (isNatProgram tg 3) (EvenProg.singleProgram (dtokP 1 addr (natProgram 0) (constant _ BB true))) (EvenProg.singleProgram litT))
      (EvenProg.singleProgram litT))
    (EvenProg.singleProgram litT)

theorem inToksP_run (wsP : Program I WordProgram eI (listBitEncoding wordNodeBits)) (BaseP : Program I ℕ eI NB)
    (trL : ℕ) (e : ℕ × ℕ × CToken) (i : I) :
    (inToksP (R₀ := R₀) wsP BaseP trL).run (e, i) =
      (inTurnT (R₀ := R₀) (wsP.run i) trL (BaseP.run i) e.1 e.2.2).tokens := by
  obtain ⟨off, o, tg, k, ⟨s1, s2⟩, ⟨u1, u2⟩⟩ := e
  unfold inToksP inTurnT
  simp only [ifProgram_run, isNatProgram_run, Program.comp_run, projectFirst_run, projectSecond_run, entProgram_run, exTok, exPort,
    tagP, getDP_run, inProgram_run, addP_run, natProgram_run, constant_run, EvenProg.singleProgram_run, Program.fanout_run,
    wordNodeCodeProgram_run]
  simp only [List.getD_eq_getElem?_getD]
  split_ifs <;> simp_all [DecoSel.tokens, refTokW, nilTokW] <;> omega

/-- **The input reference at a word node, in its context, as a program.** -/
def inTurnAtP (wsP : Program I WordProgram eI (listBitEncoding wordNodeBits)) (BaseP : Program I ℕ eI NB)
    (trL : ℕ) : Program (EX I) (DecoSel R₀ ℕ) (EXB eI) (decoSelBits (R := R₀) NB) :=
  Program.ofEncodedWord (decoSelBits (R := R₀) NB)
    ((encodeAsBits (listBitEncoding (dTB (R₀ := R₀)))).comp (inToksP wsP BaseP trL))
    (fun x => inTurnT (R₀ := R₀) (wsP.run x.2) trL (BaseP.run x.2) x.1.1 x.1.2.2)
    fun x => by
      rw [Program.comp_run, encodeAsBits_run, inToksP_run]
      rfl

/-- **The input table of an expression as a program**, from its tokens. -/
def inTurnsP (tokP : Program I (List CToken) eI (listBitEncoding ctokenBits))
    (wsP : Program I WordProgram eI (listBitEncoding wordNodeBits)) (BaseP : Program I ℕ eI NB) (trL : ℕ) :
    Program I (List (ℕ × DecoSel R₀ ℕ)) eI (listBitEncoding (prodBitEncoding NB (decoSelBits (R := R₀) NB))) :=
  mapWithProgram (wordToksP tokP) (((projectFirst NB _).comp (entProgram wTB)).fanout (inTurnAtP wsP BaseP trL))

theorem inTurnsP_run (tokP : Program I (List CToken) eI (listBitEncoding ctokenBits))
    (wsP : Program I WordProgram eI (listBitEncoding wordNodeBits)) (BaseP : Program I ℕ eI NB) (trL : ℕ)
    (c : CExpr R₀.signature) (i : I) (hc : tokP.run i = c.tokens) :
    (inTurnsP (R₀ := R₀) tokP wsP BaseP trL).run i = inTurns (wsP.run i) trL (BaseP.run i) c := by
  rw [inTurns_tokens, inTurnsP, mapWithProgram_run, wordToksP_run, hc]
  rfl

end Prog

/-! ## The input nodes as a program -/

section Nodes

/-- **The input nodes at the word node of a token** at the address `a`, the labels `lab k` of the fresh letters. -/
def inBlockT (ws : WordProgram) (trL a : ℕ) (lab : ℕ → ℕ × ℕ) (t : CToken) : List DecoNode :=
  if t.1 = 2 then inBlock ws trL a lab (CExpr.table (S := R₀.signature) t.2.1 t.2.2.1 t.2.2.2) else emptyBlock

theorem inBlockT_nodeTok (ws : WordProgram) (trL a : ℕ) (lab : ℕ → ℕ × ℕ) :
    ∀ (c : CExpr R₀.signature) (off o : ℕ), ∀ e ∈ wordNodesFrom c off o,
      inBlockT (R₀ := R₀) ws trL a lab (nodeTok e.2.2) = inBlock ws trL a lab e.2.2
  | .comp f g, off, o, e, he => by
      rcases List.mem_append.mp he with h | h
      · exact inBlockT_nodeTok ws trL a lab f _ _ e h
      · exact inBlockT_nodeTok ws trL a lab g _ _ e h
  | .tensor f g, off, o, e, he => by
      rcases List.mem_append.mp he with h | h
      · exact inBlockT_nodeTok ws trL a lab f _ _ e h
      · exact inBlockT_nodeTok ws trL a lab g _ _ e h
  | .table _ _ _, _, _, e, he => by
      simp [wordNodesFrom] at he; subst he
      simp only [inBlockT, nodeTok, CExpr.tokens, List.headD_cons, ite_true]
  | .identity _, _, _, e, he => by
      simp [wordNodesFrom] at he; subst he; simp [inBlockT, nodeTok, inBlock, CExpr.tokens]
  | .cup _, _, _, e, he => by
      simp [wordNodesFrom] at he; subst he; simp [inBlockT, nodeTok, inBlock, CExpr.tokens]
  | .cap _, _, _, e, he => by
      simp [wordNodesFrom] at he; subst he; simp [inBlockT, nodeTok, inBlock, CExpr.tokens]
  | .occ _, _, _, e, he => by simp [wordNodesFrom] at he
  | .read _, _, _, e, he => by simp [wordNodesFrom] at he
  | .select _, _, _, e, he => by simp [wordNodesFrom] at he

theorem getD_take_one (w : Word) (d : Letter) : (w.take 1).getD 0 d = w.headD d := by
  cases w <;> rfl

variable {I : Type} {eI : BitEncoding I}

/-- **The input nodes at a word node, in its context, as a program**: `lab0P` and `labYP` give the labels of the fresh
letters of the travelling word and of the current. -/
def inBlockP (wsP : Program I WordProgram eI (listBitEncoding wordNodeBits)) (BaseP : Program I ℕ eI NB) (trL : ℕ)
    (lab0P labYP : Program (EX I) (ℕ × ℕ) (EXB eI) LabB) :
    Program (EX I) (List DecoNode) (EXB eI) (listBitEncoding decoNodeBits) :=
  let t := exTok (eI := eI)
  let off := (projectFirst NB _).comp (entProgram wTB)
  let qn := (projectFirst NB BB).comp (exPort (eI := eI))
  let cg := wordNodeCodeProgram.comp (getDP qn (inProgram wsP) WordNode.empty)
  let x := (projectFirst NB NB).comp ((projectSecond NB _).comp cg)
  let y := (projectSecond NB NB).comp ((projectSecond NB _).comp cg)
  let a := addP (addP (addP (addP (addP (inProgram BaseP) off) off) off) off) off
  let lenX := getDP x (inProgram (wordLensProgram.comp wsP)) 0
  let headOf (j : Program (EX I) ℕ (EXB eI) NB) : Program (EX I) Letter (EXB eI) PB :=
    getDP (natProgram 0) ((projectFirst RB _).comp (getDP j (inProgram ((windowsProgram 1).comp wsP)) (winfo 1 []))) (0, false)
  let one := isNatProgram lenX 1
  ifProgram (andP (isNatProgram (tagP t) 2) (andP (isNatProgram ((projectFirst NB _).comp ((projectSecond NB _).comp t)) trL)
      (isNatProgram ((projectFirst NB _).comp cg) 3)))
    (EvenProg.consP (ifProgram one (letterNP (headOf x) lab0P) emptyNP)
      (EvenProg.consP (decoNP (addP a (natProgram 1)) (ifProgram one a x))
        (EvenProg.consP (letterNP (headOf y) labYP)
          (EvenProg.consP (decoNP (addP a (natProgram 3)) (addP a (natProgram 2)))
            (EvenProg.singleProgram (catNP (addP a (natProgram 1)) (addP a (natProgram 3))))))))
    (constant _ _ emptyBlock)

theorem inBlockP_run (wsP : Program I WordProgram eI (listBitEncoding wordNodeBits)) (BaseP : Program I ℕ eI NB)
    (trL : ℕ) (lab0P labYP : Program (EX I) (ℕ × ℕ) (EXB eI) LabB) (lab : ℕ → ℕ × ℕ) (e : ℕ × ℕ × CToken) (i : I)
    (h0 : lab0P.run (e, i) = lab 0)
    (hY : ∀ x y, (wsP.run i).getD e.2.2.2.2.1.1 .empty = .cat x y →
      labYP.run (e, i) = lab ((wsP.run i).word x).length) :
    (inBlockP wsP BaseP trL lab0P labYP).run (e, i) =
      inBlockT (R₀ := R₀) (wsP.run i) trL (BaseP.run i + 5 * e.1) lab e.2.2 := by
  obtain ⟨off, o, tg, k, ⟨s1, s2⟩, ⟨u1, u2⟩⟩ := e
  unfold inBlockP inBlockT inBlock
  simp only [ifProgram_run, andP_run, isNatProgram_run, Program.comp_run, projectFirst_run, projectSecond_run, entProgram_run, exTok,
    exPort, tagP, getDP_run, inProgram_run, addP_run, natProgram_run, constant_run, EvenProg.consP_run, EvenProg.singleProgram_run,
    Program.fanout_run, wordNodeCodeProgram_run, wordLensProgram_run, windowsProgram_run, letterNP_run, decoNP_run,
    catNP_run, emptyNP_run]
  simp only at h0 hY
  have ha : BaseP.run i + off + off + off + off + off = BaseP.run i + 5 * off := by omega
  rw [ha]
  by_cases hc : tg = 2 ∧ k = trL
  · obtain ⟨rfl, rfl⟩ := hc
    rcases hw : (wsP.run i).getD s1 WordNode.empty with _ | ⟨b, _ | _⟩ | ⟨x, y⟩ | x
    · simp [Direct.wordNodeCode]
    · simp [Direct.wordNodeCode]
    · simp [Direct.wordNodeCode]
    · simp only [Direct.wordNodeCode, decide_true, Bool.and_self, ite_true, true_and]
      simp only [windowsOf_getD, ← word_length]
      simp only [winfo, getD_take_one, decide_eq_true_eq]
      rw [h0, hY x y hw]
      unfold catBlock
      split_ifs <;> rfl
    · simp [Direct.wordNodeCode]
  · by_cases h2 : tg = 2
    · subst h2
      have hk : k ≠ trL := fun h => hc ⟨rfl, h⟩
      simp [hk]
    · simp [h2]

/-- **The input nodes of an expression after a program as a program**, from its tokens. -/
def inSuffixP (tokP : Program I (List CToken) eI (listBitEncoding ctokenBits))
    (wsP : Program I WordProgram eI (listBitEncoding wordNodeBits)) (BaseP : Program I ℕ eI NB) (trL : ℕ)
    (lab0P labYP : Program (EX I) (ℕ × ℕ) (EXB eI) LabB) : Program I DecoProgram eI decoProgramBits :=
  flatMapWithProgram (wordToksP tokP) (inBlockP wsP BaseP trL lab0P labYP)

theorem inSuffixP_run (tokP : Program I (List CToken) eI (listBitEncoding ctokenBits))
    (wsP : Program I WordProgram eI (listBitEncoding wordNodeBits)) (BaseP : Program I ℕ eI NB) (trL : ℕ)
    (lab0P labYP : Program (EX I) (ℕ × ℕ) (EXB eI) LabB) (lab : ℕ → ℕ → ℕ → ℕ × ℕ) (c : CExpr R₀.signature)
    (i : I) (hc : tokP.run i = c.tokens)
    (h0 : ∀ e ∈ wordNodesFrom c 0 0, lab0P.run ((e.1, e.2.1, nodeTok e.2.2), i) = lab e.1 e.2.1 0)
    (hY : ∀ e ∈ wordNodesFrom c 0 0, ∀ x y, (wsP.run i).getD (nodeTok e.2.2).2.2.1.1 .empty = .cat x y →
      labYP.run ((e.1, e.2.1, nodeTok e.2.2), i) = lab e.1 e.2.1 ((wsP.run i).word x).length) :
    (inSuffixP tokP wsP BaseP trL lab0P labYP).run i = inSuffix (wsP.run i) trL (BaseP.run i) lab c := by
  unfold inSuffixP inSuffix
  rw [flatMapWithProgram_run, wordToksP_run, hc, wordToksFrom_tokens, List.flatMap_map]
  apply List.flatMap_congr
  intro e he
  rw [inBlockP_run wsP BaseP trL lab0P labYP (lab e.1 e.2.1) _ i (h0 e he) (hY e he),
    inBlockT_nodeTok (wsP.run i) trL _ (lab e.1 e.2.1) c 0 0 e he]

end Nodes

/-! ## The values of the decorations as a program -/

section Vals

variable {α : Type} {eA : BitEncoding α}

/-- **The values of the input nodes at the word node of a token.** -/
def inValBlockT (ws : WordProgram) (trL : ℕ) (one vY vM : α) (t : CToken) : List α :=
  if t.1 = 2 then inValBlock (R₀ := R₀) ws trL one vY vM (CExpr.table (S := R₀.signature) t.2.1 t.2.2.1 t.2.2.2)
  else List.replicate 5 one

theorem inValBlockT_nodeTok (ws : WordProgram) (trL : ℕ) (one vY vM : α) :
    ∀ (c : CExpr R₀.signature) (off o : ℕ), ∀ e ∈ wordNodesFrom c off o,
      inValBlockT (R₀ := R₀) ws trL one vY vM (nodeTok e.2.2) = inValBlock ws trL one vY vM e.2.2
  | .comp f g, off, o, e, he => by
      rcases List.mem_append.mp he with h | h
      · exact inValBlockT_nodeTok ws trL one vY vM f _ _ e h
      · exact inValBlockT_nodeTok ws trL one vY vM g _ _ e h
  | .tensor f g, off, o, e, he => by
      rcases List.mem_append.mp he with h | h
      · exact inValBlockT_nodeTok ws trL one vY vM f _ _ e h
      · exact inValBlockT_nodeTok ws trL one vY vM g _ _ e h
  | .table _ _ _, _, _, e, he => by
      simp [wordNodesFrom] at he; subst he
      simp only [inValBlockT, nodeTok, CExpr.tokens, List.headD_cons, ite_true]
  | .identity _, _, _, e, he => by
      simp [wordNodesFrom] at he; subst he; simp [inValBlockT, nodeTok, inValBlock, CExpr.tokens]
  | .cup _, _, _, e, he => by
      simp [wordNodesFrom] at he; subst he; simp [inValBlockT, nodeTok, inValBlock, CExpr.tokens]
  | .cap _, _, _, e, he => by
      simp [wordNodesFrom] at he; subst he; simp [inValBlockT, nodeTok, inValBlock, CExpr.tokens]
  | .occ _, _, _, e, he => by simp [wordNodesFrom] at he
  | .read _, _, _, e, he => by simp [wordNodesFrom] at he
  | .select _, _, _, e, he => by simp [wordNodesFrom] at he

variable {I : Type} {eI : BitEncoding I}

/-- **The values of the input nodes at a word node, in its context, as a program.** -/
def inValBlockP (wsP : Program I WordProgram eI (listBitEncoding wordNodeBits)) (trL : ℕ) (one : α)
    (vYP vMP : Program (EX I) α (EXB eI) eA) : Program (EX I) (List α) (EXB eI) (listBitEncoding eA) :=
  let t := exTok (eI := eI)
  let qn := (projectFirst NB BB).comp (exPort (eI := eI))
  let cg := wordNodeCodeProgram.comp (getDP qn (inProgram wsP) WordNode.empty)
  let oneP : Program (EX I) α (EXB eI) eA := constant _ eA one
  ifProgram (andP (isNatProgram (tagP t) 2) (andP (isNatProgram ((projectFirst NB _).comp ((projectSecond NB _).comp t)) trL)
      (isNatProgram ((projectFirst NB _).comp cg) 3)))
    (EvenProg.consP oneP (EvenProg.consP vYP (EvenProg.consP oneP (EvenProg.consP vMP (EvenProg.singleProgram oneP)))))
    (constant _ _ (List.replicate 5 one))

theorem inValBlockP_run (wsP : Program I WordProgram eI (listBitEncoding wordNodeBits)) (trL : ℕ) (one : α)
    (vYP vMP : Program (EX I) α (EXB eI) eA) (e : ℕ × ℕ × CToken) (i : I) :
    (inValBlockP wsP trL one vYP vMP).run (e, i) =
      inValBlockT (R₀ := R₀) (wsP.run i) trL one (vYP.run (e, i)) (vMP.run (e, i)) e.2.2 := by
  obtain ⟨off, o, tg, k, ⟨s1, s2⟩, ⟨u1, u2⟩⟩ := e
  unfold inValBlockP inValBlockT inValBlock
  simp only [ifProgram_run, andP_run, isNatProgram_run, Program.comp_run, projectFirst_run, projectSecond_run, entProgram_run, exTok,
    exPort, tagP, getDP_run, inProgram_run, constant_run, EvenProg.consP_run, EvenProg.singleProgram_run,
    wordNodeCodeProgram_run]
  by_cases hc : tg = 2 ∧ k = trL
  · obtain ⟨rfl, rfl⟩ := hc
    rcases hw : (wsP.run i).getD s1 WordNode.empty with _ | ⟨b, _ | _⟩ | ⟨x, y⟩ | x <;>
      simp [Direct.wordNodeCode]
  · by_cases h2 : tg = 2
    · subst h2
      have hk : k ≠ trL := fun h => hc ⟨rfl, h⟩
      simp [hk]
    · simp [h2]

/-- **The values of the decorations with the input nodes as a program**: the values `valsProgram` (of length `base`), then
the values of the input nodes of the word nodes of the tokens. -/
def inValsP (tokP : Program I (List CToken) eI (listBitEncoding ctokenBits))
    (wsP : Program I WordProgram eI (listBitEncoding wordNodeBits)) (trL : ℕ) (one : α)
    (valsProgram : Program I (List α) eI (listBitEncoding eA)) (vYP vMP : Program (EX I) α (EXB eI) eA) :
    Program I (List α) eI (listBitEncoding eA) :=
  EvenProg.appP valsProgram (flatMapWithProgram (wordToksP tokP) (inValBlockP wsP trL one vYP vMP))

theorem inValsP_run (tokP : Program I (List CToken) eI (listBitEncoding ctokenBits))
    (wsP : Program I WordProgram eI (listBitEncoding wordNodeBits)) (trL : ℕ) (one : α)
    (valsProgram : Program I (List α) eI (listBitEncoding eA)) (vYP vMP : Program (EX I) α (EXB eI) eA)
    (c : CExpr R₀.signature) (base : ℕ) (vY vM : ℕ → ℕ → α) (i : I) (hc : tokP.run i = c.tokens)
    (hlen : (valsProgram.run i).length = base)
    (hY : ∀ e ∈ wordNodesFrom c 0 0, vYP.run ((e.1, e.2.1, nodeTok e.2.2), i) = vY e.1 e.2.1)
    (hM : ∀ e ∈ wordNodesFrom c 0 0, vMP.run ((e.1, e.2.1, nodeTok e.2.2), i) = vM e.1 e.2.1) :
    (inValsP tokP wsP trL one valsProgram vYP vMP).run i =
      inVals (wsP.run i) trL one (valsProgram.run i) base vY vM c := by
  unfold inValsP inVals
  rw [EvenProg.appP_run, flatMapWithProgram_run, wordToksP_run, hc, wordToksFrom_tokens, List.flatMap_map, ← hlen,
    List.take_length, Nat.sub_self, List.replicate_zero, List.append_nil]
  congr 1
  apply List.flatMap_congr
  intro e he
  rw [inValBlockP_run, hY e he, hM e he, inValBlockT_nodeTok (wsP.run i) trL one _ _ c 0 0 e he]

end Vals

end SymPlGH.Paper.Section14Record
