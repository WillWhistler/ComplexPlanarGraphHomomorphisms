module

public import SymPlGH.Even.Direct.TD.TDOracleMergeT
public import SymPlGH.Even.Direct.TD.TDPiecesRun
public import SymPlGH.Even.Direct.LetterFitCompact
public import SymPlGH.Even.Direct.TD.TDOracleMixP
public import SymPlGH.Even.Direct.Typed.TypedElimination
public import SymPlGH.Even.Direct.TD.TDRouteLifts
public import SymPlGH.Even.Direct.CompactPhi
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEntryReadP
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkEnvProgram
public import SymPlGH.Even.Direct.Leaf.LeafUnivProgram

/-!
# The parts of the environment of the route as programs

Lemmas 14.34 and 14.37, at the typed datum of the route (Lemma 14.24).
The program of the environment of an entry reads off its input a compressed expression, a compressed decorated
program with the table of its address map, the positions with sharing, the pieces at the keys and the start marks.
Four of its parts are programs of their own, and the merged values read the letters of their pieces:

* `marksReading`, `letterSlots_marksReading`, `routeSlotCtxP`: the context of the start reading at a tuple: the
  reading whose start of a label is read at the variable of its first start mark has the selected letters that the
  program of the nodes computes from the tuple, the labels and the variables of the marks;
* `shiftRefTok`, `tokens_shiftRefs`, `shiftSelProgram`, `shiftValsProgram`: the compact values placed after a program, their node
  references moved by its length, read off their tokens;
* `phiAddrProgram`, `renameTok`, `tokens_mapAddr`, `renameExprProgram`: the address map of a table, and a compressed expression
  with the addresses of all its word nodes moved through it (`CExpr.mapAddr`), read off its tokens;
* `decoSelLetters_append_shiftRefs`, `lookup_ne_none_of_mem`: a term placed after a program reads the letters it
  reads in its own program;
* `wordInOffsets`, `inLiftsC_eq`, `wordRatios`, `wordInOffsets_eq`, `wordInLiftsProgram`: the lifts of the inputs of the
  word nodes, from their left lifts and the permutations of the input and output words of each word node, read off
  the table of the word program.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB tableB ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run zipP zipP_run flattenProgram
  flattenProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (DecoTok decoTokBits decoSelBits isNatProgram isNatProgram_run addP addP_run
  singleProgram singleProgram_run orBP orBP_run optCaseE optCaseE_run selToksProgram selToksProgram_run tokensP tokensP_run letterSlots
  SlotCtx slotCtxBits varOfLab nodeSlots' startSlot selOne lookup_eq_idxOf)

/-! ## The context of the start reading -/

section Slots

variable {L : ExactFieldPresentation} {R : RecordDatum L} {d : ℕ} (lo : Letter → Fin R.letters)
  (slot0 : (a : Fin R.letters) → Fin (R.readerCount a))

/-- **The reading of the start marks at a tuple** (Lemma 14.34): the letters `lo`, the slot of the start of
a label read in the tuple at the variable of its first mark (`slot0` where it does not decode), and the values `vals`
of the decorations. -/
def marksReading (marks : List ((ℕ × ℕ) × ℕ)) (y : List (Fin d)) (vals : ℕ → R.Perms) : DecoReading R :=
  ⟨lo, fun lab a => startSlot slot0 ((marks.lookup lab).bind fun v => y[v]?) a, vals⟩

/-- **The reading of the start marks has the selected letters that the program of the nodes computes** from the
tuple, the labels and the variables of the marks. -/
theorem letterSlots_marksReading (marks : List ((ℕ × ℕ) × ℕ)) (y : List (Fin d)) (vals : ℕ → R.Perms)
    (n : DecoNode) :
    letterSlots (marksReading lo slot0 marks y vals) n =
      nodeSlots' lo slot0 (y, (marks.map Prod.fst, marks.map Prod.snd)) n := by
  rcases n with _ | ⟨⟨x, b⟩, lab⟩ | ⟨l, r⟩ | i | ⟨h, i⟩
  · rfl
  · have hv : varOfLab (y, (marks.map Prod.fst, marks.map Prod.snd)) lab =
        (marks.lookup lab).bind fun v => y[v]? := by
      unfold varOfLab
      rw [lookup_eq_idxOf]
    simp only [letterSlots, nodeSlots', DecoReading.selOf, selOne, hv, marksReading, DecoLetter.dual]
    rfl
  · rfl
  · rfl
  · rfl

variable {J : Type} {eJ : BitEncoding J}

/-- **The context of the start reading as a program** (Lemma 14.34): the tuple, then the labels and the variables of
the start marks. -/
def routeSlotCtxP (yP : Program J (List (Fin d)) eJ (listBitEncoding (finBitEncoding d)))
    (marksProgram : Program J (List ((ℕ × ℕ) × ℕ)) eJ (listBitEncoding (prodBitEncoding (prodBitEncoding NB NB) NB))) :
    Program J (SlotCtx d) eJ (slotCtxBits d) :=
  yP.fanout (((mapFramedList (projectFirst (prodBitEncoding NB NB) NB)).comp marksProgram).fanout
    ((mapFramedList (projectSecond (prodBitEncoding NB NB) NB)).comp marksProgram))

/-- Running the program `routeSlotCtxP yP marksProgram` on `j` returns `(yP.run j, ((marksProgram.run j).map
Prod.fst, (marksProgram.run j).map Prod.snd))`. -/
@[simp] theorem routeSlotCtxProgram_run (yP : Program J (List (Fin d)) eJ (listBitEncoding (finBitEncoding d)))
    (marksProgram : Program J (List ((ℕ × ℕ) × ℕ)) eJ (listBitEncoding (prodBitEncoding (prodBitEncoding NB NB) NB)))
    (j : J) :
    (routeSlotCtxP yP marksProgram).run j = (yP.run j, ((marksProgram.run j).map Prod.fst, (marksProgram.run j).map Prod.snd)) := by
  simp only [routeSlotCtxP, Program.fanout_run, Program.comp_run, mapFramedList_run]
  rfl

end Slots

/-! ## The compact values placed after a program -/

section Shift

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **A token with its node moved by `n`**: the node of a reference and of a duplicated reference. -/
def shiftRefTok {G : Type} (n : ℕ) (t : DecoTok R G) : DecoTok R G :=
  (t.1, t.2.1, if t.1 = 1 ∨ t.1 = 3 then t.2.2.1 + n else t.2.2.1, t.2.2.2)

/-- **The tokens of a term with its nodes moved are its tokens with their nodes moved.** -/
theorem tokens_shiftRefs {G : Type} [Inhabited G] (n : ℕ) :
    ∀ σ : DecoSel R G, (σ.shiftRefs n).tokens = σ.tokens.map (shiftRefTok n)
  | .lit _ => by simp [DecoSel.shiftRefs, DecoSel.tokens, shiftRefTok]
  | .ref _ _ _ => by simp [DecoSel.shiftRefs, DecoSel.tokens, shiftRefTok]
  | .cat x y => by
      simp [DecoSel.shiftRefs, DecoSel.tokens, shiftRefTok, tokens_shiftRefs n x, tokens_shiftRefs n y]
  | .dupRef _ _ _ _ => by simp [DecoSel.shiftRefs, DecoSel.tokens, shiftRefTok]

/-- **A token with its node moved**, on `(token, n)`, as a program. -/
def shiftRefTokProgram : Program (DecoTok R ℕ × ℕ) (DecoTok R ℕ) (prodBitEncoding (decoTokBits NB) NB) (decoTokBits NB) :=
  let t : Program (DecoTok R ℕ × ℕ) (DecoTok R ℕ) (prodBitEncoding (decoTokBits NB) NB) (decoTokBits NB) :=
    projectFirst _ _
  let n : Program (DecoTok R ℕ × ℕ) ℕ (prodBitEncoding (decoTokBits NB) NB) NB := projectSecond _ _
  (tokTagOfProgram t).fanout ((tokSelOfProgram t).fanout ((ifProgram (orBP (isNatProgram (tokTagOfProgram t) 1) (isNatProgram (tokTagOfProgram t) 3))
    (addP (tokNodeOfProgram t) n) (tokNodeOfProgram t)).fanout ((tokMemOfProgram t).fanout (tokObOfProgram t))))

/-- Running the program `shiftRefTokProgram (R := R)` on `(t, n)` returns `shiftRefTok n t`. -/
@[simp] theorem shiftRefTokProgram_run (t : DecoTok R ℕ) (n : ℕ) : (shiftRefTokProgram (R := R)).run (t, n) = shiftRefTok n t := by
  obtain ⟨tag, s, i, m, b⟩ := t
  simp only [shiftRefTokProgram, Program.fanout_run, tokTagOfProgram_run, tokSelOfProgram_run, tokNodeOfProgram_run, tokMemOfProgram_run,
    tokObOfProgram_run, ifProgram_run, orBP_run, isNatProgram_run, addP_run, projectFirst_run, projectSecond_run, shiftRefTok]
  by_cases h : tag = 1 ∨ tag = 3
  · rcases h with h | h <;> subst h <;> simp
  · simp only [not_or] at h
    simp [h.1, h.2]

/-- **A term with its nodes moved by `n`**, on `(term, n)`, as a program over its tokens. -/
def shiftSelProgram : Program (DecoSel R ℕ × ℕ) (DecoSel R ℕ) (prodBitEncoding (decoSelBits NB) NB) (decoSelBits NB) :=
  Program.ofEncodedWord (decoSelBits NB) ((encodeAsBits (listBitEncoding (decoTokBits NB))).comp
    (mapWithProgram ((selToksProgram (R := R)).comp (projectFirst _ _))
      ((shiftRefTokProgram (R := R)).comp ((entProgram _).fanout (inProgram (projectSecond _ _))))))
    (fun z => z.1.shiftRefs z.2) fun z => by
      obtain ⟨σ, n⟩ := z
      simp only [Program.comp_run, encodeAsBits_run, mapWithProgram_run, Program.fanout_run, entProgram_run, inProgram_run,
        projectFirst_run, projectSecond_run, selToksProgram_run, shiftRefTokProgram_run]
      show _ = (listBitEncoding (decoTokBits NB)).encode (σ.shiftRefs n).tokens
      rw [tokens_shiftRefs]

/-- Running the program `shiftSelProgram` on `(σ, n)` returns `σ.shiftRefs n`. -/
@[simp] theorem shiftSelProgram_run (σ : DecoSel R ℕ) (n : ℕ) : (shiftSelProgram (R := R)).run (σ, n) = σ.shiftRefs n := rfl

variable {J : Type} {eJ : BitEncoding J}

/-- **Listed values with their nodes moved**, the values and the number read off the input, as a program. -/
def shiftValsProgram (vals : Program J (List (ℕ × DecoSel R ℕ)) eJ (listBitEncoding (prodBitEncoding NB (decoSelBits NB))))
    (n : Program J ℕ eJ NB) :
    Program J (List (ℕ × DecoSel R ℕ)) eJ (listBitEncoding (prodBitEncoding NB (decoSelBits NB))) :=
  mapWithProgram vals (((projectFirst NB _).comp (entProgram _)).fanout
    ((shiftSelProgram (R := R)).comp (((projectSecond NB _).comp (entProgram _)).fanout (inProgram n))))

/-- Running the program `shiftValsProgram vals n` on `j` returns `(vals.run j).map fun t => (t.1,
t.2.shiftRefs (n.run j))`. -/
@[simp] theorem shiftValsProgram_run
    (vals : Program J (List (ℕ × DecoSel R ℕ)) eJ (listBitEncoding (prodBitEncoding NB (decoSelBits NB))))
    (n : Program J ℕ eJ NB) (j : J) :
    (shiftValsProgram vals n).run j = (vals.run j).map fun t => (t.1, t.2.shiftRefs (n.run j)) := by
  simp only [shiftValsProgram, mapWithProgram_run, Program.fanout_run, Program.comp_run, entProgram_run, inProgram_run, projectFirst_run,
    projectSecond_run, shiftSelProgram_run]

end Shift

/-! ## The addresses of the word nodes moved through the address map -/

section Rename

/-- **The address map of a table as a program** (`phiOf`), on `(address, table)`: the paired address on the table,
the address itself off it. -/
def phiAddrProgram : Program (ℕ × List (ℕ × ℕ)) ℕ (prodBitEncoding NB tableB) NB :=
  let a : Program (ℕ × List (ℕ × ℕ)) ℕ (prodBitEncoding NB tableB) NB := projectFirst _ _
  let tab : Program (ℕ × List (ℕ × ℕ)) (List (ℕ × ℕ)) (prodBitEncoding NB tableB) tableB := projectSecond _ _
  optCaseE ((firstOptionalValueForKey NB NB).comp (a.fanout (((mapFramedList (projectFirst NB NB)).comp tab).fanout
    ((mapFramedList (projectSecond NB NB)).comp tab)))) (projectFirst NB _) a

/-- Running the program `phiAddrProgram` on `(a, tab)` returns `KeyRuns.phiOf tab a`. -/
@[simp] theorem phiAddrProgram_run (a : ℕ) (tab : List (ℕ × ℕ)) : phiAddrProgram.run (a, tab) = KeyRuns.phiOf tab a := by
  have h1 : List.map (projectFirst NB NB).run tab = tab.map Prod.fst := rfl
  have h2 : List.map (projectSecond NB NB).run tab = tab.map Prod.snd := rfl
  simp only [phiAddrProgram, optCaseE_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    mapFramedList_run, firstOptionalValueForKey_run, h1, h2, ← lookup_eq_idxOf]
  unfold KeyRuns.phiOf
  cases tab.lookup a <;> rfl

/-- **A token with the addresses of its word node moved by `r`**: the two ports of a table entry, the port of an
identity, of a cup and of a cap. -/
def renameTok (r : ℕ × Bool → ℕ × Bool) (t : CToken) : CToken :=
  if t.1 = 2 then (t.1, t.2.1, r t.2.2.1, r t.2.2.2)
  else if t.1 = 3 ∨ t.1 = 4 ∨ t.1 = 5 then (t.1, t.2.1, r t.2.2.1, t.2.2.2) else t

/-- **The tokens of an expression with the addresses of its word nodes moved are its tokens with their ports
moved.** -/
theorem tokens_mapAddr {n : ℕ} {S : CouponSignature n} (r : ℕ × Bool → ℕ × Bool) :
    ∀ c : CExpr S, (c.mapAddr r).tokens = c.tokens.map (renameTok r)
  | .occ _ => rfl
  | .read _ => rfl
  | .table _ _ _ => rfl
  | .identity _ => rfl
  | .cup _ => rfl
  | .cap _ => rfl
  | .select ls => by
      show (CExpr.select ls).tokens = (CExpr.select ls).tokens.map (renameTok r)
      simp [CExpr.tokens, renameTok, Function.comp_def]
  | .comp f g => by
      simp only [CExpr.mapAddr, CExpr.tokens, List.map_append, tokens_mapAddr r f, tokens_mapAddr r g]
      rfl
  | .tensor f g => by
      simp only [CExpr.mapAddr, CExpr.tokens, List.map_append, tokens_mapAddr r f, tokens_mapAddr r g]
      rfl

/-- **A token with the addresses of its word node moved through the address map of a table**, on `(token, table)`, as
a program. -/
def renameTokProgram : Program (CToken × List (ℕ × ℕ)) CToken (prodBitEncoding ctokenBits tableB) ctokenBits :=
  let I := prodBitEncoding ctokenBits tableB
  let t : Program (CToken × List (ℕ × ℕ)) CToken I ctokenBits := projectFirst _ _
  let tab : Program (CToken × List (ℕ × ℕ)) (List (ℕ × ℕ)) I tableB := projectSecond _ _
  let tag : Program _ ℕ I NB := (projectFirst NB _).comp t
  let num : Program _ ℕ I NB := (projectFirst NB _).comp ((projectSecond NB _).comp t)
  let q1 : Program _ (ℕ × Bool) I PB :=
    (projectFirst PB PB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp t))
  let q2 : Program _ (ℕ × Bool) I PB :=
    (projectSecond PB PB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp t))
  let m1 : Program _ (ℕ × Bool) I PB :=
    (phiAddrProgram.comp (((projectFirst NB BB).comp q1).fanout tab)).fanout ((projectSecond NB BB).comp q1)
  let m2 : Program _ (ℕ × Bool) I PB :=
    (phiAddrProgram.comp (((projectFirst NB BB).comp q2).fanout tab)).fanout ((projectSecond NB BB).comp q2)
  ifProgram (isNatProgram tag 2) (tag.fanout (num.fanout (m1.fanout m2)))
    (ifProgram (orBP (isNatProgram tag 3) (orBP (isNatProgram tag 4) (isNatProgram tag 5))) (tag.fanout (num.fanout (m1.fanout q2))) t)

/-- Running the program `renameTokProgram` on `(t, tab)` returns `renameTok (fun q => (KeyRuns.phiOf tab
q.1, q.2)) t`. -/
@[simp] theorem renameTokProgram_run (t : CToken) (tab : List (ℕ × ℕ)) :
    renameTokProgram.run (t, tab) = renameTok (fun q => (KeyRuns.phiOf tab q.1, q.2)) t := by
  obtain ⟨tag, num, ⟨i, b⟩, ⟨j, c⟩⟩ := t
  simp only [renameTokProgram, ifProgram_run, isNatProgram_run, orBP_run, Program.fanout_run, Program.comp_run, projectFirst_run,
    projectSecond_run, phiAddrProgram_run, renameTok]
  by_cases h2 : tag = 2
  · subst h2
    simp
  · by_cases h3 : tag = 3 ∨ tag = 4 ∨ tag = 5
    · rcases h3 with h | h | h <;> subst h <;> simp
    · simp only [not_or] at h3
      simp [h2, h3.1, h3.2.1, h3.2.2]

/-- **A compressed expression with the addresses of its word nodes moved through the address map of a table**, on
`(expression, table)`, as a program over its tokens. -/
def renameExprProgram {L : ExactFieldPresentation} {R : RecordDatum L} :
    Program (CExpr R.signature × List (ℕ × ℕ)) (CExpr R.signature) (prodBitEncoding compressBits tableB)
      compressBits :=
  Program.ofEncodedWord compressBits ((encodeAsBits (listBitEncoding ctokenBits)).comp
    (mapWithProgram ((tokensP (R := R)).comp (projectFirst _ _))
      (renameTokProgram.comp ((entProgram _).fanout (inProgram (projectSecond _ _))))))
    (fun z => z.1.mapAddr fun q => (KeyRuns.phiOf z.2 q.1, q.2)) fun z => by
      obtain ⟨c, tab⟩ := z
      simp only [Program.comp_run, encodeAsBits_run, mapWithProgram_run, Program.fanout_run, entProgram_run, inProgram_run,
        projectFirst_run, projectSecond_run, tokensP_run, renameTokProgram_run]
      rw [compressBits_encode, tokens_mapAddr]

/-- Running the program `renameExprProgram` on `(c, tab)` returns `c.mapAddr fun q => (KeyRuns.phiOf tab
q.1, q.2)`. -/
@[simp] theorem renameExprProgram_run {L : ExactFieldPresentation} {R : RecordDatum L} (c : CExpr R.signature)
    (tab : List (ℕ × ℕ)) :
    (renameExprProgram (R := R)).run (c, tab) = c.mapAddr fun q => (KeyRuns.phiOf tab q.1, q.2) := rfl

end Rename

/-! ## The letters of the merged table -/

section TableLetters

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L}

/-- **A term placed after a program reads the letters it reads in its own program.** -/
theorem decoSelLetters_append_shiftRefs {G : Type} (lo : Letter → Fin R₀.letters) (P E : DecoProgram) :
    ∀ σ : DecoSel R₀ G, decoSelLetters lo (P ++ E.shiftRefs P.length) (σ.shiftRefs P.length) = decoSelLetters lo E σ
  | .lit _ => rfl
  | .ref _ _ _ => by simp only [DecoSel.shiftRefs, decoSelLetters, decoWordAt_append_shiftRefs]
  | .cat x y => by
      simp only [DecoSel.shiftRefs, decoSelLetters, decoSelLetters_append_shiftRefs lo P E x,
        decoSelLetters_append_shiftRefs lo P E y]
  | .dupRef _ _ _ _ => rfl

/-- A key of a table has a value. -/
theorem lookup_ne_none_of_mem {β : Type} : ∀ {l : List (ℕ × β)} {a : ℕ}, a ∈ l.map Prod.fst → l.lookup a ≠ none
  | [], _, h => by simp at h
  | (k, v) :: l, a, h => by
      by_cases hak : a = k
      · subst hak
        simp [List.lookup]
      · simp only [List.map_cons, List.mem_cons, hak, false_or] at h
        have hb : (a == k) = false := by simpa using hak
        simp only [List.lookup, hb]
        exact lookup_ne_none_of_mem h

end TableLetters

/-! ## The lifts of the inputs of the word nodes -/

section InLifts

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)

/-- **The relative lifts of the inputs of the word nodes of an expression**, in the order of the word nodes: at a word
node the inverse permutation of its input word, the lifts of the first arm of a tensor product moved by the inverse
permutation of the output word of the second arm (as `wordLeftOffsets`). -/
def wordInOffsets : CExpr R₀.signature → List H
  | .table l s t => [(wordPerm T.σ (inLettersC X ws (.table l s t)))⁻¹]
  | .identity q => [(wordPerm T.σ (inLettersC X ws (.identity q)))⁻¹]
  | .cup q => [(wordPerm T.σ (inLettersC X ws (.cup q)))⁻¹]
  | .cap q => [(wordPerm T.σ (inLettersC X ws (.cap q)))⁻¹]
  | .comp f g => wordInOffsets f ++ wordInOffsets g
  | .tensor f g => (wordInOffsets f).map (· * (wordPerm T.σ (outLettersC X ws g))⁻¹) ++ wordInOffsets g
  | _ => []

/-- There is one word input offset per word. -/
theorem length_wordInOffsets : ∀ c : CExpr R₀.signature, (wordInOffsets T X ws c).length = nWord c
  | .table _ _ _ => rfl
  | .identity _ => rfl
  | .cup _ => rfl
  | .cap _ => rfl
  | .occ _ => rfl
  | .read _ => rfl
  | .select _ => rfl
  | .comp f g => by
      simp only [wordInOffsets, List.length_append, length_wordInOffsets f, length_wordInOffsets g, nWord]
  | .tensor f g => by
      simp only [wordInOffsets, List.length_append, List.length_map, length_wordInOffsets f, length_wordInOffsets g,
        nWord]

/-- **The lifts of the inputs of the word nodes at a right lift are the relative lifts moved by it.** -/
theorem inLiftsC_eq : ∀ (ρ : H) (c : CExpr R₀.signature),
    inLiftsC (EvenProg.inPC T X ws) (EvenProg.outPC T X ws) ρ c = (wordInOffsets T X ws c).map fun h => [h * ρ]
  | ρ, .comp f g => by
      simp only [inLiftsC, wordInOffsets, List.map_append, inLiftsC_eq ρ f, inLiftsC_eq ρ g]
  | ρ, .tensor f g => by
      simp only [inLiftsC, wordInOffsets, List.map_append, List.map_map, inLiftsC_eq _ f, inLiftsC_eq ρ g]
      congr 1
      refine List.map_congr_left fun h _ => ?_
      simp [EvenProg.outPC, mul_assoc]
  | ρ, .table _ _ _ => by simp [inLiftsC, wordInOffsets, permLift, EvenProg.inPC]
  | ρ, .identity _ => by simp [inLiftsC, wordInOffsets, permLift, EvenProg.inPC]
  | ρ, .cup _ => by simp [inLiftsC, wordInOffsets, permLift, EvenProg.inPC]
  | ρ, .cap _ => by simp [inLiftsC, wordInOffsets, permLift, EvenProg.inPC]
  | _, .occ _ => rfl
  | _, .read _ => rfl
  | _, .select _ => rfl

/-- **The ratios of the word nodes of an expression**, in the order of the word nodes: the inverse permutation of the
input word of a word node times the permutation of its output word. -/
def wordRatios : CExpr R₀.signature → List H
  | .table l s t =>
      [(wordPerm T.σ (inLettersC X ws (.table l s t)))⁻¹ * wordPerm T.σ (outLettersC X ws (.table l s t))]
  | .identity q =>
      [(wordPerm T.σ (inLettersC X ws (.identity q)))⁻¹ * wordPerm T.σ (outLettersC X ws (.identity q))]
  | .cup q => [(wordPerm T.σ (inLettersC X ws (.cup q)))⁻¹ * wordPerm T.σ (outLettersC X ws (.cup q))]
  | .cap q => [(wordPerm T.σ (inLettersC X ws (.cap q)))⁻¹ * wordPerm T.σ (outLettersC X ws (.cap q))]
  | .comp f g => wordRatios f ++ wordRatios g
  | .tensor f g => wordRatios f ++ wordRatios g
  | _ => []

/-- There is one word ratio per word. -/
theorem length_wordRatios : ∀ c : CExpr R₀.signature, (wordRatios T X ws c).length = nWord c
  | .table _ _ _ => rfl
  | .identity _ => rfl
  | .cup _ => rfl
  | .cap _ => rfl
  | .occ _ => rfl
  | .read _ => rfl
  | .select _ => rfl
  | .comp f g => by simp only [wordRatios, List.length_append, length_wordRatios f, length_wordRatios g, nWord]
  | .tensor f g => by simp only [wordRatios, List.length_append, length_wordRatios f, length_wordRatios g, nWord]

/-- **The relative lifts of the inputs are the ratios times the relative left lifts**, word node by word node. -/
theorem wordInOffsets_eq : ∀ c : CExpr R₀.signature,
    wordInOffsets T X ws c = ((wordRatios T X ws c).zip (wordLeftOffsets T X ws c)).map fun p => p.1 * p.2
  | .table _ _ _ => by simp [wordInOffsets, wordRatios, wordLeftOffsets]
  | .identity _ => by simp [wordInOffsets, wordRatios, wordLeftOffsets]
  | .cup _ => by simp [wordInOffsets, wordRatios, wordLeftOffsets]
  | .cap _ => by simp [wordInOffsets, wordRatios, wordLeftOffsets]
  | .occ _ => rfl
  | .read _ => rfl
  | .select _ => rfl
  | .comp f g => by
      rw [wordInOffsets, wordRatios, wordLeftOffsets, List.zip_append (by rw [length_wordRatios,
        length_wordLeftOffsets]), List.map_append, ← wordInOffsets_eq f, ← wordInOffsets_eq g]
  | .tensor f g => by
      rw [wordInOffsets, wordRatios, wordLeftOffsets, List.zip_append (by rw [length_wordRatios, List.length_map,
        length_wordLeftOffsets]), List.map_append, ← wordInOffsets_eq g, wordInOffsets_eq f, List.zip_map_right,
        List.map_map, List.map_map]
      congr 1
      refine List.map_congr_left fun p _ => ?_
      simp [mul_assoc]

/-- **The permutation of the input word of the node of a token**: of the input port word of a table, of the port
word of an identity, of the dual word and the word at a cap; `1` otherwise. -/
def inTokPerm (t : CToken) : H :=
  if t.1 = 2 ∨ t.1 = 3 then portWordPerm T X ws t.2.2.1
  else if t.1 = 5 then portWordPerm T X ws t.2.2.1 * dualPortPerm T X ws t.2.2.1
  else 1

/-- **The ratio of the node of a token**: at a word node the inverse permutation of its input word times the
permutation of its output word; none at the other tokens. -/
def ratioTok (t : CToken) : List H :=
  if t.1 = 2 ∨ t.1 = 3 ∨ t.1 = 4 ∨ t.1 = 5 then [(inTokPerm T X ws t)⁻¹ * tokenPerm T X ws t] else []

/-- **The ratios of the tokens of an expression are the ratios of its word nodes.** -/
theorem flatMap_ratioTok : ∀ c : CExpr R₀.signature, c.tokens.flatMap (ratioTok T X ws) = wordRatios T X ws c
  | .occ _ => by simp [CExpr.tokens, ratioTok, wordRatios]
  | .read _ => by simp [CExpr.tokens, ratioTok, wordRatios]
  | .table _ _ _ => by
      simp [CExpr.tokens, ratioTok, wordRatios, inTokPerm, tokenPerm, portWordPerm, inLettersC, outLettersC]
  | .identity _ => by
      simp [CExpr.tokens, ratioTok, wordRatios, inTokPerm, tokenPerm, portWordPerm, inLettersC, outLettersC]
  | .cup _ => by
      simp [CExpr.tokens, ratioTok, wordRatios, inTokPerm, tokenPerm, portWordPerm, dualPortPerm, inLettersC,
        outLettersC, wordPerm_append]
  | .cap _ => by
      simp [CExpr.tokens, ratioTok, wordRatios, inTokPerm, tokenPerm, portWordPerm, dualPortPerm, inLettersC,
        outLettersC, wordPerm_append]
  | .select _ => by
      simp [CExpr.tokens, ratioTok, wordRatios, CExpr.letterTok]
  | .comp f g => by
      simp only [CExpr.tokens, List.flatMap_append, flatMap_ratioTok f, flatMap_ratioTok g, wordRatios]
      simp [ratioTok]
  | .tensor f g => by
      simp only [CExpr.tokens, List.flatMap_append, flatMap_ratioTok f, flatMap_ratioTok g, wordRatios]
      simp [ratioTok]

/-- The permutation of the input word of the node of a token, read off the table of the word program. -/
def inTokPermOf (table : List (H × H)) (t : CToken) : H :=
  if t.1 = 2 ∨ t.1 = 3 then (if t.2.2.1.2 then (table.getD t.2.2.1.1 (1, 1)).2 else (table.getD t.2.2.1.1 (1, 1)).1)
  else if t.1 = 5 then
    (if t.2.2.1.2 then (table.getD t.2.2.1.1 (1, 1)).2 else (table.getD t.2.2.1.1 (1, 1)).1) *
      (if t.2.2.1.2 then (table.getD t.2.2.1.1 (1, 1)).1 else (table.getD t.2.2.1.1 (1, 1)).2)
  else 1

/-- **The permutation of the input word of a token read off the table is that of the input word of its node.** -/
theorem inTokPermOf_table (t : CToken) : inTokPermOf (wordPermTable T X ws) t = inTokPerm T X ws t := by
  unfold inTokPermOf inTokPerm
  simp only [portWordPerm_table, dualPortPerm_table]

variable [Fintype H] (letterP : Program (ℕ × Bool) ℕ PB NB) (letter_run : ∀ x, letterP.run x = (X.letterOf x).val)

/-- **The permutation of the input word of the node of a token** read off the table of the word program, as a
program. -/
def inTokPermProgram : Program (CToken × List (H × H)) H (prodBitEncoding ctokenBits (liftTableBits H)) (liftBits H) :=
  let E := liftBits H
  let I := prodBitEncoding ctokenBits (liftTableBits H)
  let tok : Program _ CToken I ctokenBits := projectFirst _ _
  let tab : Program _ (List (H × H)) I (liftTableBits H) := projectSecond _ _
  let tag : Program _ ℕ I NB := (projectFirst NB _).comp tok
  let q1 : Program _ (ℕ × Bool) I PB :=
    (projectFirst PB PB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp tok))
  let get : Program _ (H × H) I (liftPairBits H) :=
    (selectFramedListGetD (liftPairBits H) (1, 1)).comp (((projectFirst NB BB).comp q1).fanout tab)
  let flag : Program _ Bool I BB := (projectSecond NB BB).comp q1
  let port : Program _ H I E := ifProgram flag ((projectSecond E E).comp get) ((projectFirst E E).comp get)
  let dualPort : Program _ H I E := ifProgram flag ((projectFirst E E).comp get) ((projectSecond E E).comp get)
  ifProgram (orBP (isNatProgram tag 2) (isNatProgram tag 3)) port
    (ifProgram (isNatProgram tag 5) (mulHProgram.comp (port.fanout dualPort)) (constant I E 1))

/-- Running the program `inTokPermProgram (H := H)` on `(t, table)` returns `inTokPermOf table t`. -/
theorem inTokPermProgram_run (t : CToken) (table : List (H × H)) :
    (inTokPermProgram (H := H)).run (t, table) = inTokPermOf table t := by
  obtain ⟨tag, num, ⟨i₁, b₁⟩, q₂⟩ := t
  simp only [inTokPermProgram, ifProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    isNatProgram_run, orBP_run, constant_run, selectFramedListGetD_run, mulHProgram_run, inTokPermOf,
    List.getD_eq_getElem?_getD]
  by_cases h23 : tag = 2 ∨ tag = 3
  · rcases h23 with h | h <;> subst h <;> cases b₁ <;> simp
  · simp only [not_or] at h23
    by_cases h5 : tag = 5
    · subst h5
      cases b₁ <;> simp
    · simp [h23.1, h23.2, h5]

/-- **The ratio of the node of a token** read off the table of the word program, as a program. -/
def ratioTokProgram : Program (CToken × List (H × H)) (List H) (prodBitEncoding ctokenBits (liftTableBits H))
    (listBitEncoding (liftBits H)) :=
  let tag : Program (CToken × List (H × H)) ℕ (prodBitEncoding ctokenBits (liftTableBits H)) NB :=
    (projectFirst NB _).comp (projectFirst ctokenBits (liftTableBits H))
  ifProgram (orBP (isNatProgram tag 2) (orBP (isNatProgram tag 3) (orBP (isNatProgram tag 4) (isNatProgram tag 5))))
    (singleProgram (mulHProgram.comp ((invHProgram.comp inTokPermProgram).fanout (tokenPermProgram T))))
    (constant _ (listBitEncoding (liftBits H)) [])

/-- Running the program `ratioTokProgram T` on `(t, wordPermTable T X ws)` returns `ratioTok T X ws t`. -/
theorem ratioTokProgram_run (t : CToken) : (ratioTokProgram T).run (t, wordPermTable T X ws) = ratioTok T X ws t := by
  simp only [ratioTokProgram, ifProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run, isNatProgram_run, orBP_run,
    singleProgram_run, mulHProgram_run, invHProgram_run, inTokPermProgram_run, tokenPermProgram_run, inTokPermOf_table,
    tokenPermOf_table, constant_run, ratioTok]
  obtain ⟨tag, rest⟩ := t
  by_cases h : tag = 2 ∨ tag = 3 ∨ tag = 4 ∨ tag = 5
  · rcases h with h | h | h | h <;> subst h <;> simp
  · simp only [not_or] at h
    simp [h.1, h.2.1, h.2.2.1, h.2.2.2]

/-- **The relative lifts of the inputs of the word nodes**, from the tokens of the compressed expression and its word
program: the ratios of its word nodes times their relative left lifts, as a program. -/
def wordInLiftsProgram : Program (List CToken × WordProgram) (List H)
    (prodBitEncoding (listBitEncoding ctokenBits) (listBitEncoding wordNodeBits)) (listBitEncoding (liftBits H)) :=
  let I := prodBitEncoding (listBitEncoding ctokenBits) (listBitEncoding wordNodeBits)
  let toks : Program _ (List CToken) I (listBitEncoding ctokenBits) := projectFirst _ _
  let table := (wordPermTableProgram T X letterP letter_run).comp (projectSecond _ (listBitEncoding wordNodeBits))
  let ratios : Program _ (List H) I (listBitEncoding (liftBits H)) :=
    flattenProgram (mapWithProgram toks ((ratioTokProgram T).comp ((entProgram _).fanout (inProgram table))))
  (mapFramedList mulHProgram).comp (zipP 1 ratios (wordLeftLiftsProgram T X letterP letter_run))

/-- **The program lists the relative lifts of the inputs of the word nodes.** -/
theorem wordInLiftsProgram_run (c : CExpr R₀.signature) :
    (wordInLiftsProgram T X letterP letter_run).run (c.tokens, ws) = wordInOffsets T X ws c := by
  have hr : ∀ t, (ratioTokProgram T).run (t, wordPermTable T X ws) = ratioTok T X ws t := ratioTokProgram_run T X ws
  have hm : (mulHProgram (H := H)).run = fun p => p.1 * p.2 := funext mulHProgram_run
  simp only [wordInLiftsProgram, Program.comp_run, mapFramedList_run, zipP_run, flattenProgram_run, mapWithProgram_run,
    Program.fanout_run, entProgram_run, inProgram_run, projectFirst_run, projectSecond_run, wordPermTableProgram_run, hr,
    wordLeftLiftsProgram_run, hm]
  rw [← List.flatMap_def, flatMap_ratioTok, wordInOffsets_eq]

end InLifts

end SymPlGH.Record.Direct
