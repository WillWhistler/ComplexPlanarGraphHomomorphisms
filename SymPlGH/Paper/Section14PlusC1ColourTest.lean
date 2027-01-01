module

public import SymPlGH.Paper.Section14PlusC1SeamConcrete
public import SymPlGH.Paper.Section14PlusTextDiscPrime
public import SymPlGH.Paper.Section14PlusHidCarriers
public import SymPlGH.Paper.Section14RecordPlusRunsStarts
public import SymPlGH.Paper.Section14RecordPlusRunsChainCutStarts
public import SymPlGH.Paper.Section14RecordPlusDecoRunStarts
public import SymPlGH.Paper.Section14PlusLocalExpandP
public import SymPlGH.Even.Direct.Cut.CutLetterProgram
public import SymPlGH.Even.Direct.Cut.CutBuildTrans
public import SymPlGH.Even.Direct.RecordWordBridge
public import SymPlGH.Even.Direct.Core.CoreWordLens

/-!
# The colour bit at a carrier of a local tensor (proof of Lemma 14.36)

The colour bit `colAt` at a letter `(o, j)` of an expression is the colour of the letter `j` of its leaf `o`. The
leaves of an expression, in order, are read off its postfix tokens: the tokens of tag below `7` are the first tokens
of the leaves (`tokens_filter_heads`). At a carrier of a turn the leaf is a cup, a cap or a table
(`hidCarriers_portLeaf`), whose letters are letters of port words; the colour of the letter `j` of a port word is found by
the walk down the word program, never expanding a word (`portBitP`). So the colour bit at a carrier of the written-out
local tensor of an entry of Rule 1 is a program on the carrier, the input and the index of the entry, from the
program of the local tensor (`c1ColP_exists`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section14Record
open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.StepsDiscs
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Decorations
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB BB PB ifProgram ifProgram_run andP andP_run dCB decoLetterAtProgram
  decoLetterAtProgram_run LabB wordNodeCodeProgram wordNodeCodeProgram_run)
open SymPlGH.Record.Direct.CutGraph (decoNodeProgram)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run mapWithProgram mapWithProgram_run inProgram
  inProgram_run entProgram entProgram_run filterWithProgram filterWithProgram_run wordLens wordLensProgram
  wordLensProgram_run word_length)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run leP leP_run ltP ltP_run subP subP_run)

/-! ## The leaves from the tokens -/

section Leaves

variable {n : ℕ} {S : CouponSignature n}

/-- A token of no leaf. -/
def ctokNone : CToken := (10, 0, (0, false), (0, false))

/-- The first token of an expression. -/
def headTok (c : CExpr S) : CToken := c.tokens.headD ctokNone

/-- **The first tokens of the leaves of an expression, in order**, are its tokens of tag below `7`. -/
theorem tokens_filter_heads : ∀ (c : CExpr S) (o : ℕ),
    c.tokens.filter (fun t => decide (t.1 < 7)) = (leavesFrom c o).map fun e => headTok e.2
  | .comp f g, o => by
      simp only [CExpr.tokens, List.filter_append, leavesFrom, List.map_append, tokens_filter_heads f o,
        tokens_filter_heads g (o + leafCount f)]
      simp
  | .tensor f g, o => by
      simp only [CExpr.tokens, List.filter_append, leavesFrom, List.map_append, tokens_filter_heads f o,
        tokens_filter_heads g (o + leafCount f)]
      simp
  | .occ k, o => by simp [CExpr.tokens, leavesFrom, headTok]
  | .read a, o => by simp [CExpr.tokens, leavesFrom, headTok]
  | .table l s t, o => by simp [CExpr.tokens, leavesFrom, headTok]
  | .identity w, o => by simp [CExpr.tokens, leavesFrom, headTok]
  | .cup w, o => by simp [CExpr.tokens, leavesFrom, headTok]
  | .cap w, o => by simp [CExpr.tokens, leavesFrom, headTok]
  | .select ls, o => by
      simp only [CExpr.tokens, leavesFrom, headTok, List.map_cons, List.map_nil, List.headD_cons]
      rw [List.filter_cons_of_pos (by decide)]
      congr 1
      rw [List.filter_eq_nil_iff]
      intro t ht
      obtain ⟨a, -, rfl⟩ := List.mem_map.mp ht
      simp

/-- In a list numbered in order from `o`, the entry numbered `x` is at the place `x - o`. -/
theorem find_numbered {β : Type} : ∀ (L : List (ℕ × β)) (o : ℕ), L.map Prod.fst = List.range' o L.length →
    ∀ x, o ≤ x → L.find? (fun e => e.1 == x) = L[x - o]?
  | [], _, _, _, _ => rfl
  | e :: L, o, h, x, hx => by
      simp only [List.map_cons, List.length_cons, List.range'_succ, List.cons.injEq] at h
      rw [List.find?_cons]
      by_cases hex : x = o
      · subst hex; simp [h.1]
      · have hne : (e.1 == x) = false := by rw [h.1]; simpa using Ne.symm hex
        rw [hne]
        simp only
        rw [find_numbered L (o + 1) h.2 x (by omega), show x - o = (x - (o + 1)) + 1 by omega,
          List.getElem?_cons_succ]

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- **The colour bit at a letter is the colour of the letter of its leaf** at the place of its number. -/
theorem colAt_leaves (c : CExpr P.R.signature) (z : ℕ × ℕ) :
    colAt Cat ws (leavesFrom c 0) z =
      (((leavesFrom c 0)[z.1]?).map fun e => ((leafLetterF Cat ws e.2 z.2).map (colF Cat)).getD false).getD false := by
  unfold colAt
  have hf := leavesFrom_fst c 0
  have hl : (leavesFrom c 0).length = leafCount c := by simpa using congrArg List.length hf
  rw [← hl] at hf
  rw [find_numbered _ 0 hf z.1 (Nat.zero_le _), Nat.sub_zero]
  cases (leavesFrom c 0)[z.1]? <;> rfl

/-- In a list numbered in order from `o`, an entry numbered `x` is at the place `x - o`. -/
theorem getElem?_numbered {β : Type} {L : List (ℕ × β)} {o : ℕ} (h : L.map Prod.fst = List.range' o L.length)
    {x : ℕ} {e : β} (he : (x, e) ∈ L) : L[x - o]? = some (x, e) := by
  obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.mp he
  have h1 : (L.map Prod.fst)[i]'(by simpa using hi) = x := by simp [hie]
  have h2 : (List.range' o L.length)[i]'(by simpa using hi) = o + i := by simp
  have hx : x = o + i := by rw [← h1, ← h2]; congr 1
  rw [show x - o = i by omega, List.getElem?_eq_getElem hi, hie]

/-- **A leaf whose letters are letters of port words**: a cup, a cap, an identity or a table. -/
def PortLeaf {n : ℕ} {S : CouponSignature n} : CExpr S → Prop
  | .cup _ => True
  | .cap _ => True
  | .identity _ => True
  | .table _ _ _ => True
  | _ => False

/-! ## The colour of a letter of a port word -/

/-- **The colour bit of the letter `j` of the word of a port**, read at the word of its node. -/
def portBit (ws : WordProgram) (q : ℕ × Bool) (j : ℕ) : Bool :=
  decide (j < (ws.word q.1).length) &&
    Cat.isColour ((ws.word q.1).getD (if q.2 then (ws.word q.1).length - 1 - j else j) (0, false))

variable {Cat} in
theorem portBit_eq (hinj : Cat.LettersApart) {ws : WordProgram} {q : ℕ × Bool}
    (hq : ∀ a ∈ portWordAt ws q, a ∈ Cat.letters) (j : ℕ) :
    portBit Cat ws q j = (((portWordAt ws q)[j]?).map fun a => colF Cat (P.X.letterOf a)).getD false := by
  unfold portBit
  obtain ⟨i, b⟩ := q
  by_cases hj : j < (ws.word i).length
  · cases b
    · have hm : (ws.word i)[j] ∈ portWordAt ws (i, false) := by simp [portWordAt]
      simp only [portWordAt, Bool.false_eq_true, ↓reduceIte, hj, decide_true, Bool.true_and,
        List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some, List.getD_eq_getElem _ _ hj]
      rw [colF_letter hinj (hq _ hm)]
    · have hlt : (ws.word i).length - 1 - j < (ws.word i).length := by omega
      have hj' : j < (WordNode.dualWord (ws.word i)).length := by simpa [WordNode.dualWord] using hj
      have hm : (WordNode.dualWord (ws.word i))[j] ∈ portWordAt ws (i, true) := by simp [portWordAt]
      have hd : (WordNode.dualWord (ws.word i))[j] = dualLetter ((ws.word i)[(ws.word i).length - 1 - j]) := by
        simp [WordNode.dualWord, List.getElem_reverse]
      simp only [portWordAt, ↓reduceIte, hj, decide_true, Bool.true_and, List.getElem?_eq_getElem hj',
        Option.map_some, Option.getD_some, List.getD_eq_getElem _ _ hlt]
      rw [colF_letter hinj (hq _ hm), hd]
      rfl
  · have hj' : ¬ j < (portWordAt ws (i, b)).length := by
      cases b <;> simpa [portWordAt, WordNode.dualWord] using hj
    simp only [hj, decide_false, Bool.false_and]
    rw [List.getElem?_eq_none (by omega)]
    rfl

/-- **The colour bit of the letter `j` of a leaf from its first token.** -/
def tokBit (ws : WordProgram) (t : CToken) (j : ℕ) : Bool :=
  if 3 ≤ t.1 ∧ t.1 ≤ 5 then portBit Cat ws t.2.2.1 j
  else if t.1 = 2 then
    (if j < (ws.word t.2.2.1.1).length then portBit Cat ws t.2.2.1 j
      else portBit Cat ws t.2.2.2 (j - (ws.word t.2.2.1.1).length))
  else false

variable {Cat} in
/-- **The colour bit of a letter of a leaf of port words is read off its first token.** -/
theorem tokBit_leaf (hinj : Cat.LettersApart) {ws : WordProgram}
    (hq : ∀ q, ∀ a ∈ portWordAt (Cat.plusProgram ws) q, a ∈ Cat.letters) {e : CExpr P.R.signature}
    (he : PortLeaf e) (j : ℕ) :
    tokBit Cat (Cat.plusProgram ws) (headTok e) j = ((leafLetterF Cat ws e j).map (colF Cat)).getD false := by
  cases e with
  | cup w => simp [tokBit, headTok, CExpr.tokens, leafLetterF, portBit_eq hinj (hq w), Option.map_map]; rfl
  | cap w => simp [tokBit, headTok, CExpr.tokens, leafLetterF, portBit_eq hinj (hq w), Option.map_map]; rfl
  | identity w => simp [tokBit, headTok, CExpr.tokens, leafLetterF, portBit_eq hinj (hq w), Option.map_map]; rfl
  | table l s t =>
      simp only [tokBit, headTok, CExpr.tokens, List.headD_cons, leafLetterF, ← length_portWordAt]
      simp only [show ¬ (3 ≤ 2 ∧ 2 ≤ 5) by omega, ↓reduceIte]
      split
      · rw [portBit_eq hinj (hq s)]; simp [Option.map_map]; rfl
      · rw [portBit_eq hinj (hq t)]; simp [Option.map_map]; rfl
  | _ => exact he.elim

variable {Cat} in
/-- **The colour bit at a letter of a leaf of port words**, from the first tokens of the leaves. -/
theorem colAt_tokBit (hinj : Cat.LettersApart) {ws : WordProgram}
    (hq : ∀ q, ∀ a ∈ portWordAt (Cat.plusProgram ws) q, a ∈ Cat.letters) (c : CExpr P.R.signature) (z : ℕ × ℕ)
    (hz : ∃ e, (z.1, e) ∈ leavesFrom c 0 ∧ PortLeaf e) :
    tokBit Cat (Cat.plusProgram ws) ((c.tokens.filter fun t => decide (t.1 < 7)).getD z.1 ctokNone) z.2 =
      colAt Cat ws (leavesFrom c 0) z := by
  obtain ⟨e, hmem, hpl⟩ := hz
  have hf := leavesFrom_fst c 0
  have hl : (leavesFrom c 0).length = leafCount c := by simpa using congrArg List.length hf
  rw [← hl] at hf
  have hget := getElem?_numbered hf hmem
  rw [Nat.sub_zero] at hget
  rw [colAt_leaves, hget, tokens_filter_heads c 0, List.getD_eq_getElem?_getD, List.getElem?_map, hget]
  exact tokBit_leaf hinj hq hpl z.2

end Leaves

/-! ## The programs -/

section Progs

variable {P : PlusData} (Cat : PlusCatalogue P) {J : Type} {eJ : BitEncoding J}

/-- The code of the node of a word program as a decorated node. -/
def liftCodeP : Program (WordNode ℕ ℕ) (ℕ × ℕ × ℕ × ℕ × Bool) wordNodeBits dCB :=
  let c0 : Program (WordNode ℕ ℕ) ℕ wordNodeBits NB := (projectFirst NB _).comp wordNodeCodeProgram
  let c1 : Program (WordNode ℕ ℕ) ℕ wordNodeBits NB :=
    (projectFirst NB NB).comp ((projectSecond NB _).comp wordNodeCodeProgram)
  let c2 : Program (WordNode ℕ ℕ) ℕ wordNodeBits NB :=
    (projectSecond NB NB).comp ((projectSecond NB _).comp wordNodeCodeProgram)
  (subP c0 (ifProgram (leP (natProgram 2) c0) (natProgram 1) (natProgram 0))).fanout
    (c1.fanout (c2.fanout ((natProgram 0).fanout (andP (leP (natProgram 2) c0) (leP c0 (natProgram 2))))))

theorem liftCodeP_run (nd : WordNode ℕ ℕ) : liftCodeP.run nd = decoNodeCode (liftWordNode nd) := by
  rcases nd with _ | ⟨a, _ | _⟩ | ⟨x, y⟩ | x <;>
    simp [liftCodeP, SymPlGH.Record.Direct.wordNodeCode, liftWordNode, decoNodeCode, andP_run, ifProgram_run]

/-- **The node of a word program as a decorated node**, as a program. -/
def liftNodeP : Program (WordNode ℕ ℕ) DecoNode wordNodeBits decoNodeBits :=
  decoNodeProgram liftCodeP liftWordNode liftCodeP_run

/-- **The word program as a decorated program**, as a program. -/
def liftWordsP (wsP : Program J WordProgram eJ (listBitEncoding wordNodeBits)) : Program J DecoProgram eJ decoProgramBits :=
  mapWithProgram wsP (liftNodeP.comp (entProgram wordNodeBits))

theorem liftWordsP_run (wsP : Program J WordProgram eJ (listBitEncoding wordNodeBits)) (x : J) :
    (liftWordsP wsP).run x = liftWords (wsP.run x) := by
  simp only [liftWordsP, mapWithProgram_run, Program.comp_run, entProgram_run, liftWords]
  rfl

/-- The letter `j` of the word of a node, read through the decorated program. -/
theorem liftWords_letter (ws : WordProgram) (a j : ℕ) :
    ((((liftWords ws).word a)[j]?.map DecoLetter.erase).getD ((0, false), (0, 0))).1 = (ws.word a).getD j (0, false) := by
  have h := word_eraseDecorated (liftWords ws) a
  rw [eraseDecorated_liftWords] at h
  rw [← h, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases ((liftWords ws).word a)[j]? <;> rfl

/-- **The colour bit of the letter `j` of the word of a port**, as a program that never expands a word. -/
def portBitP (wsP : Program J WordProgram eJ (listBitEncoding wordNodeBits)) (qP : Program J (ℕ × Bool) eJ PB)
    (jP : Program J ℕ eJ NB) : Program J Bool eJ BB :=
  let q1 : Program J ℕ eJ NB := (projectFirst NB BB).comp qP
  let q2 : Program J Bool eJ BB := (projectSecond NB BB).comp qP
  let lenP : Program J ℕ eJ NB := getDP q1 (wordLensProgram.comp wsP) 0
  let jj : Program J ℕ eJ NB := ifProgram q2 (subP (subP lenP (natProgram 1)) jP) jP
  let lt : Program J Letter eJ PB := (projectFirst PB (prodBitEncoding NB NB)).comp
    ((optionGetD SymPlGH.Record.Direct.CompileProg.LabB ((0, false), (0, 0))).comp (decoLetterAtProgram.comp ((liftWordsP wsP).fanout (q1.fanout jj))))
  andP (ltP jP lenP) (isColourP Cat lt)

theorem portBitP_run (wsP : Program J WordProgram eJ (listBitEncoding wordNodeBits)) (qP : Program J (ℕ × Bool) eJ PB)
    (jP : Program J ℕ eJ NB) (x : J) :
    (portBitP Cat wsP qP jP).run x = portBit Cat (wsP.run x) (qP.run x) (jP.run x) := by
  simp only [portBitP, andP_run, ltP_run, getDP_run, Program.comp_run, projectFirst_run, projectSecond_run,
    wordLensProgram_run, isColourP_run, optionGetD_run, Program.fanout_run, decoLetterAtProgram_run,
    liftWordsP_run, ifProgram_run, subP_run, natProgram_run, liftWords_letter, portBit, ← word_length]

/-- **The colour bit of the letter `j` of a leaf from its first token**, as a program. -/
def tokBitP (wsP : Program J WordProgram eJ (listBitEncoding wordNodeBits)) (tP : Program J CToken eJ ctokenBits)
    (jP : Program J ℕ eJ NB) : Program J Bool eJ BB :=
  let tag : Program J ℕ eJ NB := (projectFirst NB _).comp tP
  let pp : Program J ((ℕ × Bool) × (ℕ × Bool)) eJ (prodBitEncoding PB PB) :=
    (projectSecond NB _).comp ((projectSecond NB _).comp tP)
  let p1 : Program J (ℕ × Bool) eJ PB := (projectFirst PB PB).comp pp
  let p2 : Program J (ℕ × Bool) eJ PB := (projectSecond PB PB).comp pp
  let len1 : Program J ℕ eJ NB := getDP ((projectFirst NB BB).comp p1) (wordLensProgram.comp wsP) 0
  ifProgram (andP (leP (natProgram 3) tag) (leP tag (natProgram 5))) (portBitP Cat wsP p1 jP)
    (ifProgram (andP (leP (natProgram 2) tag) (leP tag (natProgram 2)))
      (ifProgram (ltP jP len1) (portBitP Cat wsP p1 jP) (portBitP Cat wsP p2 (subP jP len1)))
      (constant _ BB false))

theorem tokBitP_run (wsP : Program J WordProgram eJ (listBitEncoding wordNodeBits)) (tP : Program J CToken eJ ctokenBits)
    (jP : Program J ℕ eJ NB) (x : J) :
    (tokBitP Cat wsP tP jP).run x = tokBit Cat (wsP.run x) (tP.run x) (jP.run x) := by
  simp only [tokBitP, ifProgram_run, andP_run, leP_run, ltP_run, natProgram_run, getDP_run, Program.comp_run,
    projectFirst_run, projectSecond_run, wordLensProgram_run, portBitP_run, subP_run, constant_run, ← word_length,
    tokBit]
  by_cases h1 : 3 ≤ (tP.run x).1 ∧ (tP.run x).1 ≤ 5
  · simp [h1.1, h1.2]
  · have h1' : ¬ (3 ≤ (tP.run x).1 ∧ (tP.run x).1 ≤ 5) := h1
    have h1'' : ¬ (3 ≤ (tP.run x).1 ∧ (tP.run x).1 ≤ 5) := h1
    by_cases h2 : (tP.run x).1 = 2
    · simp [h2]
    · have h3 : ¬ (2 ≤ (tP.run x).1 ∧ (tP.run x).1 ≤ 2) := by omega
      simp [h1'', h2, h3]

/-- **The colour bit at a letter of an expression from the first tokens of its leaves**, as a program. -/
def colBitP (wsP : Program J WordProgram eJ (listBitEncoding wordNodeBits))
    (cP : Program J (CExpr P.R.signature) eJ compressBits) (zP : Program J (ℕ × ℕ) eJ (prodBitEncoding NB NB)) :
    Program J Bool eJ BB :=
  let heads : Program J (List CToken) eJ (listBitEncoding ctokenBits) :=
    filterWithProgram (cTokensP.comp cP) (ltP ((projectFirst NB _).comp (entProgram ctokenBits)) (natProgram 7))
  tokBitP Cat wsP (getDP ((projectFirst NB NB).comp zP) heads ctokNone) ((projectSecond NB NB).comp zP)

theorem colBitP_run (wsP : Program J WordProgram eJ (listBitEncoding wordNodeBits))
    (cP : Program J (CExpr P.R.signature) eJ compressBits) (zP : Program J (ℕ × ℕ) eJ (prodBitEncoding NB NB))
    (x : J) :
    (colBitP Cat wsP cP zP).run x =
      tokBit Cat (wsP.run x) (((cP.run x).tokens.filter fun t => decide (t.1 < 7)).getD (zP.run x).1 ctokNone)
        (zP.run x).2 := by
  simp only [colBitP, tokBitP_run, getDP_run, Program.comp_run, projectFirst_run, projectSecond_run,
    filterWithProgram_run, ltP_run, entProgram_run, natProgram_run]
  rfl

end Progs

/-! ## At the root -/

section Root

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

variable {R : RouteTyping} {ex : List PlusKey} in
/-- **The carriers of the turns lie on leaves of port words**: cups, caps and tables. -/
theorem hidCarriers_portLeaf (ws : WordProgram) :
    ∀ (c : CExpr (plusRD X R ex).signature) (o : ℕ) (z : ℕ × ℕ), z ∈ hidCarriers X R ex ws c o →
      ∃ e, (z.1, e) ∈ leavesFrom c o ∧ PortLeaf e
  | .comp f g, o, z, hz => by
      simp only [hidCarriers, List.mem_append] at hz
      rcases hz with hz | hz
      · obtain ⟨e, he, hp⟩ := hidCarriers_portLeaf ws f o z hz
        exact ⟨e, by simp [leavesFrom, he], hp⟩
      · obtain ⟨e, he, hp⟩ := hidCarriers_portLeaf ws g (o + leafCount f) z hz
        exact ⟨e, by simp [leavesFrom, he], hp⟩
  | .tensor f g, o, z, hz => by
      simp only [hidCarriers, List.mem_append] at hz
      rcases hz with hz | hz
      · obtain ⟨e, he, hp⟩ := hidCarriers_portLeaf ws f o z hz
        exact ⟨e, by simp [leavesFrom, he], hp⟩
      · obtain ⟨e, he, hp⟩ := hidCarriers_portLeaf ws g (o + leafCount f) z hz
        exact ⟨e, by simp [leavesFrom, he], hp⟩
  | .cup w, o, z, hz => by
      refine ⟨.cup w, ?_, trivial⟩
      simp only [hidCarriers, turnLetters, List.map_map, List.mem_map, List.mem_range, Function.comp_def] at hz
      obtain ⟨k, hk, rfl⟩ := hz
      have hm := List.getElem_mem hk
      rw [List.getD_eq_getElem _ _ hk]
      generalize (runTgt ws (CExpr.cup w) o)[k] = y at hm ⊢
      simp only [runTgt, lettersAt, List.mem_append, List.mem_map, List.mem_range, List.mem_reverse] at hm
      rcases hm with ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩ <;> simp [leavesFrom]
  | .cap w, o, z, hz => by
      refine ⟨.cap w, ?_, trivial⟩
      simp only [hidCarriers, turnLetters, List.map_map, List.mem_map, List.mem_range, Function.comp_def] at hz
      obtain ⟨k, hk, rfl⟩ := hz
      have hm := List.getElem_mem hk
      rw [List.getD_eq_getElem _ _ hk]
      generalize (runSrc ws (CExpr.cap w) o)[k] = y at hm ⊢
      simp only [runSrc, lettersAt, List.mem_append, List.mem_map, List.mem_range, List.mem_reverse] at hm
      rcases hm with ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩ <;> simp [leavesFrom]
  | .table l s t, o, z, hz => by
      refine ⟨.table l s t, ?_, trivial⟩
      simp only [hidCarriers, turnLetters, List.map_map, List.mem_map, Function.comp_def] at hz
      obtain ⟨p, -, rfl⟩ := hz
      simp [leavesFrom]
  | .occ _, _, _, hz => by simp [hidCarriers, turnLetters] at hz
  | .read _, _, _, hz => by simp [hidCarriers, turnLetters] at hz
  | .identity _, _, _, hz => by simp [hidCarriers, turnLetters] at hz
  | .select _, _, _, hz => by simp [hidCarriers, turnLetters] at hz

variable {period' : ℕ} {Cp : FramedCyclicPresentation D period'}
  {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)

set_option quotPrecheck false
set_option hygiene false
set_option maxHeartbeats 4800000

local notation "𝐑" => routeTyping X
local notation "𝐞𝐱" => concExtra X
local notation "𝐂" => (concreteCat X : PlusCatalogue (plusDataAt X (routeTyping X) (concExtra X)))
local notation "𝐗" => plusX X 𝐑 𝐞𝐱
local notation "𝐖" => runWs X Cp r
local notation "𝐟𝐥" => flatten 𝐂 r.program

/-- **The colour bit at a carrier of the written-out local tensor of an entry of Rule 1 of the closed disc with seams
of the root**, as a program on the carrier, the input and the index of the entry in the family, at local tensors whose
expansions have strings of at most `N` letters (proof of Lemma 14.36). -/
theorem c1ColP_exists (N : ℕ) :
    ∃ colP : Program ((ℕ × ℕ) × (Input D × ℕ)) Bool
        (prodBitEncoding (prodBitEncoding NB NB) (prodBitEncoding (InputBits D) NB)) BB,
      ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
        ∀ tD : PlusDiscText X Cp r, tD.IsRoot' (plusSeamCands X) root →
          ∀ {t : ℕ} {u : Word} {l : Term Letter (Section14Composite.Piece (plusDataAt X 𝐑 𝐞𝐱))}
            {b : Body Letter (Section14Composite.Piece (plusDataAt X 𝐑 𝐞𝐱))} {p : List Step},
            tD.Δ.family[t]? = some (Disc.local u (some l) b, p) →
            ∀ {a b' : List (Fin (plusRD X 𝐑 𝐞𝐱).letters)} {el : Expr (plusRD X 𝐑 𝐞𝐱).signature a b'} {qs : List ℕ},
              CExpr.expandVars 𝐗 𝐖 (𝐟𝐥 l) = some (⟨a, b', el⟩, qs) → a.length ≤ N → b'.length ≤ N →
              ∀ z ∈ hidCarriers X 𝐑 𝐞𝐱 𝐖 (𝐟𝐥 l) 0,
                colP.run (z, (x, t)) = colAt 𝐂 r.program (leavesFrom (𝐟𝐥 l) 0) z := by
  obtain ⟨lamC, hlamC⟩ := discLamCS_exists X H.concrete H.mapCosts
    (detTreeP (concreteCataloguePrograms X) (datumKitPrograms X Cp.tagPeriod) (discLegCP (Cp := Cp) X)
      (discLegCOf (Cp := Cp) X) (discLegCP_run X))
    (fun i t w ts c m hc hb hm => detTreeP_run (concreteCataloguePrograms X) (datumKitPrograms X Cp.tagPeriod)
      (discLegCP (Cp := Cp) X) (discLegCOf (Cp := Cp) X) (discLegCP_run X) i t w ts c hc hb m hm) N
  refine ⟨colBitP 𝐂 ((plusDiscWsP X H.concrete).comp ((projectFirst (InputBits D) NB).comp
      (projectSecond (prodBitEncoding NB NB) _))) (lamC.comp (projectSecond (prodBitEncoding NB NB) _))
      (projectFirst (prodBitEncoding NB NB) _), ?_⟩
  intro x r root h tD hΔ t u l b p hft a b' el qs hl ha hb z hz
  have hc := hlamC x r root h tD.Δ hΔ t _ p hft u l b rfl el qs hl ha hb
  have hws := plusDiscWsP_run X H.concrete h
  rw [colBitP_run]
  simp only [Program.comp_run, projectFirst_run, projectSecond_run, hc, hws]
  have hinj := plusCatalogue_lettersApart X (routeBlocks X) (routeBanks X)
  have hwl := plusCatalogue_wordsListed X (routeBlocks X) (routeBanks X) r.program
  exact colAt_tokBit hinj (fun q a ha => port_listed
      (L := ([] : List (ℕ × CExpr (plusRD X 𝐑 𝐞𝐱).signature))) hinj hwl List.nodup_nil q a ha) (𝐟𝐥 l) z
    (hidCarriers_portLeaf X 𝐖 (𝐟𝐥 l) 0 z hz)

end Root

end SymPlGH.Paper.Section14Record
