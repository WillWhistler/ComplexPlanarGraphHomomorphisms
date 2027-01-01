module

public import SymPlGH.Even.Direct.Typed.TypedDecoXsP
public import SymPlGH.Even.Direct.Route.RouteTypedOracle

/-!
# The typed oracle values on their tokens

Lemma 14.37 at the typed datum (Lemma 14.24). An oracle value is held by its tokens in postfix
order: the literals, the references, the concatenations after their parts. The typed term of a term read from a lift
(`typedSel`) reads every literal and every reference at the lift after the letters to its left, a concatenation reading
its second part at the lift after the letters of its first. So the typed tokens are computed by one pass over the
tokens with the running lift (`typedToks`): every token is typed at the running lift, which then moves by the
permutation of its letters (`tokPerm`), and the pass gives the tokens of the typed term (`typedToks_tokens`), a
duplicated reference giving the empty literal as `typedSel` does. The typed oracle table (`tdOTab`) holds, at every
offset of a list of oracle values, the tokens of the value typed at the lift of the word node of the offset
(`otAt_tdOTab`).

The right lift of a word node depends on the tensor products above it: the first arm of a tensor product is read at
the lift after the output of the second arm. The relative lifts of the word nodes (`wordOffsets`) give the right lifts
at every right lift of the expression (`wordLiftsC_eq_wordOffsets`).

Both are computed in polynomial time. The running lifts are the lifts before the permutations of the tokens, by one
fold (`runLiftsProgram`); every token is then typed at its lift, reading the permutations of the words of the program in
their table (`oracleTokT_table`, `tokPermT_table`), with its member read as the value of a group word (`typedToksP`,
`tdOTabP`). The relative lifts of the word nodes are read by the stack reading of the offsets of the variables on the
tokens respelled for the word nodes: a word node as a node with one variable, an occurrence and a reader as a node
without variables, a letter of a selection as a node without variables tensored on (`wordTok`,
`foldl_wordTok_tokens`, `wordLiftsProgram`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (DecoTok Tok)

/-! ## The running lifts -/

section RunLifts

variable {H : Type} [Group H]

/-- **The running lifts from a lift along a list of permutations**: the lift before every permutation, every lift moved
by the permutations before it. -/
def runLifts : H → List H → List H
  | _, [] => []
  | l, π :: πs => l :: runLifts (π * l) πs

/-- There is one running lift per permutation. -/
theorem length_runLifts : ∀ (l : H) (πs : List H), (runLifts l πs).length = πs.length
  | _, [] => rfl
  | l, _ :: πs => by simp [runLifts, length_runLifts _ πs]

/-- One step of the running lifts: the lift moved by the permutation, the lift before it recorded. -/
def runLiftsStep (st : H × List H) (π : H) : H × List H := (π * st.1, st.1 :: st.2)

/-- Folding the running lift step prepends the reversed running lifts. -/
theorem foldl_runLiftsStep : ∀ (πs : List H) (l : H) (acc : List H),
    (πs.foldl runLiftsStep (l, acc)).2 = (runLifts l πs).reverse ++ acc
  | [], _, _ => rfl
  | π :: πs, l, acc => by
      rw [List.foldl_cons, runLiftsStep, foldl_runLiftsStep πs]
      simp [runLifts]

/-- Folding the running lift step adds one lift per permutation. -/
theorem length_foldl_runLiftsStep : ∀ (πs : List H) (st : H × List H),
    (πs.foldl runLiftsStep st).2.length = st.2.length + πs.length
  | [], _ => rfl
  | π :: πs, st => by
      rw [List.foldl_cons, length_foldl_runLiftsStep πs]
      simp only [runLiftsStep, List.length_cons, List.length_cons]
      omega

end RunLifts

section Toks

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a) (P : DecoProgram)

omit [Fintype H] in
/-- **The permutation of the letters of a token**: of the selected word of a literal, of the decorated word of the
port of a reference in its orientation; none for a concatenation and a duplicated reference. -/
def tokPerm (t : DecoTok R₀ RT.Perms) : H :=
  if t.1 = 0 then wordPerm T.σ (t.2.1.map Sigma.fst)
  else if t.1 = 1 then wordPerm T.σ (((decoWordAt P t.2.2.1 t.2.2.2.2).map Prod.fst).map lo)
  else 1

/-- **The typed token of a token at a lift**: a literal by its typed selected word, a reference by the reference to
the typed port at the lift with its member, a concatenation kept, a duplicated reference by the empty literal. -/
def oracleTok (l : H) (t : DecoTok R₀ RT.Perms) : Tok RT :=
  if t.1 = 0 then (0, T.selWord R₀.readerCount hreaders t.2.1 l, 0, default, false)
  else if t.1 = 1 then (1, [], (typedDecoPort T lo P (t.2.2.1, t.2.2.2.2) l).1, t.2.2.2.1,
    (typedDecoPort T lo P (t.2.2.1, t.2.2.2.2) l).2)
  else if t.1 = 2 then (2, [], 0, default, false)
  else (0, [], 0, default, false)

end Toks

/-! ## The right lifts of the word nodes -/

section Lifts

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)

/-- **The relative right lifts of the word nodes of an expression**, in the order of the word nodes: one at a word
node, the lifts of the first arm of a tensor product moved by the inverse permutation of the output word of the second
arm (as `CExpr.liftOffsets` for the variables). -/
def wordOffsets : CExpr R₀.signature → List H
  | .table _ _ _ => [1]
  | .identity _ => [1]
  | .cup _ => [1]
  | .cap _ => [1]
  | .comp f g => wordOffsets f ++ wordOffsets g
  | .tensor f g => (wordOffsets f).map (· * (wordPerm T.σ (outLettersC X ws g))⁻¹) ++ wordOffsets g
  | _ => []

/-- **A token respelled for the stack reading of the word nodes**: a word node as a node with one variable, an
occurrence and a reader as a node without variables, a letter of a selection as a node without variables tensored on;
a selection, a composite and a tensor product kept. -/
def wordTok (tp : CToken × H) : List (CToken × H) :=
  if tp.1.1 = 2 ∨ tp.1.1 = 3 ∨ tp.1.1 = 4 ∨ tp.1.1 = 5 then [((0, 0, (0, false), (0, false)), tp.2)]
  else if tp.1.1 = 0 ∨ tp.1.1 = 1 then [((10, 0, (0, false), (0, false)), tp.2)]
  else if tp.1.1 = 7 then [((10, 0, (0, false), (0, false)), tp.2), ((9, 0, (0, false), (0, false)), 1)]
  else [tp]

/-- The letters of a selection move the permutation on top of the stack in the respelled reading. -/
theorem foldl_wordTok_letters (rest : List (CToken × H)) (st : List (H × List (Option (Fin R₀.letters) × H))) :
    ∀ (ls' ls : List (Fin R₀.letters)),
      ((ls'.flatMap fun a => wordTok (CExpr.letterTok a, tokenPerm T X ws (CExpr.letterTok a))) ++ rest).foldl
          (liftOffsetStep (R := R₀)) ((wordPerm T.σ ls, []) :: st) =
        rest.foldl (liftOffsetStep (R := R₀)) ((wordPerm T.σ (ls ++ ls'), []) :: st)
  | [], ls => by simp
  | b :: ls', ls => by
      have hb : tokenPerm T X ws (CExpr.letterTok b) = T.σ b := by
        simp [tokenPerm, tokenLetter, b.isLt]
      have hw : wordTok (CExpr.letterTok b, tokenPerm T X ws (CExpr.letterTok b)) =
          [((10, 0, (0, false), (0, false)), T.σ b), ((9, 0, (0, false), (0, false)), 1)] := by
        simp [wordTok, hb, CExpr.letterTok]
      rw [List.flatMap_cons, hw]
      simp only [List.cons_append, List.nil_append, List.foldl_cons]
      have hstep : liftOffsetStep (R := R₀) (liftOffsetStep (R := R₀) ((wordPerm T.σ ls, []) :: st)
          ((10, 0, (0, false), (0, false)), T.σ b)) ((9, 0, (0, false), (0, false)), 1) =
          (wordPerm T.σ (ls ++ [b]), []) :: st := by
        simp [liftOffsetStep, wordPerm_append]
      rw [hstep, foldl_wordTok_letters rest st ls' (ls ++ [b])]
      simp

/-- **The stack reading of the respelled tokens of a compressed expression pushes the permutation of its output
letters with the relative lifts of its word nodes.** -/
theorem foldl_wordTok_tokens : ∀ (c : CExpr R₀.signature) (rest : List (CToken × H))
    (st : List (H × List (Option (Fin R₀.letters) × H))),
    ((c.tokens.flatMap fun t => wordTok (t, tokenPerm T X ws t)) ++ rest).foldl (liftOffsetStep (R := R₀)) st =
      rest.foldl (liftOffsetStep (R := R₀))
        ((wordPerm T.σ (outLettersC X ws c), (wordOffsets T X ws c).map fun h => (none, h)) :: st)
  | .occ k, rest, st => by
      simp [CExpr.tokens, wordTok, liftOffsetStep, tokenPerm, k.isLt, outLettersC, wordOffsets]
  | .read a, rest, st => by
      simp [CExpr.tokens, wordTok, liftOffsetStep, tokenPerm, tokenLetter, a.isLt, outLettersC, wordOffsets]
  | .table l s t, rest, st => by
      simp [CExpr.tokens, wordTok, liftOffsetStep, tokenPerm, outLettersC, wordOffsets, portWordPerm]
  | .identity w, rest, st => by
      simp [CExpr.tokens, wordTok, liftOffsetStep, tokenPerm, outLettersC, wordOffsets, portWordPerm]
  | .cup w, rest, st => by
      simp [CExpr.tokens, wordTok, liftOffsetStep, tokenPerm, outLettersC, wordOffsets, portWordPerm, dualPortPerm,
        wordPerm_append]
  | .cap w, rest, st => by
      simp [CExpr.tokens, wordTok, liftOffsetStep, tokenPerm, outLettersC, wordOffsets]
  | .select ls, rest, st => by
      simp only [CExpr.tokens, List.flatMap_cons, List.append_assoc]
      have h6 : wordTok ((6, 0, (0, false), (0, false)), tokenPerm T X ws (6, 0, (0, false), (0, false))) =
          [((6, 0, (0, false), (0, false)), tokenPerm T X ws (6, 0, (0, false), (0, false)))] := by
        simp [wordTok]
      rw [h6, List.cons_append, List.nil_append, List.foldl_cons]
      have hs : liftOffsetStep (R := R₀) st
          ((6, 0, (0, false), (0, false)), tokenPerm T X ws (6, 0, (0, false), (0, false))) =
          (wordPerm T.σ [], []) :: st := by
        simp [liftOffsetStep]
      rw [hs, List.flatMap_map]
      have := foldl_wordTok_letters T X ws rest st ls []
      simpa [outLettersC, wordOffsets] using this
  | .comp f g, rest, st => by
      simp only [CExpr.tokens, List.flatMap_append, List.append_assoc]
      rw [foldl_wordTok_tokens f, foldl_wordTok_tokens g]
      simp [wordTok, liftOffsetStep, outLettersC, wordOffsets, compTok]
  | .tensor f g, rest, st => by
      simp only [CExpr.tokens, List.flatMap_append, List.append_assoc]
      rw [foldl_wordTok_tokens f, foldl_wordTok_tokens g]
      simp [wordTok, liftOffsetStep, outLettersC, wordOffsets, wordPerm_append, tensTok, Function.comp_def]

end Lifts

/-! ## The programs -/

section Programs

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB BB PB ifProgram ifProgram_run eraseProgram eraseProgram_run)
open SymPlGH.Record.Direct.CoreProg (natMulProgram natMulProgram_run mapWithProgram mapWithProgram_run zipP zipP_run revProgram revProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run isNatProgram isNatProgram_run addP addP_run singleProgram singleProgram_run
  consP consP_run orBP selFoldProgram selStep selStepProgram selStepProgram_foldl typedSelProgram typedSelProgram_run slotBits permsBits tokBits
  termBits otabBits decoTokBits decoSelBits)

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)

/-! ### The tokens read off the table of the permutations of the words -/

omit [Fintype H] in
/-- **The permutation of the letters of a token read off the table of the permutations of the words.** -/
def tokPermT {G : Type} (table : List (H × H)) (t : DecoTok R₀ G) : H :=
  if t.1 = 0 then wordPerm T.σ (t.2.1.map Sigma.fst)
  else if t.1 = 1 then (if t.2.2.2.2 then (table.getD t.2.2.1 (1, 1)).1 else (table.getD t.2.2.1 (1, 1)).2)
  else 1

omit [Fintype H] in
/-- The permutation of a token does not read its member. -/
theorem tokPermT_mapTok {G : Type} (f : G → RT.Perms) (table : List (H × H)) (t : DecoTok R₀ G) :
    tokPermT T table (DecoSel.mapTok f t) = tokPermT T table t := rfl

omit [Fintype H] in
/-- **At the table of the permutations of the words of the program the permutation is that of the token.** -/
theorem tokPermT_table (P : DecoProgram) (t : DecoTok R₀ RT.Perms) :
    tokPermT T (wordPermTable T X (eraseDecorated P)) t = tokPerm T X.letterOf P t := by
  obtain ⟨tag, s, j, g, b⟩ := t
  unfold tokPermT tokPerm
  by_cases h0 : tag = 0
  · simp [h0]
  by_cases h1 : tag = 1
  · subst h1
    rw [wordPermTable_getD, ← word_eraseDecorated]
    cases b
    · simp [wordPermPair, decoWordAt, WordNode.dualWord, List.map_reverse, List.map_map, Function.comp_def,
        DecoLetter.dual]
    · simp [wordPermPair, decoWordAt]
  · simp [h0, h1]

/-- **The typed token of a token at a lift read off the table of the permutations of the words.** -/
def oracleTokT (table : List (H × H)) (l : H) (t : DecoTok R₀ RT.Perms) : Tok RT :=
  if t.1 = 0 then (0, T.selWord R₀.readerCount hreaders t.2.1 l, 0, default, false)
  else if t.1 = 1 then (1, [], typedAddr t.2.2.1 (if t.2.2.2.2 then l else ((table.getD t.2.2.1 (1, 1)).1)⁻¹ * l),
    t.2.2.2.1, t.2.2.2.2)
  else if t.1 = 2 then (2, [], 0, default, false)
  else (0, [], 0, default, false)

/-- **At the table of the permutations of the words of the program the typed token is that of the token.** -/
theorem oracleTokT_table (P : DecoProgram) (l : H) (t : DecoTok R₀ RT.Perms) :
    oracleTokT T hreaders (wordPermTable T X (eraseDecorated P)) l t = oracleTok T X.letterOf hreaders P l t := by
  obtain ⟨tag, s, j, g, b⟩ := t
  unfold oracleTokT oracleTok typedDecoPort
  by_cases h0 : tag = 0
  · simp [h0]
  by_cases h1 : tag = 1
  · subst h1
    rw [wordPermTable_getD, ← word_eraseDecorated]
    simp [wordPermPair]
  · simp [h0, h1]

/-! ### The programs of the tokens -/

/-- The encoding of a token with its member as an address. -/
abbrev rtokBits : BitEncoding (DecoTok R₀ ℕ) := decoTokBits (R := R₀) SymPlGH.Record.Direct.CompileProg.NB

omit [Group H] [Fintype H] in
/-- A selected word of the untyped datum read in the encoding of the selected letters of the typed selected word. -/
def selRecodeProgram : Program (SelWord R₀) (SelWord R₀) (EvenProg.selWordBits (R := R₀))
    (listBitEncoding (EvenProg.tslotBits R₀.readerCount)) :=
  Program.ofEncodedWord _ (encodeAsBits (EvenProg.selWordBits (R := R₀))) id fun _ => rfl

omit [Group H] [Fintype H] in
/-- Running the program `selRecodeProgram` on `s` returns `s`. -/
@[simp] theorem selRecodeProgram_run (s : SelWord R₀) : (selRecodeProgram (R₀ := R₀)).run s = s := rfl

omit [Group H] [Fintype H] in
/-- A selected word of the typed datum read in the encoding of the terms. -/
def swRecodeProgram : Program (SelWord RT) (SelWord RT) (listBitEncoding (slotBits (R := RT)))
    (EvenProg.selWordBits (R := RT)) :=
  Program.ofEncodedWord _ (encodeAsBits (listBitEncoding (slotBits (R := RT)))) id fun _ => rfl

omit [Group H] [Fintype H] in
/-- Running the program `swRecodeProgram` on `s` returns `s`. -/
@[simp] theorem swRecodeProgram_run (s : SelWord RT) : (swRecodeProgram (RT := RT)).run s = s := rfl

omit [Fintype H] in
/-- The permutation after the letters of a selected word: the first part of the fold of the typed selected word. -/
theorem fst_foldl_selStep : ∀ (tw : SelWord R₀) (l : H) (rev : SelWord RT),
    (tw.foldl (selStep T R₀.readerCount hreaders) (l, rev)).1 = wordPerm T.σ (tw.map Sigma.fst) * l
  | [], _, _ => by simp
  | ⟨a, i⟩ :: tw, l, rev => by
      rw [List.foldl_cons, selStep, fst_foldl_selStep tw]
      simp [mul_assoc]

/-- **The permutation of the letters of a token** as a program, read off the table. -/
def tokPermTP : Program (DecoTok R₀ ℕ × List (H × H)) H (prodBitEncoding (rtokBits (R₀ := R₀)) (liftTableBits H))
    (liftBits H) :=
  let I := prodBitEncoding (rtokBits (R₀ := R₀)) (liftTableBits H)
  let tP : Program _ (DecoTok R₀ ℕ) I (rtokBits (R₀ := R₀)) := projectFirst _ _
  let tab : Program _ (List (H × H)) I (liftTableBits H) := projectSecond _ _
  let tag : Program _ ℕ I NB := (projectFirst _ _).comp tP
  let sw : Program _ (SelWord R₀) I (EvenProg.selWordBits (R := R₀)) :=
    (projectFirst _ _).comp ((projectSecond _ _).comp tP)
  let j : Program _ ℕ I NB := (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp tP))
  let b : Program _ Bool I BB := (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
    ((projectSecond _ _).comp tP)))
  let pair : Program _ (H × H) I (liftPairBits H) := getDP j tab (1, 1)
  let litPerm : Program _ H I (liftBits H) :=
    (projectFirst _ _).comp ((selFoldProgram T R₀.readerCount hreaders).comp
      (((constant I (liftBits H) 1).fanout (constant I (listBitEncoding (slotBits (R := RT))) [])).fanout
        ((selRecodeProgram (R₀ := R₀)).comp sw)))
  ifProgram (isNatProgram tag 0) litPerm
    (ifProgram (isNatProgram tag 1) (ifProgram b ((projectFirst _ _).comp pair) ((projectSecond _ _).comp pair))
      (constant I (liftBits H) 1))

/-- Running the program `tokPermTP T hreaders` on `(t, table)` returns `tokPermT T table t`. -/
theorem tokPermTP_run (t : DecoTok R₀ ℕ) (table : List (H × H)) :
    (tokPermTP T hreaders).run (t, table) = tokPermT T table t := by
  obtain ⟨tag, s, j, g, b⟩ := t
  unfold tokPermTP rtokBits decoTokBits
  simp only [ifProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    isNatProgram_run, getDP_run, constant_run, selFoldProgram, threadedListFold_run, TM2ThreadedListFold.foldWords,
    selStepProgram_foldl, selRecodeProgram_run, tokPermT]
  by_cases h0 : tag = 0
  · subst h0
    simp [fst_foldl_selStep]
  by_cases h1 : tag = 1
  · subst h1
    cases b <;> simp
  · simp [h0, h1]

/-- **The typed token of a token with its member read as the value of a group word**, at a lift, as a program read
off the table. -/
def oracleTokTP : Program (H × (DecoTok R₀ ℕ × (List RT.Perms × List (H × H)))) (Tok RT)
    (prodBitEncoding (liftBits H) (prodBitEncoding (rtokBits (R₀ := R₀))
      (prodBitEncoding (listBitEncoding (permsBits (R := RT))) (liftTableBits H)))) (tokBits RT) :=
  let I := prodBitEncoding (liftBits H) (prodBitEncoding (rtokBits (R₀ := R₀))
    (prodBitEncoding (listBitEncoding (permsBits (R := RT))) (liftTableBits H)))
  let lProgram : Program _ H I (liftBits H) := projectFirst _ _
  let tP : Program _ (DecoTok R₀ ℕ) I (rtokBits (R₀ := R₀)) := (projectFirst _ _).comp (projectSecond _ _)
  let vals : Program _ (List RT.Perms) I (listBitEncoding (permsBits (R := RT))) :=
    (projectFirst _ _).comp ((projectSecond _ _).comp (projectSecond _ _))
  let tab : Program _ (List (H × H)) I (liftTableBits H) :=
    (projectSecond _ _).comp ((projectSecond _ _).comp (projectSecond _ _))
  let tag : Program _ ℕ I NB := (projectFirst _ _).comp tP
  let sw : Program _ (SelWord R₀) I (EvenProg.selWordBits (R := R₀)) :=
    (projectFirst _ _).comp ((projectSecond _ _).comp tP)
  let j : Program _ ℕ I NB := (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp tP))
  let g : Program _ ℕ I NB := (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
    ((projectSecond _ _).comp tP)))
  let b : Program _ Bool I BB := (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
    ((projectSecond _ _).comp tP)))
  let mk (t : Program _ ℕ I NB) (w : Program _ (SelWord RT) I (EvenProg.selWordBits (R := RT)))
      (x : Program _ ℕ I NB) (m : Program _ RT.Perms I (permsBits (R := RT))) (o : Program _ Bool I BB) :
      Program _ (Tok RT) I (tokBits RT) :=
    t.fanout (w.fanout (x.fanout (m.fanout o)))
  let noW : Program _ (SelWord RT) I (EvenProg.selWordBits (R := RT)) := constant _ _ []
  let litW : Program _ (SelWord RT) I (EvenProg.selWordBits (R := RT)) :=
    (swRecodeProgram (RT := RT)).comp ((typedSelProgram T R₀.readerCount hreaders).comp
      (lProgram.fanout ((selRecodeProgram (R₀ := R₀)).comp sw)))
  let first : Program _ H I (liftBits H) := (projectFirst _ _).comp (getDP j tab (1, 1))
  let lift' : Program _ H I (liftBits H) :=
    ifProgram b lProgram ((ofFiniteDomain (prodBitEncoding (liftBits H) (liftBits H)) (liftBits H)
      fun z : H × H => z.1⁻¹ * z.2).comp (first.fanout lProgram))
  let addr : Program _ ℕ I NB :=
    addP (constant _ NB 1) (addP (natMulProgram j (constant _ NB (Fintype.card H)))
      ((ofFiniteDomain (liftBits H) NB fun z : H => ((Fintype.equivFin H z : Fin _) : ℕ)).comp lift'))
  ifProgram (isNatProgram tag 0) (mk (constant _ NB 0) litW (constant _ NB 0) (constant _ _ default) (constant _ BB false))
    (ifProgram (isNatProgram tag 1) (mk (constant _ NB 1) noW addr (getDP g vals 1) b)
      (ifProgram (isNatProgram tag 2) (mk (constant _ NB 2) noW (constant _ NB 0) (constant _ _ default) (constant _ BB false))
        (mk (constant _ NB 0) noW (constant _ NB 0) (constant _ _ default) (constant _ BB false))))

/-- Running the program `oracleTokTP T hreaders` on `(l, (t, (vals, table)))` returns `oracleTokT T
hreaders table l (DecoSel.mapTok (fun k => vals.getD k 1) t)`. -/
theorem oracleTokTP_run (l : H) (t : DecoTok R₀ ℕ) (vals : List RT.Perms) (table : List (H × H)) :
    (oracleTokTP T hreaders).run (l, (t, (vals, table))) =
      oracleTokT T hreaders table l (DecoSel.mapTok (fun k => vals.getD k 1) t) := by
  obtain ⟨tag, s, j, g, b⟩ := t
  unfold oracleTokTP rtokBits tokBits decoTokBits
  simp only [ifProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    isNatProgram_run, getDP_run, constant_run, addP_run, natMulProgram_run, ofFiniteDomain_run, typedSelProgram_run, selRecodeProgram_run,
    swRecodeProgram_run, oracleTokT, DecoSel.mapTok]
  by_cases h0 : tag = 0
  · subst h0
    simp
  by_cases h1 : tag = 1
  · subst h1
    cases b <;> simp [typedAddr, List.getD_eq_getElem?_getD]
  by_cases h2 : tag = 2
  · subst h2
    simp
  · simp [h0, h1, h2]

/-! ### The running lifts -/

/-- The encoding of the state of the running lifts. -/
abbrev runBits (H : Type) [Fintype H] : BitEncoding (H × List H) :=
  prodBitEncoding (liftBits H) (listBitEncoding (liftBits H))

/-- **One step of the running lifts as a program.** -/
def runLiftsStepProgram : Program ((H × List H) × H) (H × List H) (prodBitEncoding (runBits H) (liftBits H)) (runBits H) :=
  let I := prodBitEncoding (runBits H) (liftBits H)
  let cur : Program _ H I (liftBits H) := (projectFirst _ _).comp (projectFirst _ _)
  let acc : Program _ (List H) I (listBitEncoding (liftBits H)) := (projectSecond _ _).comp (projectFirst _ _)
  let π : Program _ H I (liftBits H) := projectSecond _ _
  (mulHProgram.comp (π.fanout cur)).fanout (consP cur acc)

/-- Running the program `runLiftsStepProgram (H := H)` on `(st, π)` returns `runLiftsStep st π`. -/
theorem runLiftsStepProgram_run (st : H × List H) (π : H) :
    (runLiftsStepProgram (H := H)).run (st, π) = runLiftsStep st π := by
  simp [runLiftsStepProgram, runLiftsStep]

/-- Folding the running lift step program is folding the running lift step. -/
theorem runLiftsStepProgram_foldl : ∀ (πs : List H) (st : H × List H),
    πs.foldl (fun s e => (runLiftsStepProgram (H := H)).run (s, e)) st = πs.foldl runLiftsStep st
  | [], _ => rfl
  | π :: πs, st => by
      rw [List.foldl_cons, List.foldl_cons, runLiftsStepProgram_run, runLiftsStepProgram_foldl πs]

variable (H) in
/-- The constant of the prefix bound of the running lifts. -/
def runConstant : ℕ := 4 * (liftBitBound H + 2)

/-- The intermediate states of the running lift fold are bounded by a monomial in the input size. -/
theorem runLifts_prefixBound :
    TM2ThreadedListFold.IntermediateStateSizeBound (runBits H) (liftBits H) (runLiftsStepProgram (H := H)).run
      (monomialMajorant (runConstant H) 1) := by
  intro init entries consumed remaining hsplit
  obtain ⟨cur, acc⟩ := init
  have run : TM2ThreadedListFold.stateAfter (runLiftsStepProgram (H := H)).run (cur, acc) consumed =
      consumed.foldl runLiftsStep (cur, acc) := by
    simp only [TM2ThreadedListFold.stateAfter, runLiftsStepProgram_foldl]
  rw [run]
  have hlen := length_foldl_runLiftsStep consumed (cur, acc)
  generalize consumed.foldl runLiftsStep (cur, acc) = fin at hlen ⊢
  obtain ⟨cur', acc'⟩ := fin
  simp only at hlen
  have hB : ∀ r : H, (liftBits H).size r ≤ liftBitBound H := fun r => liftBits_size_le r
  have s1 := hB cur'
  have s2 := listBitEncoding_size_le (liftBits H) acc' (liftBitBound H) (fun r _ => hB r)
  have l1 := length_le_listBitEncodingSize (liftBits H) acc
  have l3 := length_le_listBitEncodingSize (liftBits H) entries
  have l4 : consumed.length ≤ entries.length := by rw [hsplit]; simp
  have e1 : (runBits H).size (cur', acc') = 2 * (liftBits H).size cur' + 1 +
      (listBitEncoding (liftBits H)).size acc' := by
    simp only [runBits, prodBitEncoding_size]
  have e0 : (TM2ThreadedListFold.inputEncoding (runBits H) (liftBits H)).size ((cur, acc), entries) =
      2 * (2 * (liftBits H).size cur + 1 + (listBitEncoding (liftBits H)).size acc) + 1 +
        (listBitEncoding (liftBits H)).size entries := by
    simp only [TM2ThreadedListFold.inputEncoding, runBits, prodBitEncoding_size]
  rw [e1, e0, monomialMajorant_eval, pow_one]
  unfold runConstant
  generalize liftBitBound H = B at *
  generalize (liftBits H).size cur' = sc' at *
  generalize (liftBits H).size cur = sc at *
  generalize (listBitEncoding (liftBits H)).size acc = sa at *
  generalize (listBitEncoding (liftBits H)).size entries = se at *
  generalize (listBitEncoding (liftBits H)).size acc' = sa' at *
  have k2 : acc'.length * (B + 1) ≤ (sa + se) * (B + 1) := Nat.mul_le_mul_right _ (by omega)
  nlinarith

/-- **The running lifts as a program**: the fold of the steps, its record reversed. -/
def runLiftsProgram : Program (H × List H) (List H) (runBits H) (listBitEncoding (liftBits H)) :=
  revProgram ((projectSecond (liftBits H) (listBitEncoding (liftBits H))).comp
    ((threadedListFold (runBits H) (liftBits H) (runLiftsStepProgram (H := H)) (runConstant H) 1
        runLifts_prefixBound).comp
      ((((projectFirst _ _).fanout (constant _ (listBitEncoding (liftBits H)) [])).fanout (projectSecond _ _)))))

/-- Running the program `runLiftsProgram (H := H)` on `(l, πs)` returns `runLifts l πs`. -/
theorem runLiftsProgram_run (l : H) (πs : List H) : (runLiftsProgram (H := H)).run (l, πs) = runLifts l πs := by
  simp only [runLiftsProgram, revProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    constant_run, threadedListFold_run, TM2ThreadedListFold.foldWords, runLiftsStepProgram_foldl]
  rw [foldl_runLiftsStep, List.append_nil, List.reverse_reverse]

/-! ### The typed tokens and the typed oracle table -/

omit [Group H] [Fintype H] in
/-- The tokens of a term with members as addresses, read off its encoding. -/
def selTokensProgram : Program (DecoSel R₀ ℕ) (List (DecoTok R₀ ℕ)) (decoSelBits (R := R₀) NB)
    (listBitEncoding (rtokBits (R₀ := R₀))) :=
  Program.ofEncodedWord _ (encodeAsBits (decoSelBits (R := R₀) NB)) DecoSel.tokens fun _ => rfl

omit [Group H] [Fintype H] in
/-- Running the program `selTokensProgram` on `σ` returns `σ.tokens`. -/
@[simp] theorem selTokensProgram_run (σ : DecoSel R₀ ℕ) : (selTokensProgram (R₀ := R₀)).run σ = σ.tokens := rfl

/-- The lookup of a listed oracle with its members read. -/
theorem lookup_map_sel {G G' : Type} (f : G → G') :
    ∀ (turns : List (ℕ × DecoSel R₀ G)) (off : ℕ),
      (turns.map fun p => (p.1, p.2.map f)).lookup off = (turns.lookup off).map (DecoSel.map f)
  | [], _ => rfl
  | p :: turns, off => by
      by_cases h : off = p.1
      · subst h
        simp [List.lookup]
      · have hb : (off == p.1) = false := beq_false_of_ne h
        simp only [List.map_cons, List.lookup, hb, lookup_map_sel f turns off]

/-! ### The right lifts of the word nodes -/

variable (letterP : Program (ℕ × Bool) ℕ PB NB) (letter_run : ∀ x, letterP.run x = (X.letterOf x).val)

/-- **A token respelled for the stack reading of the word nodes** as a program. -/
def wordTokP : Program (CToken × H) (List (CToken × H)) (tokenLiftBits H) (listBitEncoding (tokenLiftBits H)) :=
  let I := tokenLiftBits H
  let tag : Program _ ℕ I NB := (projectFirst NB _).comp (projectFirst ctokenBits (liftBits H))
  let π : Program _ H I (liftBits H) := projectSecond ctokenBits (liftBits H)
  let mk (k : ℕ) (h : Program _ H I (liftBits H)) : Program _ (CToken × H) I (tokenLiftBits H) :=
    (constant _ ctokenBits (k, 0, (0, false), (0, false))).fanout h
  ifProgram (orBP (isNatProgram tag 2) (orBP (isNatProgram tag 3) (orBP (isNatProgram tag 4) (isNatProgram tag 5)))) (singleProgram (mk 0 π))
    (ifProgram (orBP (isNatProgram tag 0) (isNatProgram tag 1)) (singleProgram (mk 10 π))
      (ifProgram (isNatProgram tag 7) (consP (mk 10 π) (singleProgram (mk 9 (constant _ (liftBits H) 1))))
        (singleProgram (Program.identity _))))

/-- Running the program `wordTokP (H := H)` on `tp` returns `wordTok tp`. -/
theorem wordTokP_run (tp : CToken × H) : (wordTokP (H := H)).run tp = wordTok tp := by
  obtain ⟨⟨tag, num, q1, q2⟩, π⟩ := tp
  simp only [wordTokP, ifProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    isNatProgram_run, constant_run, singleProgram_run, consP_run, Program.identity_run, wordTok]
  by_cases h2 : tag = 2
  · subst h2; simp [orBP]
  by_cases h3 : tag = 3
  · subst h3; simp [orBP]
  by_cases h4 : tag = 4
  · subst h4; simp [orBP]
  by_cases h5 : tag = 5
  · subst h5; simp [orBP]
  by_cases h0 : tag = 0
  · subst h0; simp [orBP]
  by_cases h1 : tag = 1
  · subst h1; simp [orBP]
  by_cases h7 : tag = 7
  · subst h7; simp [orBP]
  · simp [orBP, h0, h1, h2, h3, h4, h5, h7]

end Programs

end SymPlGH.Record.Direct
