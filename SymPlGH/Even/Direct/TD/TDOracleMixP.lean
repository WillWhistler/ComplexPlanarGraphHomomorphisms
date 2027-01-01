module

public import SymPlGH.Even.Direct.TD.TDOracleMix
public import SymPlGH.Even.Direct.Core.CoreWordLens

/-!
# The left lifts, the leaf flags and the one-run typed values of the word nodes, as programs

Lemma 14.37 at the typed datum (Lemmas 14.24, 14.34 and 14.37). The typed oracle table
of the route reads, at every word node, its left lift `(outPC J)⁻¹ ρ_J` and whether it is the leaf of an island core.

* The relative left lifts of the word nodes (`wordLeftOffsets`) are read by the stack reading of the offsets of the
  variables on the tokens respelled for the word nodes: a word node as a reader whose letter code is no letter, so the
  stack reading pushes the inverse permutation of its output word; an occurrence and a reader as a node without
  variables, a letter of a selection as a node without variables tensored on (`wordLeftTok`,
  `foldl_wordLeftTok_tokens`, `wordLeftLiftsProgram`).
* The leaf flags of the word nodes (`wordLeafFlags`) are one flag per word node token, read off its label at a table
  node (`leafFlagTok`, `wordLeafFlags_eq_flatMap`, `wordLeafFlagsProgram`).
* A word node whose turn coordinates read one run of the letters of its value is typed in one pass over its tokens
  from its left lift, its references without letters at `1` (`typedToksZ`); the pass is the tokens typed at their
  running lifts (`typedToksZ_eq_zipWith`), the permutations and the lengths of the words read off their tables
  (`wordLens_getD_eraseDecorated`), so it is computed in polynomial time (`typedToksZP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (DecoTok Tok)

/-! ## The left lifts of the word nodes -/

section Lifts

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)

/-- **A token respelled for the stack reading of the left lifts of the word nodes**: a word node as a reader whose
letter code `n` is no letter, with the permutation of its output word; every other token as for the right lifts
(`wordTok`). -/
def wordLeftTok (n : ℕ) (tp : CToken × H) : List (CToken × H) :=
  if tp.1.1 = 2 ∨ tp.1.1 = 3 ∨ tp.1.1 = 4 ∨ tp.1.1 = 5 then [((1, n, (0, false), (0, false)), tp.2)]
  else wordTok tp

/-- A letter of a selection is respelled as for the right lifts. -/
theorem wordLeftTok_letterTok (n : ℕ) (a : Fin R₀.letters) (h : H) :
    wordLeftTok n (CExpr.letterTok a, h) = wordTok (CExpr.letterTok a, h) := by
  simp [wordLeftTok, CExpr.letterTok]

/-- **The stack reading of the respelled tokens of a compressed expression pushes the permutation of its output
letters with the relative left lifts of its word nodes.** -/
theorem foldl_wordLeftTok_tokens : ∀ (c : CExpr R₀.signature) (rest : List (CToken × H))
    (st : List (H × List (Option (Fin R₀.letters) × H))),
    ((c.tokens.flatMap fun t => wordLeftTok R₀.letters (t, tokenPerm T X ws t)) ++ rest).foldl
        (liftOffsetStep (R := R₀)) st =
      rest.foldl (liftOffsetStep (R := R₀))
        ((wordPerm T.σ (outLettersC X ws c), (wordLeftOffsets T X ws c).map fun h => (none, h)) :: st)
  | .occ k, rest, st => by
      simp [CExpr.tokens, wordLeftTok, wordTok, liftOffsetStep, tokenPerm, k.isLt, outLettersC, wordLeftOffsets]
  | .read a, rest, st => by
      simp [CExpr.tokens, wordLeftTok, wordTok, liftOffsetStep, tokenPerm, tokenLetter, a.isLt, outLettersC,
        wordLeftOffsets]
  | .table l s t, rest, st => by
      simp [CExpr.tokens, wordLeftTok, liftOffsetStep, tokenPerm, tokenLetter, outLettersC, wordLeftOffsets,
        portWordPerm]
  | .identity w, rest, st => by
      simp [CExpr.tokens, wordLeftTok, liftOffsetStep, tokenPerm, tokenLetter, outLettersC, wordLeftOffsets,
        portWordPerm]
  | .cup w, rest, st => by
      simp [CExpr.tokens, wordLeftTok, liftOffsetStep, tokenPerm, tokenLetter, outLettersC, wordLeftOffsets,
        portWordPerm, dualPortPerm, wordPerm_append]
  | .cap w, rest, st => by
      simp [CExpr.tokens, wordLeftTok, liftOffsetStep, tokenPerm, tokenLetter, outLettersC, wordLeftOffsets]
  | .select ls, rest, st => by
      have hl : ∀ ls' : List (Fin R₀.letters),
          (ls'.flatMap fun a => wordLeftTok R₀.letters (CExpr.letterTok a, tokenPerm T X ws (CExpr.letterTok a))) =
            ls'.flatMap fun a => wordTok (CExpr.letterTok a, tokenPerm T X ws (CExpr.letterTok a)) := by
        intro ls'
        refine List.flatMap_congr fun a _ => ?_
        exact wordLeftTok_letterTok _ a _
      have h := foldl_wordTok_tokens T X ws (.select ls) rest st
      simp only [CExpr.tokens, List.flatMap_cons, List.flatMap_map, List.append_assoc] at h ⊢
      have h6 : wordLeftTok R₀.letters ((6, 0, (0, false), (0, false)), tokenPerm T X ws (6, 0, (0, false), (0, false)))
          = wordTok ((6, 0, (0, false), (0, false)), tokenPerm T X ws (6, 0, (0, false), (0, false))) := by
        simp [wordLeftTok]
      rw [h6, hl, h]
      simp [wordOffsets, wordLeftOffsets]
  | .comp f g, rest, st => by
      simp only [CExpr.tokens, List.flatMap_append, List.append_assoc]
      rw [foldl_wordLeftTok_tokens f, foldl_wordLeftTok_tokens g]
      simp [wordLeftTok, wordTok, liftOffsetStep, outLettersC, wordLeftOffsets, compTok]
  | .tensor f g, rest, st => by
      simp only [CExpr.tokens, List.flatMap_append, List.append_assoc]
      rw [foldl_wordLeftTok_tokens f, foldl_wordLeftTok_tokens g]
      simp [wordLeftTok, wordTok, liftOffsetStep, outLettersC, wordLeftOffsets, wordPerm_append, tensTok,
        Function.comp_def]

end Lifts

/-! ## The leaf flags of the word nodes -/

section Flags

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L}

/-- **The leaf flag of a token**: the leaf test of its label at a table node, `false` at an identity, a cup and a cap,
and no flag at the other tokens. -/
def leafFlagTok (isLeaf : ℕ → Bool) (t : CToken) : List Bool :=
  if t.1 = 2 then [isLeaf t.2.1] else if t.1 = 3 ∨ t.1 = 4 ∨ t.1 = 5 then [false] else []

/-- **The leaf flags of the word nodes are read off the tokens**, one flag per word node token. -/
theorem wordLeafFlags_eq_flatMap (isLeaf : ℕ → Bool) : ∀ c : CExpr R₀.signature,
    wordLeafFlags isLeaf c = c.tokens.flatMap (leafFlagTok isLeaf)
  | .occ _ => by simp [wordLeafFlags, CExpr.tokens, leafFlagTok]
  | .read _ => by simp [wordLeafFlags, CExpr.tokens, leafFlagTok]
  | .table _ _ _ => by simp [wordLeafFlags, CExpr.tokens, leafFlagTok]
  | .identity _ => by simp [wordLeafFlags, CExpr.tokens, leafFlagTok]
  | .cup _ => by simp [wordLeafFlags, CExpr.tokens, leafFlagTok]
  | .cap _ => by simp [wordLeafFlags, CExpr.tokens, leafFlagTok]
  | .select ls => by
      simp [wordLeafFlags, CExpr.tokens, leafFlagTok, CExpr.letterTok]
  | .comp f g => by
      simp only [wordLeafFlags, CExpr.tokens, List.flatMap_append, wordLeafFlags_eq_flatMap isLeaf f,
        wordLeafFlags_eq_flatMap isLeaf g]
      simp [leafFlagTok, compTok]
  | .tensor f g => by
      simp only [wordLeafFlags, CExpr.tokens, List.flatMap_append, wordLeafFlags_eq_flatMap isLeaf f,
        wordLeafFlags_eq_flatMap isLeaf g]
      simp [leafFlagTok, tensTok]

end Flags

/-! ## The one-run typed values -/

section Runs

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a) (P : DecoProgram)

/-- **The one-run typed tokens are the tokens typed at their running lifts**, its references without letters at
`1`. -/
theorem typedToksZ_eq_zipWith : ∀ (l : H) (ts : List (DecoTok R₀ RT.Perms)),
    typedToksZ T lo hreaders P l ts =
      List.zipWith (oracleTokZ T lo hreaders P) (runLifts l (ts.map (tokPerm T lo P))) ts
  | _, [] => rfl
  | l, t :: ts => by
      simp only [typedToksZ, List.map_cons, runLifts, List.zipWith_cons_cons, typedToksZ_eq_zipWith _ ts]

end Runs

/-- **The length of a decorated word read off the lengths of the words of the erased program.** -/
theorem wordLens_getD_eraseDecorated (P : DecoProgram) (j : ℕ) (b : Bool) :
    (CoreProg.wordLens (eraseDecorated P)).getD j 0 = (decoWordAt P j b).length := by
  rw [← CoreProg.word_length, ← word_eraseDecorated, List.length_map]
  cases b <;> simp [decoWordAt]

/-! ## The programs -/

section Programs

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB BB PB ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run zipP zipP_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run isNatProgram isNatProgram_run singleProgram singleProgram_run orBP orBP_run
  andBP andBP_run tokBits termBits permsBits)

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  (letterP : Program (ℕ × Bool) ℕ PB NB) (letter_run : ∀ x, letterP.run x = (X.letterOf x).val)

/-! ### The left lifts -/

/-- **A token respelled for the stack reading of the left lifts** as a program. -/
def wordLeftTokProgram (n : ℕ) : Program (CToken × H) (List (CToken × H)) (tokenLiftBits H)
    (listBitEncoding (tokenLiftBits H)) :=
  let I := tokenLiftBits H
  let tag : Program _ ℕ I NB := (projectFirst NB _).comp (projectFirst ctokenBits (liftBits H))
  let π : Program _ H I (liftBits H) := projectSecond ctokenBits (liftBits H)
  ifProgram (orBP (isNatProgram tag 2) (orBP (isNatProgram tag 3) (orBP (isNatProgram tag 4) (isNatProgram tag 5))))
    (singleProgram ((constant _ ctokenBits (1, n, (0, false), (0, false))).fanout π)) (wordTokP (H := H))

/-- Running the program `wordLeftTokProgram (H := H) n` on `tp` returns `wordLeftTok n tp`. -/
theorem wordLeftTokProgram_run (n : ℕ) (tp : CToken × H) : (wordLeftTokProgram (H := H) n).run tp = wordLeftTok n tp := by
  obtain ⟨⟨tag, num, q1, q2⟩, π⟩ := tp
  simp only [wordLeftTokProgram, ifProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    isNatProgram_run, constant_run, singleProgram_run, orBP_run, wordTokP_run, wordLeftTok]
  by_cases h : tag = 2 ∨ tag = 3 ∨ tag = 4 ∨ tag = 5
  · rcases h with h | h | h | h <;> subst h <;> simp
  · simp only [not_or] at h
    obtain ⟨h2, h3, h4, h5⟩ := h
    simp [h2, h3, h4, h5]

/-- **The relative left lifts of the word nodes**, from the tokens of the compressed expression and its word program:
the offsets on top of the stack after one pass over the tokens respelled for the left lifts. -/
def wordLeftLiftsProgram : Program (List CToken × WordProgram) (List H)
    (prodBitEncoding (listBitEncoding ctokenBits) (listBitEncoding wordNodeBits)) (listBitEncoding (liftBits H)) :=
  let I := prodBitEncoding (listBitEncoding ctokenBits) (listBitEncoding wordNodeBits)
  let toks : Program _ (List CToken) I (listBitEncoding ctokenBits) := projectFirst _ _
  let ws : Program _ WordProgram I (listBitEncoding wordNodeBits) := projectSecond _ _
  let table := (wordPermTableProgram T X letterP letter_run).comp ws
  let annotated : Program _ (List (CToken × H)) I (listBitEncoding (tokenLiftBits H)) :=
    (mapFramedList (tokenEntryProgram T)).comp ((attachRetainedToFramedList ctokenBits (liftTableBits H)).comp
      (toks.fanout table))
  let respelled : Program _ (List (CToken × H)) I (listBitEncoding (tokenLiftBits H)) :=
    (flattenFramedList (tokenLiftBits H)).comp ((mapFramedList (wordLeftTokProgram (H := H) R₀.letters)).comp annotated)
  let stack := (liftFoldProgram (R := R₀) (H := H)).comp
    ((constant I (offsetStackBits R₀.letters H) []).fanout respelled)
  let top := (selectFramedListGetD (stackEntryBits R₀.letters H) (1, [])).comp ((constant I NB 0).fanout stack)
  (mapFramedList (projectSecond (optionBitEncoding (finBitEncoding R₀.letters)) (liftBits H))).comp
    ((projectSecond (liftBits H) (offsetListBits R₀.letters H)).comp top)

/-- **The program lists the relative left lifts of the word nodes.** -/
theorem wordLeftLiftsProgram_run (c : CExpr R₀.signature) (ws : WordProgram) :
    (wordLeftLiftsProgram T X letterP letter_run).run (c.tokens, ws) = wordLeftOffsets T X ws c := by
  have ha : (c.tokens.map fun t => (tokenEntryProgram T).run (t, wordPermTable T X ws)) =
      c.tokens.map fun t => (t, tokenPerm T X ws t) := by
    refine List.map_congr_left fun t _ => ?_
    simp only [tokenEntryProgram, Program.fanout_run, projectFirst_run, tokenPermProgram_run, tokenPermOf_table]
  have h := foldl_wordLeftTok_tokens T X ws c [] []
  rw [List.append_nil] at h
  simp only [wordLeftLiftsProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    constant_run, wordPermTableProgram_run, attachRetainedToFramedList_run, mapFramedList_run, List.map_map,
    Function.comp_def, ha, flattenFramedList_run, wordLeftTokProgram_run, liftFoldProgram_run, selectFramedListGetD_run]
  rw [← List.flatMap_def, h]
  simp [Function.comp_def]

/-! ### The leaf flags -/

omit [Group H] [Fintype H] in
/-- **The leaf flag of a token** as a program, the leaf test of a label given by a program. -/
def leafFlagTokProgram (leafP : Program ℕ Bool NB BB) : Program CToken (List Bool) ctokenBits (listBitEncoding BB) :=
  let tag : Program CToken ℕ ctokenBits NB := projectFirst _ _
  let num : Program CToken ℕ ctokenBits NB := (projectFirst _ _).comp (projectSecond _ _)
  ifProgram (isNatProgram tag 2) (singleProgram (leafP.comp num))
    (ifProgram (orBP (isNatProgram tag 3) (orBP (isNatProgram tag 4) (isNatProgram tag 5))) (singleProgram (constant _ BB false))
      (constant _ _ []))

omit [Group H] [Fintype H] in
/-- Under `hleaf`, running the program `leafFlagTokProgram leafP` on `t` returns `leafFlagTok isLeaf t`. -/
theorem leafFlagTokProgram_run (leafP : Program ℕ Bool NB BB) (isLeaf : ℕ → Bool)
    (hleaf : ∀ l, leafP.run l = isLeaf l) (t : CToken) : (leafFlagTokProgram leafP).run t = leafFlagTok isLeaf t := by
  obtain ⟨tag, num, q1, q2⟩ := t
  simp only [leafFlagTokProgram, ifProgram_run, Program.comp_run, projectFirst_run, projectSecond_run, isNatProgram_run, singleProgram_run,
    orBP_run, constant_run, hleaf, leafFlagTok]
  by_cases h2 : tag = 2
  · subst h2; simp
  · by_cases h : tag = 3 ∨ tag = 4 ∨ tag = 5
    · rcases h with h | h | h <;> subst h <;> simp
    · simp only [not_or] at h
      obtain ⟨h3, h4, h5⟩ := h
      simp [h2, h3, h4, h5]

omit [Group H] [Fintype H] in
/-- **The leaf flags of the word nodes** from the tokens of the compressed expression, the leaf test of a label given
by a program. -/
def wordLeafFlagsProgram (leafP : Program ℕ Bool NB BB) :
    Program (List CToken) (List Bool) (listBitEncoding ctokenBits) (listBitEncoding BB) :=
  (flattenFramedList BB).comp (mapFramedList (leafFlagTokProgram leafP))

omit [Group H] [Fintype H] in
/-- **The program lists the leaf flags of the word nodes.** -/
theorem wordLeafFlagsProgram_run (leafP : Program ℕ Bool NB BB) (isLeaf : ℕ → Bool)
    (hleaf : ∀ l, leafP.run l = isLeaf l) (c : CExpr R₀.signature) :
    (wordLeafFlagsProgram leafP).run c.tokens = wordLeafFlags isLeaf c := by
  have h : (leafFlagTokProgram leafP).run = leafFlagTok isLeaf := funext (leafFlagTokProgram_run leafP isLeaf hleaf)
  simp only [wordLeafFlagsProgram, Program.comp_run, mapFramedList_run, flattenFramedList_run, h,
    wordLeafFlags_eq_flatMap isLeaf c, List.flatMap_def]

/-! ### The fields of a token -/

omit [Group H] [Fintype H] in
/-- The tag of a token with its member as an address. -/
def tokTagP : Program (DecoTok R₀ ℕ) ℕ (rtokBits (R₀ := R₀)) NB := projectFirst _ _

omit [Group H] [Fintype H] in
/-- Running the program `tokTagP` on `t` returns `t.1`. -/
@[simp] theorem tokTagP_run (t : DecoTok R₀ ℕ) : (tokTagP (R₀ := R₀)).run t = t.1 := rfl

omit [Group H] [Fintype H] in
/-- The explicit word of a token with its member as an address. -/
def tokSelProgram : Program (DecoTok R₀ ℕ) (SelWord R₀) (rtokBits (R₀ := R₀)) (EvenProg.selWordBits (R := R₀)) :=
  (projectFirst _ _).comp (projectSecond _ _)

omit [Group H] [Fintype H] in
/-- Running the program `tokSelProgram` on `t` returns `t.2.1`. -/
@[simp] theorem tokSelProgram_run (t : DecoTok R₀ ℕ) : (tokSelProgram (R₀ := R₀)).run t = t.2.1 := rfl

omit [Group H] [Fintype H] in
/-- The node of a token with its member as an address. -/
def tokNodeProgram : Program (DecoTok R₀ ℕ) ℕ (rtokBits (R₀ := R₀)) NB :=
  (projectFirst _ _).comp ((projectSecond _ _).comp (projectSecond _ _))

omit [Group H] [Fintype H] in
/-- Running the program `tokNodeProgram` on `t` returns `t.2.2.1`. -/
@[simp] theorem tokNodeProgram_run (t : DecoTok R₀ ℕ) : (tokNodeProgram (R₀ := R₀)).run t = t.2.2.1 := rfl

/-! ### The one-run typed values -/

/-- The encoding of the input of the typed tokens of a value: the lift and the tokens, the values of the group words,
the table of the permutations of the words and the lengths of the words. -/
abbrev tvInBits : BitEncoding ((H × List (DecoTok R₀ ℕ)) × (List RT.Perms × (List (H × H) × List ℕ))) :=
  prodBitEncoding (prodBitEncoding (liftBits H) (listBitEncoding (rtokBits (R₀ := R₀))))
    (prodBitEncoding (listBitEncoding (permsBits (R := RT))) (prodBitEncoding (liftTableBits H) (listBitEncoding NB)))

/-- **The one-run typed tokens as a program**: every token, with its member read as the value of a group word, typed
at its running lift, at `1` for a reference whose word has length `0`, read off the tables of the permutations and of
the lengths of the words. -/
def typedToksZP : Program ((H × List (DecoTok R₀ ℕ)) × (List RT.Perms × (List (H × H) × List ℕ)))
    (List (Tok RT)) (tvInBits (R₀ := R₀) (RT := RT) (H := H)) (termBits RT) :=
  let I := tvInBits (R₀ := R₀) (RT := RT) (H := H)
  let l0 : Program _ H I (liftBits H) := (projectFirst _ _).comp (projectFirst _ _)
  let toks : Program _ (List (DecoTok R₀ ℕ)) I (listBitEncoding (rtokBits (R₀ := R₀))) :=
    (projectSecond _ _).comp (projectFirst _ _)
  let vals : Program _ (List RT.Perms) I (listBitEncoding (permsBits (R := RT))) :=
    (projectFirst _ _).comp (projectSecond _ _)
  let tab : Program _ (List (H × H)) I (liftTableBits H) :=
    (projectFirst _ _).comp ((projectSecond _ _).comp (projectSecond _ _))
  let lens : Program _ (List ℕ) I (listBitEncoding NB) :=
    (projectSecond _ _).comp ((projectSecond _ _).comp (projectSecond _ _))
  let perms : Program _ (List H) I (listBitEncoding (liftBits H)) :=
    mapWithProgram toks ((tokPermTP T hreaders).comp ((projectFirst _ _).fanout (tab.comp (projectSecond _ _))))
  let lifts : Program _ (List H) I (listBitEncoding (liftBits H)) := (runLiftsProgram (H := H)).comp (l0.fanout perms)
  let J := prodBitEncoding (prodBitEncoding (liftBits H) (rtokBits (R₀ := R₀))) I
  let lProgram : Program _ H J (liftBits H) := (projectFirst _ _).comp (projectFirst _ _)
  let tP : Program _ (DecoTok R₀ ℕ) J (rtokBits (R₀ := R₀)) := (projectSecond _ _).comp (projectFirst _ _)
  let lift' : Program _ H J (liftBits H) :=
    ifProgram (andBP (isNatProgram ((tokTagP (R₀ := R₀)).comp tP) 1)
      (isNatProgram (getDP ((tokNodeProgram (R₀ := R₀)).comp tP) (lens.comp (projectSecond _ _)) 0) 0)) (constant _ _ 1) lProgram
  mapWithProgram (zipP ((0, [], 0, 0, false) : DecoTok R₀ ℕ) lifts toks) ((oracleTokTP T hreaders).comp
    (lift'.fanout (tP.fanout ((vals.comp (projectSecond _ _)).fanout (tab.comp (projectSecond _ _))))))

/-- **The program gives the one-run typed tokens** of the tokens with their members read as values, at the tables of
the permutations and of the lengths of the words of the program. -/
theorem typedToksZP_run (P : DecoProgram) (l : H) (ts : List (DecoTok R₀ ℕ)) (vals : List RT.Perms) :
    (typedToksZP T hreaders).run ((l, ts), (vals, (wordPermTable T X (eraseDecorated P),
      CoreProg.wordLens (eraseDecorated P)))) =
      typedToksZ T X.letterOf hreaders P l (ts.map (DecoSel.mapTok fun k => vals.getD k 1)) := by
  rw [typedToksZ_eq_zipWith]
  simp only [typedToksZP, mapWithProgram_run, zipP_run, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, runLiftsProgram_run, tokPermTP_run, oracleTokTP_run, ifProgram_run, andBP_run, isNatProgram_run, getDP_run,
    constant_run, tokTagP_run, tokNodeProgram_run, List.map_map, Function.comp_def]
  have hp : (ts.map fun t => tokPermT T (wordPermTable T X (eraseDecorated P)) t) =
      ts.map fun t => tokPerm T X.letterOf P (DecoSel.mapTok (fun k => vals.getD k 1) t) := by
    refine List.map_congr_left fun t _ => ?_
    rw [← tokPermT_mapTok T (fun k => vals.getD k 1), tokPermT_table]
  rw [hp, List.map_zip_eq_zipWith, List.zipWith_map_right]
  congr 1
  funext a t
  obtain ⟨tag, s, j, g, b⟩ := t
  dsimp only [Function.curry]
  rw [oracleTokT_table T X hreaders P]
  unfold oracleTokZ refLiftZ
  simp only [DecoSel.mapTok, wordLens_getD_eraseDecorated P j b]
  by_cases h1 : tag = 1
  · subst h1
    simp
  · simp [h1]

end Programs

end SymPlGH.Record.Direct
