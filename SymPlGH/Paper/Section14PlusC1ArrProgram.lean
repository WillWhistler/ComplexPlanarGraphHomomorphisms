module

public import SymPlGH.Paper.Section14PlusC1ArrMachine
public import SymPlGH.Paper.Section14PlusDiscFamilyNodes
public import SymPlGH.Even.Direct.Compile.CompileProgramNodeRun
public import SymPlGH.Complexity.Structured.ExactFiniteTagLookup

/-!
# The code of the arrangement of a body read off its tokens, as a program (proof of Lemma 14.36)

Every string of a token is spelled from the windows of the words of the expansion, at most `N` letters, read in the
letters and cut (`arrStrP`, `arrDualStrP`); with the tag cut at `12` this is the token read by the machine
(`arrFTokP`). The machine read from right to left over the tokens of a body leaves its stack letter on top
(`arrTopP`, `arrTopP_run`), and its items are those of the arrangement of the body cut at bounded words
(`arrItemsP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Section14Composite SymPlGH.Record.Direct
  SymPlGH.NativeOwner
open SymPlGH.Record.Direct.CompileProg (WInfo WIB wIsB windowsOf winfo PB RB oWB BB ifProgram ifProgram_run notP
  notP_run andP andP_run portBW portBW_eq portBWProgram portBWProgram_run boundedRow boundedRow_eq matePort
  matePort_run)

attribute [local instance] Classical.propDecidable

variable {n N Dn : ℕ}

/-! ## Words spelled from the windows -/

/-- **The spelled word of a symbolic string of at most `N` letters**, from the windows; none otherwise. -/
def spellBWP (N : ℕ) : Program (List SItem × List WInfo) (Option Word) (prodBitEncoding RB wIsB) oWB :=
  let I := prodBitEncoding RB wIsB
  let bws : Program _ (List (Option Word)) I (listBitEncoding oWB) :=
    (mapFramedList (portBWProgram N)).comp (attachRetainedToFramedList PB wIsB)
  let allSome : Program _ Bool I BB := allBoolFramedListProgram.comp ((mapFramedList (optionIsSome RB)).comp bws)
  let w : Program _ Word I RB := (flattenFramedList PB).comp ((mapFramedList (optionGetD RB [])).comp bws)
  ifProgram (andP allSome (notP (lessThan.comp ((constant I NB N).fanout ((lengthFramedList PB).comp w)))))
    ((optionSome RB).comp w) (constant _ _ none)

theorem spellBWP_run (N : ℕ) (s : List SItem) (wins : List WInfo) :
    (spellBWP N).run (s, wins) = boundedRow N wins id s := by
  simp only [spellBWP, ifProgram_run, Program.comp_run, Program.fanout_run, andP_run, notP_run, lessThan_run,
    constant_run, lengthFramedList_run, flattenFramedList_run, mapFramedList_run, attachRetainedToFramedList_run,
    allBoolFramedListProgram_run, List.map_map, Function.comp_def, optionIsSome_run, optionGetD_run, optionSome_run,
    portBWProgram_run, SymPlGH.Shared.foldl_and_eq_all]
  unfold boundedRow
  have ha : (s.map fun p => (portBW N wins p).isSome).all id = s.all fun p => (portBW N wins p).isSome := by
    simp [List.all_map]
  rw [ha]
  change _ = if (s.all fun p => (portBW N wins p).isSome) = true then
    (if ((s.map fun p => (portBW N wins p).getD []).flatten).length ≤ N then
      some ((s.map fun p => (portBW N wins p).getD []).flatten) else none) else none
  cases s.all fun p => (portBW N wins p).isSome
  · simp
  · simp only [Bool.true_and, ↓reduceIte]
    simp

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

theorem spellBWP_spell (N : ℕ) (s : List SItem) :
    (spellBWP N).run (s, windowsOf N (Cat.plusProgram ws)) =
      if (spellW Cat ws s).length ≤ N then some (spellW Cat ws s) else none := by
  rw [spellBWP_run, boundedRow_eq]
  rfl

/-! ## Cutting a word read in the letters -/

variable (n N) in
/-- The words of at most `N` letters, as their lists of values. -/
def arrBWTags : List (ArrBW n N) := (Finset.univ : Finset (BoundedList (Fin n) N)).toList.map some

variable (n N) in
/-- The list of values of a word of at most `N` letters. -/
def arrBWVal (o : ArrBW n N) : List ℕ := (o.map fun b => b.1.map Fin.val).getD []

variable (n N) in
/-- The encoding of the words of at most `N` letters. -/
abbrev arrBWBits : BitEncoding (ArrBW n N) := finiteTypeBitEncoding (ArrBW n N)

variable (n N) in
/-- **A list of values cut as a word of at most `N` letters.** -/
def arrCutP : Program (List ℕ) (ArrBW n N) (listBitEncoding natBitEncoding) (arrBWBits n N) :=
  exactFiniteTagLookupProgram (listBitEncoding natBitEncoding) (arrBWBits n N) (arrBWTags n N) (arrBWVal n N) none

theorem arrCutP_run (l : List (Fin n)) : (arrCutP n N).run (l.map Fin.val) = arrClip l := by
  rw [arrCutP, exactFiniteTagLookupProgram_run]
  by_cases hl : l.length ≤ N
  · have hmem : l.map Fin.val ∈ (arrBWTags n N).map (arrBWVal n N) :=
      List.mem_map.mpr ⟨some ⟨l, hl⟩, List.mem_map.mpr ⟨⟨l, hl⟩, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩, rfl⟩
    have hv := exactFiniteTagLookupProgram_value (listBitEncoding natBitEncoding) (arrBWBits n N) (arrBWTags n N)
      (arrBWVal n N) none (l.map Fin.val) hmem
    rw [exactFiniteTagLookupProgram_run] at hv
    have hlt : ((arrBWTags n N).map (arrBWVal n N)).idxOf (l.map Fin.val) < (arrBWTags n N).length := by
      simpa using List.idxOf_lt_length_iff.mpr hmem
    rw [List.getElem?_eq_getElem hlt, Option.getD_some] at hv ⊢
    have hsome : ∃ b, (arrBWTags n N)[((arrBWTags n N).map (arrBWVal n N)).idxOf (l.map Fin.val)] = some b := by
      have := List.getElem_mem hlt
      simp only [arrBWTags, List.mem_map] at this
      obtain ⟨b, -, hb⟩ := this
      exact ⟨b, hb.symm⟩
    obtain ⟨b, hb⟩ := hsome
    rw [hb] at hv ⊢
    simp only [arrBWVal, Option.map_some, Option.getD_some] at hv
    have hbl : b.1 = l := List.map_injective_iff.mpr Fin.val_injective hv
    simp only [arrClip, hl, dite_true]
    congr 1
    exact Subtype.ext hbl
  · have hnm : l.map Fin.val ∉ (arrBWTags n N).map (arrBWVal n N) := by
      intro hm
      simp only [arrBWTags, List.map_map, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and,
        Function.comp_apply, arrBWVal, Option.map_some, Option.getD_some] at hm
      obtain ⟨b, hb⟩ := hm
      have := congrArg List.length hb
      simp only [List.length_map] at this
      exact hl (this ▸ b.2)
    rw [List.getElem?_eq_none (by simpa using List.idxOf_eq_length hnm |>.symm.le)]
    simp [arrClip, hl]

/-! ## The token read by the machine -/

variable (letterP : Program Letter ℕ PB natBitEncoding)

variable (n N) in
/-- A spelled word of at most `N` letters read in the letters and cut. -/
def arrLetCutP : Program (Option Word) (ArrBW n N) oWB (arrBWBits n N) :=
  ifProgram (optionIsSome RB)
    ((arrCutP n N).comp ((mapFramedList letterP).comp (optionGetD RB [])))
    (constant _ _ none)

theorem arrLetCutP_run (lo : Letter → Fin n) (hlo : ∀ a, letterP.run a = (lo a).val) (w : Word) :
    (arrLetCutP n N letterP).run (if w.length ≤ N then some w else none) = arrClip (w.map lo) := by
  by_cases hw : w.length ≤ N
  · simp only [arrLetCutP, hw, ↓reduceIte, ifProgram_run, optionIsSome_run, Option.isSome_some, Program.comp_run,
      optionGetD_run, Option.getD_some, mapFramedList_run]
    have : w.map letterP.run = (w.map lo).map Fin.val := by
      rw [List.map_map]; exact List.map_congr_left fun a _ => hlo a
    rw [this, arrCutP_run]
  · simp [arrLetCutP, hw, ifProgram_run, arrClip]

/-- The encoding of the tokens read by the machine. -/
abbrev arrFTokBits (n N : ℕ) : BitEncoding (ArrFTok n N) :=
  prodBitEncoding (finBitEncoding 13) (prodBitEncoding (arrBWBits n N) (prodBitEncoding (arrBWBits n N)
    (prodBitEncoding (arrBWBits n N) (arrBWBits n N))))

/-- The symbolic string `i` of a token. -/
def arrStrSP (i : ℕ) : Program (DTok P × List WInfo) (List SItem) (prodBitEncoding (dtokBits P) wIsB) RB :=
  (selectFramedListGetD RB []).comp ((constant _ NB i).fanout
    ((projectFirst (listBitEncoding RB) _).comp ((projectSecond NB _).comp (projectFirst _ wIsB))))

theorem arrStrSP_run (i : ℕ) (t : DTok P) (wins : List WInfo) :
    (arrStrSP (P := P) i).run (t, wins) = t.2.1.getD i [] := by
  simp [arrStrSP, List.getD_eq_getElem?_getD]

/-- The symbolic dual of a symbolic string. -/
def arrDualSP {I : Type} {eI : BitEncoding I} (s : Program I (List SItem) eI RB) : Program I (List SItem) eI RB :=
  (mapFramedList matePort).comp ((reverseFramedList PB).comp s)

variable (n N) in
/-- **The string `i` of a token**, spelled, read in the letters and cut. -/
def arrStrP (i : ℕ) : Program (DTok P × List WInfo) (ArrBW n N) (prodBitEncoding (dtokBits P) wIsB)
    (arrBWBits n N) :=
  (arrLetCutP n N letterP).comp ((spellBWP N).comp ((arrStrSP i).fanout (projectSecond _ _)))

variable (n N) in
/-- **The dual of the string `i` of a token**, spelled, read in the letters and cut. -/
def arrDualStrP (i : ℕ) : Program (DTok P × List WInfo) (ArrBW n N) (prodBitEncoding (dtokBits P) wIsB)
    (arrBWBits n N) :=
  (arrLetCutP n N letterP).comp ((spellBWP N).comp ((arrDualSP (arrStrSP i)).fanout (projectSecond _ _)))

/-- The tag of a token cut at `12`. -/
def arrTagP : Program (DTok P × List WInfo) (Fin 13) (prodBitEncoding (dtokBits P) wIsB) (finBitEncoding 13) :=
  (exactFiniteTagLookupProgram natBitEncoding (finBitEncoding 13) (List.finRange 13) Fin.val 12).comp
    ((projectFirst NB _).comp (projectFirst _ wIsB))

theorem arrTagP_run (t : DTok P) (wins : List WInfo) :
    (arrTagP (P := P)).run (t, wins) = ⟨min t.1 12, by omega⟩ := by
  simp only [arrTagP, Program.comp_run, projectFirst_run, exactFiniteTagLookupProgram_run]
  by_cases h : t.1 < 13
  · have hm : t.1 ∈ (List.finRange 13).map Fin.val := by simp [h]
    have hv := exactFiniteTagLookupProgram_value natBitEncoding (finBitEncoding 13) (List.finRange 13) Fin.val 12 t.1 hm
    rw [exactFiniteTagLookupProgram_run] at hv
    exact Fin.ext (hv.trans (Nat.min_eq_left (by omega)).symm)
  · have hnm : t.1 ∉ (List.finRange 13).map Fin.val := by simp; omega
    rw [List.getElem?_eq_none (by simpa using List.idxOf_eq_length hnm |>.symm.le)]
    apply Fin.ext
    simp only [Option.getD_none, Fin.isValue]
    omega

variable (n N) in
/-- **The token read by the machine**, as a program of the token and the windows. -/
def arrFTokP : Program (DTok P × List WInfo) (ArrFTok n N) (prodBitEncoding (dtokBits P) wIsB) (arrFTokBits n N) :=
  arrTagP.fanout ((arrStrP n N letterP 0).fanout ((arrStrP n N letterP 1).fanout
    ((arrDualStrP n N letterP 1).fanout (arrStrP n N letterP 3))))

theorem arrFTokP_run (lo : Letter → Fin n) (hlo : ∀ a, letterP.run a = (lo a).val) (t : DTok P) :
    (arrFTokP n N letterP).run (t, windowsOf N (Cat.plusProgram ws)) = arrFTok (N := N) Cat ws lo t := by
  have hs : ∀ i, (arrStrP n N letterP i).run (t, windowsOf N (Cat.plusProgram ws)) = arrStr Cat ws lo t i := by
    intro i
    simp only [arrStrP, Program.comp_run, Program.fanout_run, projectSecond_run, arrStrSP_run, spellBWP_spell,
      arrLetCutP_run letterP lo hlo, arrStr]
  have hd : ∀ i, (arrDualStrP n N letterP i).run (t, windowsOf N (Cat.plusProgram ws)) =
      arrDualStr Cat ws lo t i := by
    intro i
    have hdual : (arrDualSP (arrStrSP (P := P) i)).run (t, windowsOf N (Cat.plusProgram ws)) =
        sDualW (t.2.1.getD i []) := by
      simp only [arrDualSP, Program.comp_run, mapFramedList_run, reverseFramedList_run, arrStrSP_run, sDualW,
        SymPlGH.Record.Direct.CompileProg.dualWord_eq]
      apply List.map_congr_left
      intro p _
      rw [matePort_run]
    simp only [arrDualStrP, Program.comp_run, Program.fanout_run, projectSecond_run, hdual, spellBWP_spell,
      spellW_dualW, arrLetCutP_run letterP lo hlo, arrDualStr, dualStr_eq]
  simp only [arrFTokP, Program.fanout_run, arrTagP_run, hs, hd, arrFTok]

/-! ## The machine over the tokens of a body -/

variable {I : Type} {eI : BitEncoding I} (toks : Program I (List (DTok P)) eI (dtoksBits P))
  (wins : Program I (List WInfo) eI wIsB)

variable (n N Dn) in
/-- **The top letter of the stack of the machine** read from right to left over the tokens. -/
def arrTopP : Program I (ArrVal n N Dn) eI (stkBits (α := ArrVal n N Dn)) :=
  let fts : Program I (List (ArrFTok n N)) eI (listBitEncoding (arrFTokBits n N)) :=
    (reverseFramedList (arrFTokBits n N)).comp ((mapFramedList (arrFTokP n N letterP)).comp
      ((attachRetainedToFramedList (dtokBits P) wIsB).comp (toks.fanout wins)))
  let st := (finStackP (arrFTokBits n N) (arrDflt n N Dn) (arrDelta n N Dn)).comp
    ((constant eI (listBitEncoding (stkBits (α := ArrVal n N Dn))) []).fanout fts)
  (selectFramedListGetD (stkBits (α := ArrVal n N Dn)) (arrDflt n N Dn)).comp ((constant eI NB 0).fanout st)

theorem arrTopP_run (lo : Letter → Fin n) (hlo : ∀ a, letterP.run a = (lo a).val) (x : I)
    (hw : wins.run x = windowsOf N (Cat.plusProgram ws)) :
    (arrTopP n N Dn letterP toks wins).run x =
      (((toks.run x).map (arrFTok (N := N) Cat ws lo)).reverse.foldl (arrStep n N Dn) []).getD 0 (arrDflt n N Dn) := by
  simp only [arrTopP, Program.comp_run, Program.fanout_run, constant_run, selectFramedListGetD_run, finStackP_run,
    reverseFramedList_run, mapFramedList_run, attachRetainedToFramedList_run, List.map_map, hw,
    List.getD_eq_getElem?_getD]
  have hm : (toks.run x).map ((arrFTokP n N letterP).run ∘ fun e => (e, windowsOf N (Cat.plusProgram ws))) =
      (toks.run x).map (arrFTok Cat ws lo) :=
    List.map_congr_left fun t _ => arrFTokP_run Cat ws letterP lo hlo t
  rw [hm]

variable (n N Dn) in
/-- The encoding of the cut items. -/
abbrev arrItemsBits : BitEncoding (ArrBItems n N Dn) := finiteTypeBitEncoding (ArrBItems n N Dn)

variable (n N Dn) in
/-- **The cut items of the arrangement of a body**, as a program. -/
def arrItemsP : Program I (ArrBItems n N Dn) eI (arrItemsBits n N Dn) :=
  (ofFiniteDomain (stkBits (α := ArrVal n N Dn)) (arrItemsBits n N Dn) ArrVal.items).comp
    (arrTopP n N Dn letterP toks wins)

/-- **The program prints the items of the arrangement of a body cut at bounded words**, from the tokens of a
symbolic body that spells it. -/
theorem arrItemsP_run (lo : Letter → Fin n) (hlo : ∀ a, letterP.run a = (lo a).val) (x : I)
    (hw : wins.run x = windowsOf N (Cat.plusProgram ws)) {bs : SBody P} {b : Body Letter (Piece P)}
    (hrel : BodyRel (spellW Cat ws) (PieceRep Cat ws) (LocalRep Cat ws) bs b)
    (ht : toks.run x = Body.stoks Cat ws bs) :
    (arrItemsP n N Dn letterP toks wins).run x = itemsClip (arrBodyItems Cat ws lo b) := by
  simp only [arrItemsP, Program.comp_run, ofFiniteDomain_run]
  rw [arrTopP_run Cat ws letterP toks wins lo hlo x hw, ht, arrFold_body Cat ws lo bs b hrel []]
  rfl

end SymPlGH.Paper.Section14Record
