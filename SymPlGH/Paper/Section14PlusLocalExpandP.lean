module

public import SymPlGH.Paper.Section14PlusLocalExpand
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.EncodeAsBits
public import SymPlGH.Complexity.Structured.EncodedWordLift
public import SymPlGH.Even.Direct.Compile.CompileProgramWindowsFold

/-!
# The key of a compressed expression is computed in polynomial time (Lemmas 14.36 and 14.37)

* `letterIdxP`: the index of a letter in a fixed finite list, as a program;
* `wordCodesP`: the codes of the words of a word program and of their duals, by one pass over the program;
* `localKeyP`: **the key of a compressed expression at a word program**, a map over its tokens.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct (CExpr CToken ctokenBits compressBits compressBits_encode CompressedExpansion portWordAt
  OExpr WordProgram Letter Word wordNodeBits wordNodeCode)
open SymPlGH.Record.Direct.CompileProg (NB BB wordNodeCodeProgram wordNodeCodeProgram_run)
open SymPlGH.Complexity.TM2ThreadedListFold (IntermediateStateSizeBound)

attribute [local instance] Classical.propDecidable

variable (Ls : List Letter) (B : ℕ)

/-! ## The index of a letter -/

/-- The encoding of an index of a letter, or nothing. -/
abbrev idxBits : BitEncoding (Option (Fin Ls.length)) := finiteTypeBitEncoding (Option (Fin Ls.length))

/-- The test that a letter is the letter of the list at a position. -/
def letterEqP (j : ℕ) : Program (ℕ × Bool) Bool (prodBitEncoding NB BB) BB :=
  if h : j < Ls.length then
    (ofFiniteDomain (prodBitEncoding BB BB) BB (fun p : Bool × Bool => p.1 && p.2)).comp
      ((equal.comp ((projectFirst NB BB).fanout (constant _ NB Ls[j].1))).fanout
        ((ofFiniteDomain BB BB (fun b : Bool => b == Ls[j].2)).comp (projectSecond NB BB)))
  else constant _ BB false

theorem letterEqP_run_pos (j : ℕ) (h : j < Ls.length) (a : ℕ × Bool) :
    (letterEqP Ls j).run a = decide (Ls[j] = a) := by
  unfold letterEqP
  rw [dif_pos h]
  simp only [Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, constant_run, equal_run,
    ofFiniteDomain_run]
  generalize Ls[j] = y
  obtain ⟨x, b⟩ := a
  obtain ⟨y1, y2⟩ := y
  by_cases hx : x = y1
  · subst hx
    cases b <;> cases y2 <;> simp
  · have hy : y1 ≠ x := fun e => hx e.symm
    simp [hx, hy]

theorem letterEqP_run_neg (j : ℕ) (h : ¬ j < Ls.length) (a : ℕ × Bool) : (letterEqP Ls j).run a = false := by
  unfold letterEqP
  rw [dif_neg h]
  rfl

/-- The index of a letter among the first `j` of the list, as a program. -/
def letterSearchP : ℕ → Program (ℕ × Bool) (Option (Fin Ls.length)) (prodBitEncoding NB BB) (idxBits Ls)
  | 0 => constant _ _ none
  | j + 1 => (ofFiniteDomain (prodBitEncoding (idxBits Ls) BB) (idxBits Ls)
      (fun p : Option (Fin Ls.length) × Bool =>
        match p.1 with
        | some i => some i
        | none => if p.2 then (if h : j < Ls.length then some ⟨j, h⟩ else none) else none)).comp
      ((letterSearchP j).fanout (letterEqP Ls j))

theorem letterSearchP_run : ∀ (j : ℕ) (a : ℕ × Bool), (letterSearchP Ls j).run a = letterSearch Ls j a
  | 0, a => rfl
  | j + 1, a => by
      simp only [letterSearchP, Program.comp_run, Program.fanout_run, ofFiniteDomain_run, letterSearchP_run j a,
        letterSearch]
      by_cases h : j < Ls.length
      · rw [letterEqP_run_pos Ls j h]
        rcases letterSearch Ls j a with _ | i
        · by_cases he : Ls[j] = a <;> simp [h, he]
        · rfl
      · rw [letterEqP_run_neg Ls j h]
        rcases letterSearch Ls j a with _ | i
        · simp [h]
        · rfl

/-- **The index of a letter in the list, as a program.** -/
def letterIdxP : Program (ℕ × Bool) (Option (Fin Ls.length)) (prodBitEncoding NB BB) (idxBits Ls) :=
  letterSearchP Ls Ls.length

theorem letterIdxP_run (a : ℕ × Bool) : (letterIdxP Ls).run a = keyLetterIdx Ls a :=
  letterSearchP_run Ls _ a

/-! ## The codes of the words of a word program -/

/-- The encoding of the codes of a word and of its dual. -/
abbrev pwBits : BitEncoding (LWord Ls B × LWord Ls B) := finiteTypeBitEncoding (LWord Ls B × LWord Ls B)

/-- The code of a word of one letter from its index. -/
def singleCode (o : Option (Fin Ls.length)) : LWord Ls B := o.bind fun i => boundedCode B [i]

theorem spellCode_single (a : Letter) : spellCode Ls B [a] = singleCode Ls B (keyLetterIdx Ls a) := by
  unfold spellCode singleCode
  cases h : keyLetterIdx Ls a <;> simp [List.mapM_cons, h]

/-- The codes of a node from the tag of its code, the indices of its letter with both orientations and the codes at
its two references. -/
def nodeCombine (p : Option (Fin 5) × (Option (Fin Ls.length) × (Option (Fin Ls.length) ×
    ((LWord Ls B × LWord Ls B) × (LWord Ls B × LWord Ls B))))) : LWord Ls B × LWord Ls B :=
  match p with
  | (some 1, lf, lt, _, _) => (singleCode Ls B lf, singleCode Ls B lt)
  | (some 2, lf, lt, _, _) => (singleCode Ls B lt, singleCode Ls B lf)
  | (some 3, _, _, px, py) => (catCode Ls B px.1 py.1, catCode Ls B py.2 px.2)
  | (some 4, _, _, px, _) => (px.2, px.1)
  | _ => wpair Ls B []

/-- **The codes of a node of a word program**, from the codes of the earlier nodes, as a program. -/
def nodePairP : Program (List (LWord Ls B × LWord Ls B) × WordNode ℕ ℕ) (LWord Ls B × LWord Ls B)
    (prodBitEncoding (listBitEncoding (pwBits Ls B)) wordNodeBits) (pwBits Ls B) :=
  let I := prodBitEncoding (listBitEncoding (pwBits Ls B)) wordNodeBits
  let tab : Program _ _ I (listBitEncoding (pwBits Ls B)) := projectFirst _ _
  let code : Program _ (ℕ × ℕ × ℕ) I _ := wordNodeCodeProgram.comp (projectSecond _ wordNodeBits)
  let tag : Program _ ℕ I NB := (projectFirst NB _).comp code
  let x : Program _ ℕ I NB := (projectFirst NB NB).comp ((projectSecond NB _).comp code)
  let y : Program _ ℕ I NB := (projectSecond NB NB).comp ((projectSecond NB _).comp code)
  let lx (o : Bool) : Program _ (Option (Fin Ls.length)) I (idxBits Ls) :=
    (letterIdxP Ls).comp (x.fanout (constant I BB o))
  let get (i : Program _ ℕ I NB) : Program _ (LWord Ls B × LWord Ls B) I (pwBits Ls B) :=
    (selectFramedListGetD (pwBits Ls B) (wpair Ls B [])).comp (i.fanout tab)
  (ofFiniteDomain _ (pwBits Ls B) (nodeCombine Ls B)).comp
    (((truncNatP 5).comp tag).fanout ((lx false).fanout ((lx true).fanout ((get x).fanout (get y)))))

theorem nodePairP_run (acc : List (LWord Ls B × LWord Ls B)) (nd : WordNode ℕ ℕ) :
    (nodePairP Ls B).run (acc, nd) = nodePair Ls B acc nd := by
  simp only [nodePairP, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    wordNodeCodeProgram_run, constant_run, letterIdxP_run, selectFramedListGetD_run, ofFiniteDomain_run]
  cases nd with
  | empty =>
      simp only [wordNodeCode, truncNatP_run 5 0 (by omega)]
      rfl
  | letter a b =>
      cases b with
      | false =>
          simp only [wordNodeCode, truncNatP_run 5 1 (by omega), nodeCombine, nodePair, wpair]
          rw [spellCode_single, show WordNode.dualWord [(a, false)] = [(a, true)] by rfl, spellCode_single]
          rfl
      | true =>
          simp only [wordNodeCode, truncNatP_run 5 2 (by omega), nodeCombine, nodePair, wpair]
          rw [spellCode_single, show WordNode.dualWord [(a, true)] = [(a, false)] by rfl, spellCode_single]
          rfl
  | cat x y =>
      simp only [wordNodeCode, truncNatP_run 5 3 (by omega), nodeCombine, nodePair, List.getD_eq_getElem?_getD]
      rfl
  | dual x =>
      simp only [wordNodeCode, truncNatP_run 5 4 (by omega), nodeCombine, nodePair, List.getD_eq_getElem?_getD]
      rfl

/-- One node of the pass over a word program, as a program. -/
def nodeStepP : Program (List (LWord Ls B × LWord Ls B) × WordNode ℕ ℕ) (List (LWord Ls B × LWord Ls B))
    (prodBitEncoding (listBitEncoding (pwBits Ls B)) wordNodeBits) (listBitEncoding (pwBits Ls B)) :=
  (appendFramedList (pwBits Ls B)).comp ((projectFirst _ wordNodeBits).fanout
    ((singletonFramedList (pwBits Ls B)).comp (nodePairP Ls B)))

theorem nodeStepP_run (acc : List (LWord Ls B × LWord Ls B)) (nd : WordNode ℕ ℕ) :
    (nodeStepP Ls B).run (acc, nd) = keyNodeStep Ls B acc nd := by
  simp only [nodeStepP, Program.comp_run, Program.fanout_run, projectFirst_run, singletonFramedList_run,
    appendFramedList_run, nodePairP_run, keyNodeStep]

theorem nodeStepP_bound :
    IntermediateStateSizeBound (listBitEncoding (pwBits Ls B)) wordNodeBits (nodeStepP Ls B).run
      (monomialMajorant ((∑ b : LWord Ls B × LWord Ls B, (pwBits Ls B).size b) + 1) 1) := by
  have hrun : (nodeStepP Ls B).run = fun p => p.1 ++ [nodePair Ls B p.1 p.2] := by
    funext p
    obtain ⟨acc, nd⟩ := p
    exact nodeStepP_run Ls B acc nd
  rw [hrun]
  exact appendOne_sizeBound (pwBits Ls B) wordNodeBits (fun p => nodePair Ls B p.1 p.2) _
    (fun a => finiteTypeBitEncoding_size_le_uniform _ a)

/-- **The codes of the words of a word program and of their duals, by one pass.** -/
def wordCodesP : Program WordProgram (List (LWord Ls B × LWord Ls B)) (listBitEncoding wordNodeBits)
    (listBitEncoding (pwBits Ls B)) :=
  (threadedListFold (listBitEncoding (pwBits Ls B)) wordNodeBits (nodeStepP Ls B) _ 1 (nodeStepP_bound Ls B)).comp
    ((constant _ (listBitEncoding (pwBits Ls B)) []).fanout (Program.identity _))

theorem wordCodesP_run (ws : WordProgram) : (wordCodesP Ls B).run ws = wordCodes Ls B ws := by
  simp only [wordCodesP, Program.comp_run, Program.fanout_run, constant_run, Program.identity_run,
    threadedListFold_run, TM2ThreadedListFold.foldWords, wordCodes]
  congr 1
  funext acc nd
  exact nodeStepP_run Ls B acc nd

/-! ## The key -/

variable {n : ℕ} {S : CouponSignature n} (trl : ℕ)

/-- The encoding of the letters of the keys. -/
abbrev rtokBits : BitEncoding (RTok n S.coupons Ls.length B) := finiteTypeBitEncoding (RTok n S.coupons Ls.length B)

/-- The letter of the key of a token from the parts of the token read in finite sets. -/
def tokCombine (p : Option (Fin 10) × (Option (Fin S.coupons) × (Option (Fin n) × (Bool ×
    (((LWord Ls B × LWord Ls B) × Bool) × ((LWord Ls B × LWord Ls B) × Bool)))))) : RTok n S.coupons Ls.length B :=
  let pc (q : (LWord Ls B × LWord Ls B) × Bool) : LWord Ls B := if q.2 then q.1.2 else q.1.1
  match p with
  | (some 0, some k, _, _, _, _) => .occ k
  | (some 1, _, some a, _, _, _) => .read a
  | (some 2, _, _, tr, qs, qu) => .table tr (pc qs) (pc qu)
  | (some 3, _, _, _, qs, _) => .identity (pc qs)
  | (some 4, _, _, _, qs, _) => .cup (pc qs)
  | (some 5, _, _, _, qs, _) => .cap (pc qs)
  | (some 6, _, _, _, _, _) => .selTag
  | (some 7, _, some a, _, _, _) => .letter a
  | (some 8, _, _, _, _, _) => .comp
  | (some 9, _, _, _, _, _) => .tensor
  | _ => .bad

/-- **The letter of the key of a token**, at the codes of the words, as a program. -/
def localTokP : Program (CToken × List (LWord Ls B × LWord Ls B)) (RTok n S.coupons Ls.length B)
    (prodBitEncoding ctokenBits (listBitEncoding (pwBits Ls B))) (rtokBits Ls B (S := S)) :=
  let I := prodBitEncoding ctokenBits (listBitEncoding (pwBits Ls B))
  let tok : Program _ CToken I ctokenBits := projectFirst _ _
  let tab : Program _ _ I (listBitEncoding (pwBits Ls B)) := projectSecond _ _
  let tag : Program _ ℕ I NB := (projectFirst NB _).comp tok
  let a : Program _ ℕ I NB := (projectFirst NB _).comp ((projectSecond NB _).comp tok)
  let sP : Program _ (ℕ × Bool) I (prodBitEncoding NB BB) :=
    (projectFirst _ _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp tok))
  let uP : Program _ (ℕ × Bool) I (prodBitEncoding NB BB) :=
    (projectSecond _ _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp tok))
  let port (q : Program _ (ℕ × Bool) I (prodBitEncoding NB BB)) :
      Program _ ((LWord Ls B × LWord Ls B) × Bool) I (prodBitEncoding (pwBits Ls B) BB) :=
    ((selectFramedListGetD (pwBits Ls B) (wpair Ls B [])).comp (((projectFirst NB BB).comp q).fanout tab)).fanout
      ((projectSecond NB BB).comp q)
  (ofFiniteDomain _ (rtokBits Ls B (S := S)) (tokCombine Ls B (S := S))).comp
    (((truncNatP 10).comp tag).fanout (((truncNatP S.coupons).comp a).fanout (((truncNatP n).comp a).fanout
      ((equal.comp (a.fanout (constant I NB trl))).fanout ((port sP).fanout (port uP))))))

theorem localTokP_run (t : CToken) (P : List (LWord Ls B × LWord Ls B)) :
    (localTokP Ls B trl (S := S)).run (t, P) = localTok (S := S) Ls B trl P t := by
  obtain ⟨tag, a, s, u⟩ := t
  simp only [localTokP, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, constant_run,
    equal_run, selectFramedListGetD_run, ofFiniteDomain_run, truncNatP, truncNatAux_run]
  have hpc : ∀ q : ℕ × Bool, (if q.2 then (P[q.1]?.getD (wpair Ls B [])).2 else (P[q.1]?.getD (wpair Ls B [])).1) =
      portCode Ls B P q := fun q => by simp [portCode, List.getD_eq_getElem?_getD]
  rcases tag with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | tag
  · by_cases ha : a < S.coupons
    · simp [truncNat, tokCombine, localTok, ha]
    · simp [truncNat, tokCombine, localTok, ha]
  · by_cases ha : a < n
    · simp [truncNat, tokCombine, localTok, ha]
    · simp [truncNat, tokCombine, localTok, ha]
  · simp [truncNat, tokCombine, localTok, hpc]
  · simp [truncNat, tokCombine, localTok, hpc]
  · simp [truncNat, tokCombine, localTok, hpc]
  · simp [truncNat, tokCombine, localTok, hpc]
  · simp [truncNat, tokCombine, localTok]
  · by_cases ha : a < n
    · simp [truncNat, tokCombine, localTok, ha]
    · simp [truncNat, tokCombine, localTok, ha]
  · simp [truncNat, tokCombine, localTok]
  · simp [truncNat, tokCombine, localTok]
  · simp [truncNat, tokCombine, localTok, show ¬ tag + 10 < 10 by omega]

/-- The tokens of a compressed expression, read off its encoding. -/
def cTokensP : Program (CExpr S) (List CToken) compressBits (listBitEncoding ctokenBits) :=
  Program.ofEncodedWord (listBitEncoding ctokenBits) (encodeAsBits compressBits) (fun e => e.tokens)
    fun e => by simp [encodeAsBits_run, compressBits_encode]

/-- **The key of a compressed expression at a word program**, as a program. -/
def localKeyP : Program (WordProgram × CExpr S) (List (RTok n S.coupons Ls.length B))
    (prodBitEncoding (listBitEncoding wordNodeBits) compressBits) (listBitEncoding (rtokBits Ls B (S := S))) :=
  (mapFramedList (localTokP Ls B trl (S := S))).comp
    ((attachRetainedToFramedList ctokenBits (listBitEncoding (pwBits Ls B))).comp
      (((cTokensP (S := S)).comp (projectSecond _ _)).fanout ((wordCodesP Ls B).comp (projectFirst _ _))))

theorem localKeyP_run (ws : WordProgram) (c : CExpr S) :
    (localKeyP Ls B trl (S := S)).run (ws, c) = localKey (S := S) Ls B trl ws c := by
  simp only [localKeyP, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    attachRetainedToFramedList_run, mapFramedList_run, wordCodesP_run, localKey, List.map_map]
  refine List.map_congr_left fun t _ => ?_
  simp only [Function.comp_apply, localTokP_run]

end SymPlGH.Paper.Section14Record
