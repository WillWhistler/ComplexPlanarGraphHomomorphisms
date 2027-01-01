module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivDecoCopiesRecord
public import SymPlGH.Paper.Section14RecordPlusEntryPrivDecoTurnsP
public import SymPlGH.Paper.Section14RecordPlusDecoRunFlat

/-!
# The labelled copies of the island entries as programs (Section 14.10, Lemma 14.47; Lemma 14.37)

The copies of a list of words (`copiesFrom`) are the copies of the words one by one, the copy of the word `j` at the
base plus the lengths of the copies before it (`copiesFrom_eq`); a copy is its decorated letters followed by its
concatenations (`copyBlock_eq`). So the copies are a program on a program of the words with their offsets, a program
of the base and a program of the labels (`copiesFromP`, `copiesFromP_run`). The island entries of an expression with
the words copied for them are read off its tokens (`islandCores_tokens`), on the windows of the words when the words
copied fit the windows (`islandCoresP`, `islandCoresP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity
  SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct.CompileProg (PB RB ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run natProgram natProgram_run takeP takeP_run
  lengthProgram lengthProgram_run enumProgram enumProgram_run flatMapWithProgram flatMapWithProgram_run natMulProgram natMulProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (appP appP_run singleProgram singleProgram_run consP consP_run addP addP_run subP
  subP_run isNatProgram isNatProgram_run)

/-! ## Closed forms -/

/-- **The copies of a list of words, one by one**: the copy of the word `j` at the base plus the lengths of the copies
before it. -/
theorem copiesFrom_eq (lab : ℕ → ℕ → ℕ × ℕ) : ∀ (b : ℕ) (cs : List (ℕ × Word)),
    copiesFrom lab b cs = (cs.mapIdx fun j cw =>
      copyBlock (lab cw.1) (b + ((cs.take j).map fun cw' => copyLen cw'.2.length).sum) cw.2).flatten
  | _, [] => rfl
  | b, (off, W) :: rest => by
      rw [copiesFrom, copiesFrom_eq lab (b + copyLen W.length) rest, List.mapIdx_cons, List.flatten_cons]
      simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero]
      congr 2
      apply List.ext_getElem (by simp)
      intro j h1 h2
      simp only [List.getElem_mapIdx, List.take_succ_cons, List.map_cons, List.sum_cons, Nat.add_assoc]

theorem map_range_two_mul {α : Type} (f : ℕ → α) : ∀ n : ℕ,
    (List.range (2 * n)).map f = (List.range n).flatMap fun k => [f (2 * k), f (2 * k + 1)]
  | 0 => rfl
  | n + 1 => by
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, List.range_succ, List.range_succ, List.map_append,
        List.map_append, map_range_two_mul f n, List.range_succ, List.flatMap_append]
      simp

theorem mapIdx_pair_eq_getD {α : Type} (d : α) (l : List α) :
    (l.mapIdx fun k a => (k, a)) = (List.range l.length).map fun k => (k, l.getD k d) := by
  apply List.ext_getElem (by simp)
  intro j h1 h2
  have hj : j < l.length := by simpa using h1
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

/-- The decorated letters of a copy: every letter with its label, then its decoration. -/
def copyLetters (lab : ℕ → ℕ × ℕ) (b : ℕ) (W : Word) : DecoProgram :=
  (W.mapIdx fun k a => (k, a)).flatMap fun p => [.letter (p.2, lab p.1), .deco (b + 2 * p.1 + 1) (b + 2 * p.1)]

/-- The concatenations of a copy. -/
def copyCats (b : ℕ) (W : Word) : DecoProgram :=
  ((List.range W.length).take (W.length - 1)).map fun k =>
    .cat (if k = 0 then b + 1 else b + 2 * W.length + k - 1) (b + 2 * k + 3)

/-- **A copy is its decorated letters followed by its concatenations**, the empty word for no letter. -/
theorem copyBlock_eq (lab : ℕ → ℕ × ℕ) (b : ℕ) (W : Word) :
    copyBlock lab b W = if W.length = 0 then [.empty] else copyLetters lab b W ++ copyCats b W := by
  unfold copyBlock copyLetters copyCats
  split_ifs with h
  · rfl
  · congr 1
    · rw [map_range_two_mul, mapIdx_pair_eq_getD (0, false), List.flatMap_map]
      apply List.flatMap_congr
      intro k _
      simp only [Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_cancel_left k (show 0 < 2 by omega),
        show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1) / 2 = k by omega, one_ne_zero]
      congr 2
    · rw [List.take_range, Nat.min_eq_left (by omega)]

theorem copyBlock_congr {lab lab' : ℕ → ℕ × ℕ} (b : ℕ) (W : Word) (h : ∀ k < W.length, lab k = lab' k) :
    copyBlock lab b W = copyBlock lab' b W := by
  unfold copyBlock
  split_ifs with hW
  · rfl
  · congr 1
    apply List.map_congr_left
    intro a ha
    split_ifs with ha2
    · rw [h _ (by simp at ha; omega)]
    · rfl

/-! ## The copies as a program -/

section Prog

variable {I : Type} {eI : BitEncoding I}

/-- The encoding of a word with its offset. -/
abbrev CwB : BitEncoding (ℕ × Word) := prodBitEncoding NB RB

/-- The encoding of a list of words with their offsets. -/
abbrev CsB : BitEncoding (List (ℕ × Word)) := listBitEncoding CwB

/-- The context of a copy: the position of the word, the word with its offset, and the input. -/
abbrev CopyIn (I : Type) : Type := (ℕ × (ℕ × Word)) × I

/-- The encoding of the context of a copy. -/
abbrev CopyInB (eI : BitEncoding I) : BitEncoding (CopyIn I) := prodBitEncoding (prodBitEncoding NB CwB) eI

/-- The number of nodes of a copy of `n` letters (`copyLen`), as a program. -/
def copyLenP {J : Type} {eJ : BitEncoding J} (n : Program J ℕ eJ NB) : Program J ℕ eJ NB :=
  ifProgram (isNatProgram n 0) (natProgram 1) (subP (natMulProgram (natProgram 3) n) (natProgram 1))

@[simp] theorem copyLenP_run {J : Type} {eJ : BitEncoding J} (n : Program J ℕ eJ NB) (j : J) :
    (copyLenP n).run j = copyLen (n.run j) := by
  simp only [copyLenP, ifProgram_run, isNatProgram_run, natProgram_run, subP_run, natMulProgram_run, copyLen]
  by_cases h : n.run j = 0 <;> simp [h]

variable (csP : Program I (List (ℕ × Word)) eI CsB) (bP : Program I ℕ eI NB)
  (labP : Program ((ℕ × ℕ) × I) (ℕ × ℕ) (prodBitEncoding (prodBitEncoding NB NB) eI) LabB)

/-- The word of the context of a copy. -/
abbrev bW : Program (CopyIn I) Word (CopyInB eI) RB := (projectSecond NB RB).comp ((projectSecond NB CwB).comp (entProgram _))

/-- The offset of the context of a copy. -/
abbrev bOff : Program (CopyIn I) ℕ (CopyInB eI) NB := (projectFirst NB RB).comp ((projectSecond NB CwB).comp (entProgram _))

/-- The position of the context of a copy. -/
abbrev bPos : Program (CopyIn I) ℕ (CopyInB eI) NB := (projectFirst NB CwB).comp (entProgram _)

/-- **The address of a copy**: the base plus the lengths of the copies before it. -/
def copyAddrP : Program (CopyIn I) ℕ (CopyInB eI) NB :=
  addP (inProgram bP) (naturalListSum.comp (mapWithProgram (takeP bPos (inProgram csP))
    (copyLenP (lengthProgram ((projectSecond NB RB).comp (entProgram CwB))))))

theorem copyAddrP_run (x : CopyIn I) :
    (copyAddrP csP bP).run x = bP.run x.2 + (((csP.run x.2).take x.1.1).map fun cw => copyLen cw.2.length).sum := by
  obtain ⟨⟨j, off, W⟩, i⟩ := x
  simp [copyAddrP, naturalListSum_run, List.map_take]

/-- **The decorated letters of a copy**, as a program. -/
def copyLettersP : Program (CopyIn I) DecoProgram (CopyInB eI) decoProgramBits :=
  let ctx : Program ((ℕ × Letter) × CopyIn I) (CopyIn I) (prodBitEncoding (prodBitEncoding NB PB) (CopyInB eI)) (CopyInB eI) :=
    projectSecond _ _
  let k : Program ((ℕ × Letter) × CopyIn I) ℕ _ NB := (projectFirst NB PB).comp (entProgram _)
  let a : Program ((ℕ × Letter) × CopyIn I) Letter _ PB := (projectSecond NB PB).comp (entProgram _)
  let base := (copyAddrP csP bP).comp ctx
  let lab := labP.comp ((((bOff (eI := eI)).comp ctx).fanout k).fanout ((projectSecond _ eI).comp ctx))
  flatMapWithProgram (enumProgram bW) (appP (singleProgram (letterNP a lab))
    (singleProgram (decoNP (addP base (addP (addP k k) (natProgram 1))) (addP base (addP k k)))))

theorem copyLettersP_run (x : CopyIn I) :
    (copyLettersP csP bP labP).run x =
      copyLetters (fun k => labP.run ((x.1.2.1, k), x.2)) ((copyAddrP csP bP).run x) x.1.2.2 := by
  obtain ⟨⟨j, off, W⟩, i⟩ := x
  simp only [copyLettersP, copyLetters, flatMapWithProgram_run, enumProgram_run]
  apply List.flatMap_congr
  intro p _
  simp [Program.fanout_run, two_mul, Nat.add_assoc]

/-- **The concatenations of a copy**, as a program. -/
def copyCatsP : Program (CopyIn I) DecoProgram (CopyInB eI) decoProgramBits :=
  let ctx : Program (ℕ × CopyIn I) (CopyIn I) (prodBitEncoding NB (CopyInB eI)) (CopyInB eI) := projectSecond _ _
  let k : Program (ℕ × CopyIn I) ℕ _ NB := entProgram _
  let base := (copyAddrP csP bP).comp ctx
  let n := (lengthProgram (bW (eI := eI))).comp ctx
  mapWithProgram (takeP (subP (lengthProgram bW) (natProgram 1)) (positionsP bW))
    (catNP (ifProgram (isNatProgram k 0) (addP base (natProgram 1)) (subP (addP (addP base (addP n n)) k) (natProgram 1)))
      (addP base (addP (addP k k) (natProgram 3))))

theorem copyCatsP_run (x : CopyIn I) :
    (copyCatsP csP bP).run x = copyCats ((copyAddrP csP bP).run x) x.1.2.2 := by
  obtain ⟨⟨j, off, W⟩, i⟩ := x
  simp only [copyCatsP, copyCats, mapWithProgram_run, takeP_run, positionsP_run, subP_run, lengthProgram_run, natProgram_run]
  apply List.map_congr_left
  intro k _
  simp only [catNP_run, ifProgram_run, isNatProgram_run, entProgram_run, addP_run, subP_run, natProgram_run, Program.comp_run,
    projectSecond_run, lengthProgram_run]
  by_cases hk : k = 0 <;> simp [hk, two_mul] <;> omega

/-- **A copy**, as a program in the context of the word. -/
def copyBlockProgram : Program (CopyIn I) DecoProgram (CopyInB eI) decoProgramBits :=
  ifProgram (isNatProgram (lengthProgram bW) 0) (singleProgram emptyNP) (appP (copyLettersP csP bP labP) (copyCatsP csP bP))

theorem copyBlockProgram_run (x : CopyIn I) :
    (copyBlockProgram csP bP labP).run x =
      copyBlock (fun k => labP.run ((x.1.2.1, k), x.2)) ((copyAddrP csP bP).run x) x.1.2.2 := by
  rw [copyBlock_eq, copyBlockProgram, ifProgram_run, isNatProgram_run, lengthProgram_run]
  obtain ⟨⟨j, off, W⟩, i⟩ := x
  by_cases h : W.length = 0
  · simp [h]
  · have h' : ((bW (eI := eI)).run ((j, off, W), i)).length = W.length := rfl
    rw [h', appP_run, copyLettersP_run, copyCatsP_run]
    simp [h]

/-- **The copies of a list of words**, as a program. -/
def copiesFromP : Program I DecoProgram eI decoProgramBits :=
  flatMapWithProgram (enumProgram csP) (copyBlockProgram csP bP labP)

/-- **The program prints the copies**, when its parts print the words with their offsets, the base and the labels of
the letters of the words. -/
theorem copiesFromP_run (i : I) (lab : ℕ → ℕ → ℕ × ℕ)
    (hlab : ∀ cw ∈ csP.run i, ∀ k < cw.2.length, labP.run ((cw.1, k), i) = lab cw.1 k) :
    (copiesFromP csP bP labP).run i = copiesFrom lab (bP.run i) (csP.run i) := by
  rw [copiesFrom_eq, copiesFromP, flatMapWithProgram_run, enumProgram_run, List.flatMap_def]
  congr 1
  apply List.ext_getElem (by simp)
  intro j h1 h2
  have hj : j < (csP.run i).length := by simpa using h1
  simp only [List.getElem_map, List.getElem_mapIdx]
  rw [copyBlockProgram_run, copyAddrP_run]
  exact copyBlock_congr _ _ fun k hk => hlab _ (List.getElem_mem hj) k hk

end Prog

/-! ## The island entries from the tokens -/

section Cores

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R₀ : RecordDatum L} (ws : WordProgram) (trL : ℕ)
  (slL dlL : ℕ → Bool)

/-- **The word copied for the word node of a token** (`islWord`). -/
def islWordT (t : CToken) : Option Word :=
  if t.1 = 2 then
    (if t.2.1 = trL then none else if slL t.2.1 = true then none
      else if dlL t.2.1 = true then some (portWordAt ws t.2.2.2) else none)
  else none

theorem islWordT_nodeTok {c : CExpr R₀.signature} {e : ℕ × ℕ × CExpr R₀.signature} (he : e ∈ wordNodesFrom c 0 0) :
    islWordT ws trL slL dlL (nodeTok e.2.2) = islWord ws trL slL dlL e.2.2 := by
  rcases isWord_of_mem_wordNodes c 0 0 e he with ⟨l, s, t, hJ⟩ | ⟨q, hJ⟩ | ⟨q, hJ⟩ | ⟨q, hJ⟩ <;>
    rw [hJ] <;> simp [islWordT, islWord, nodeTok, CExpr.tokens]

/-- **The island entries of an expression from its tokens.** -/
theorem islandCores_tokens (c : CExpr R₀.signature) :
    islandCores ws trL slL dlL c =
      (wordToksFrom c.tokens 0 0).filterMap fun e => (islWordT ws trL slL dlL e.2.2).map fun W => (e.1, W) := by
  rw [wordToksFrom_tokens, List.filterMap_map, islandCores]
  apply List.filterMap_congr rfl
  intro e he
  simp only [Function.comp_apply]
  rw [islWordT_nodeTok ws trL slL dlL he]

variable (b : ℕ)

/-- **The word copied for the word node of a token, on the windows.** -/
def islWordTW (t : CToken) : Option Word :=
  if t.1 = 2 then
    (if t.2.1 = trL then none else if slL t.2.1 = true then none
      else if dlL t.2.1 = true then some (pwWin ws b t.2.2.2) else none)
  else none

theorem islWordTW_eq (t : CToken)
    (h : t.1 = 2 → t.2.1 ≠ trL → slL t.2.1 = false → dlL t.2.1 = true → (ws.word t.2.2.2.1).length ≤ b) :
    islWordTW ws trL slL dlL b t = islWordT ws trL slL dlL t := by
  unfold islWordTW islWordT
  by_cases h2 : t.1 = 2
  · simp only [h2, ↓reduceIte]
    by_cases hl : t.2.1 = trL
    · simp [hl]
    · by_cases hs : slL t.2.1 = true
      · simp [hl, hs]
      · by_cases hd : dlL t.2.1 = true
        · simp [hl, hs, hd, pwWin_eq ws b (h h2 hl (by simpa using hs) hd)]
        · simp [hl, hs, hd]
  · simp [h2]

end Cores

section CoresProg

open SymPlGH.Evaluation.Odd.Record.EvenProg (selWordBits)

variable {I : Type} {eI : BitEncoding I} (wsP : Program I WordProgram eI (listBitEncoding wordNodeBits))
  (trL : ℕ) (slLP dlLP : Program ℕ Bool NB BB) (b : ℕ) (tokP : Program I (List CToken) eI (listBitEncoding ctokenBits))

/-- A map of a list to lists of at most one entry, concatenated, is a filter map. -/
theorem flatMap_eq_filterMap_mem {α β : Type} {f : α → List β} {g : α → Option β} :
    ∀ l : List α, (∀ a ∈ l, f a = (g a).toList) → l.flatMap f = l.filterMap g
  | [], _ => rfl
  | a :: l, h => by
      rw [List.flatMap_cons, List.filterMap_cons, h a (by simp), flatMap_eq_filterMap_mem l fun x hx => h x (by simp [hx])]
      cases g a <;> rfl

/-- **The island entries of an expression with the words copied for them**, as a program from its tokens, on the
windows. -/
def islandCoresP : Program I (List (ℕ × Word)) eI CsB :=
  let t := exTok (eI := eI)
  let off : Program (EX I) ℕ (EXB eI) NB := (projectFirst NB _).comp (entProgram wTB)
  let tq : Program (EX I) (ℕ × Bool) (EXB eI) PB :=
    (projectSecond PB PB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp t))
  let lab : Program (EX I) ℕ (EXB eI) NB := (projectFirst NB _).comp ((projectSecond NB _).comp t)
  let w := pwWinP wsP b tq
  flatMapWithProgram (wordToksP tokP)
    (ifProgram (isNatProgram (tagP t) 2)
      (ifProgram (isNatProgram lab trL) (constant _ CsB [])
        (ifProgram (slLP.comp lab) (constant _ CsB [])
          (ifProgram (dlLP.comp lab) (singleProgram (off.fanout w)) (constant _ CsB []))))
      (constant _ CsB []))

/-- **The program prints the leaf entries of an expression with the words copied for them**, when the targets of its
leaves off the transports fit the windows. -/
theorem islandCoresP_run {L : PlanarCounting.Statement.ExactFieldPresentation} {R₀ : RecordDatum L}
    (c : CExpr R₀.signature) (i : I) (hc : tokP.run i = c.tokens)
    (hwin : ∀ e ∈ wordNodesFrom c 0 0, ∀ l s t, e.2.2 = .table l s t → l ≠ trL →
      slLP.run l = false → dlLP.run l = true → ((wsP.run i).word t.1).length ≤ b) :
    (islandCoresP wsP trL slLP dlLP b tokP).run i = islandCores (wsP.run i) trL slLP.run dlLP.run c := by
  rw [islandCores_tokens, islandCoresP, flatMapWithProgram_run, wordToksP_run, hc, wordToksFrom_tokens, List.flatMap_map,
    List.filterMap_map]
  apply flatMap_eq_filterMap_mem
  intro e he
  simp only [Function.comp_apply]
  have hw := islWordTW_eq (wsP.run i) trL slLP.run dlLP.run b (nodeTok e.2.2) (by
    intro h2 hl hs hd
    rcases isWord_of_mem_wordNodes c 0 0 e he with ⟨l, s, t, hJ⟩ | ⟨q, hJ⟩ | ⟨q, hJ⟩ | ⟨q, hJ⟩ <;>
      rw [hJ] at h2 hl hs hd ⊢ <;> simp [nodeTok, CExpr.tokens] at h2 hl hs hd ⊢
    exact hwin e he l s t hJ hl hs hd)
  rw [← hw]
  generalize nodeTok e.2.2 = tk
  obtain ⟨tg, l, s, t⟩ := tk
  have hpw := pwWinP_run wsP b ((projectSecond PB PB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp
    (exTok (eI := eI))))) ((e.1, e.2.1, (tg, l, s, t)), i)
  unfold islWordTW
  simp only [ifProgram_run, isNatProgram_run, Program.comp_run, projectFirst_run, projectSecond_run, entProgram_run, exTok, tagP]
  by_cases h2 : tg = 2
  · subst h2
    by_cases hl : l = trL
    · simp [hl, constant_run]
    · by_cases hs : slLP.run l = true
      · simp [hl, hs, constant_run]
      · by_cases hd : dlLP.run l = true
        · simp only [hl, hs, hd, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true, singleProgram_run,
            Program.fanout_run, Program.comp_run, projectFirst_run, entProgram_run]
          rw [hpw]
          rfl
        · simp [hl, hs, hd, constant_run]
  · simp [h2, constant_run]

end CoresProg

end SymPlGH.Paper.Section14Record
