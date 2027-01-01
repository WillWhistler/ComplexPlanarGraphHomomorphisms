module

public import SymPlGH.Paper.Section14RecordPlusEntryValuesBendData
public import SymPlGH.Paper.Section14RecordPlusDecoProgramLinFold
public import SymPlGH.Paper.Section14RecordPlusDecoRunFlat
public import SymPlGH.Even.Direct.Core.CoreCross
public import SymPlGH.Even.Direct.Core.CoreWordLens

/-!
# A decorated letter of a node of a decorated word program as a program (Section 14.10, Lemma 14.47)

The decorated letter `j` of the word of a node `a` of a decorated word program (`decoLetterAt`) is found by a walk
down the program from `a` (`decoAt`, `decoAt_eq`), knowing the lengths of the words of the nodes: at a concatenation
into the arm holding the place, at a dual to the mirrored place, at a decoration to the decorated node, until a letter.
The walk keeps the parity of the duals and the decorations passed (`applyWrap`), so it is a fold with one round per
node (`decoStep`, `foldl_decoStep`) whose rounds grow the state by at most the bits of the program and the lengths
(`decoStepP_size`); so the decorated letter is a program that never expands a word (`decoLetterP`,
`decoLetterP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity
  SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB BB PB ifProgram ifProgram_run andP andP_run dCB decoCodeProgram decoCodeProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run mapWithProgram mapWithProgram_run inProgram inProgram_run entProgram entProgram_run enumProgram enumProgram_run
  wordLens wordLensProgram wordLensProgram_run word_length nodeOfCodeProgram)
open SymPlGH.Record.Direct.CompileProg (CodeB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run isNatProgram isNatProgram_run ltP ltP_run subP subP_run notP notP_run
  appP appP_run singleProgram singleProgram_run)

/-! ## The walk -/

section Walk

variable (P : DecoProgram) (lens : List ℕ)

/-- **The decorated letter `j` of the word of the node `a`** of a decorated word program (the default letter off
the word). -/
def decoLetterAt (a j : ℕ) : DecoLetter := (P.word a).getD j portDflt

/-- **The walk down a decorated word program** to the letter `j` of the node `a`, with the lengths `lens` of the
words of the nodes and the fuel `f`. -/
def decoAt : ℕ → ℕ → ℕ → DecoLetter
  | 0, _, _ => portDflt
  | f + 1, a, j =>
      match P.node a with
      | .empty => portDflt
      | .letter p => if j = 0 then (p.1, p.2, []) else portDflt
      | .cat l r =>
          if j < (if l < a then lens.getD l 0 else 0) then decoAt f l j
          else if r < a then decoAt f r (j - if l < a then lens.getD l 0 else 0) else portDflt
      | .dual i => if i < a ∧ j < lens.getD i 0 then DecoLetter.dual (decoAt f i (lens.getD i 0 - 1 - j)) else portDflt
      | .deco h i => if i < a ∧ j < lens.getD i 0 then DecoLetter.decorate h (decoAt f i j) else portDflt

theorem getD_append_portDflt (u v : DecoWord) (j : ℕ) :
    (u ++ v).getD j portDflt = if j < u.length then u.getD j portDflt else v.getD (j - u.length) portDflt := by
  split_ifs with h
  · exact List.getD_append _ _ _ _ h
  · exact List.getD_append_right _ _ _ _ (by omega)

/-- **The walk finds the decorated letter**, with fuel above the node and the lengths of the words. -/
theorem decoAt_eq (hl : ∀ i, lens.getD i 0 = (P.word i).length) :
    ∀ (f a j : ℕ), a < f → decoAt P lens f a j = decoLetterAt P a j
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | f + 1, a, j, h => by
      unfold decoLetterAt
      rw [DecoProgram.word_eq_node P a]
      unfold decoAt
      cases hn : P.node a with
      | empty => simp [DecoNode.read]
      | letter p => cases j <;> simp [DecoNode.read]
      | cat l r =>
          simp only [DecoNode.read]
          rw [getD_append_portDflt]
          by_cases hla : l < a
          · simp only [hla, if_true, hl l]
            split_ifs with hj hr
            · exact decoAt_eq hl f l j (by omega)
            · exact decoAt_eq hl f r _ (by omega)
            · simp
          · simp only [hla, if_false, List.length_nil, Nat.not_lt_zero, Nat.sub_zero]
            split_ifs with hr
            · exact decoAt_eq hl f r _ (by omega)
            · simp
      | dual i =>
          simp only [DecoNode.read]
          by_cases hia : i < a
          · simp only [hia, true_and, if_true, hl i]
            split_ifs with hj
            · rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, List.getElem_reverse,
                decoAt_eq hl f i _ (by omega)]
              unfold decoLetterAt
              rw [List.getD_eq_getElem _ _ (by omega)]
            · rw [List.getD_eq_default _ _ (by simpa using hj)]
          · simp [hia]
      | deco g i =>
          simp only [DecoNode.read]
          by_cases hia : i < a
          · simp only [hia, true_and, if_true, hl i]
            split_ifs with hj
            · rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, decoAt_eq hl f i _ (by omega)]
              unfold decoLetterAt
              rw [List.getD_eq_getElem _ _ hj]
            · rw [List.getD_eq_default _ _ (by simpa using hj)]
          · simp [hia]

end Walk

/-! ## The walk as a fold -/

section Fold

variable (P : DecoProgram) (lens : List ℕ)

/-- **A decorated letter under duals of parity `fl` and the decorations `ds`**, the outermost first. -/
def applyWrap (fl : Bool) (ds : List ℕ) (t : DecoLetter) : DecoLetter := ((t.1.1, xor t.1.2 fl), t.2.1, ds ++ t.2.2)

theorem applyWrap_dual (fl : Bool) (ds : List ℕ) (t : DecoLetter) :
    applyWrap fl ds (DecoLetter.dual t) = applyWrap (!fl) ds t := by
  obtain ⟨⟨x, o⟩, l, e⟩ := t
  cases o <;> cases fl <;> rfl

theorem applyWrap_decorate (fl : Bool) (ds : List ℕ) (h : ℕ) (t : DecoLetter) :
    applyWrap fl ds (DecoLetter.decorate h t) = applyWrap fl (ds ++ [h]) t := by
  simp [applyWrap, DecoLetter.decorate]

/-- The state of the walk: the node and the place, the parity of the duals and the decorations passed, and the letter
found (without its wrapping). -/
abbrev DLS := ((ℕ × ℕ) × (Bool × List ℕ)) × Option (Letter × (ℕ × ℕ))

/-- The default labelled letter. -/
abbrev dfltLL : Letter × (ℕ × ℕ) := ((0, false), (0, 0))

/-- **One round of the walk.** -/
def decoStep (s : DLS) : DLS :=
  match s with
  | (_, some _) => s
  | (((a, j), (fl, ds)), none) =>
      match P.node a with
      | .empty => (((a, j), (fl, ds)), some dfltLL)
      | .letter p => (((a, j), (fl, ds)), some (if j = 0 then p else dfltLL))
      | .cat l r =>
          if j < (if l < a then lens.getD l 0 else 0) then (((l, j), (fl, ds)), none)
          else if r < a then (((r, j - if l < a then lens.getD l 0 else 0), (fl, ds)), none)
          else (((a, j), (fl, ds)), some dfltLL)
      | .dual i =>
          if i < a ∧ j < lens.getD i 0 then (((i, lens.getD i 0 - 1 - j), (!fl, ds)), none)
          else (((a, j), (fl, ds)), some dfltLL)
      | .deco h i =>
          if i < a ∧ j < lens.getD i 0 then (((i, j), (fl, ds ++ [h])), none) else (((a, j), (fl, ds)), some dfltLL)

/-- The decorated letter of a state. -/
def decoFinish (s : DLS) : DecoLetter :=
  applyWrap s.1.2.1 s.1.2.2 (((s.2.getD dfltLL).1, (s.2.getD dfltLL).2, []) : DecoLetter)

theorem foldl_decoStep_done {β : Type} : ∀ (xs : List β) (s : DLS), s.2.isSome →
    xs.foldl (fun s _ => decoStep P lens s) s = s
  | [], _, _ => rfl
  | x :: xs, s, h => by
      obtain ⟨st, _ | t⟩ := s
      · simp at h
      · exact foldl_decoStep_done xs _ h

/-- **The fold runs the walk**: with one round per entry of the fuel list, the letter of the final state, under the
parity and the decorations of the start, is the letter found by the walk. -/
theorem foldl_decoStep {β : Type} : ∀ (xs : List β) (a j : ℕ) (fl : Bool) (ds : List ℕ),
    decoFinish (xs.foldl (fun s _ => decoStep P lens s) (((a, j), (fl, ds)), none)) =
      applyWrap fl ds (decoAt P lens xs.length a j)
  | [], a, j, fl, ds => by simp [decoFinish, decoAt, applyWrap, portDflt]
  | x :: xs, a, j, fl, ds => by
      rw [List.foldl_cons, List.length_cons]
      unfold decoAt
      have hd : ∀ t, decoFinish (xs.foldl (fun s _ => decoStep P lens s) (((a, j), (fl, ds)), some t)) =
          applyWrap fl ds (t.1, t.2, []) := fun t => by
        rw [foldl_decoStep_done P lens xs _ rfl]; rfl
      rw [decoStep]
      cases P.node a with
      | empty => rw [hd]; rfl
      | letter p =>
          rw [hd]
          split_ifs <;> rfl
      | cat l r =>
          dsimp only
          split_ifs <;> first | exact foldl_decoStep xs _ _ fl ds | (rw [hd]; rfl) | omega
      | dual i =>
          dsimp only
          split_ifs
          · rw [foldl_decoStep xs i _ (!fl) ds, applyWrap_dual]
          · rw [hd]; rfl
      | deco h i =>
          dsimp only
          split_ifs
          · rw [foldl_decoStep xs i j fl (ds ++ [h]), applyWrap_decorate]
          · rw [hd]; rfl

end Fold

/-! ## The program -/

section Prog

/-- The encoding of a labelled letter. -/
abbrev LLB : BitEncoding (Letter × (ℕ × ℕ)) := prodBitEncoding PB (prodBitEncoding NB NB)

/-- The encoding of the state of the walk. -/
abbrev DLSB : BitEncoding DLS :=
  prodBitEncoding (prodBitEncoding (prodBitEncoding NB NB) (prodBitEncoding BB (listBitEncoding NB)))
    (optionBitEncoding LLB)

/-- The encoding of the context of the walk: the program and the lengths of the words of its nodes. -/
abbrev dCtxB : BitEncoding (DecoProgram × List ℕ) := prodBitEncoding decoProgramBits (listBitEncoding NB)

/-- **One round of the walk**, as a program on the state and the context. -/
def decoStepP : Program (DLS × (DecoProgram × List ℕ)) DLS (prodBitEncoding DLSB dCtxB) DLSB :=
  let st : Program (DLS × (DecoProgram × List ℕ)) DLS _ DLSB := projectFirst _ _
  let ctx : Program (DLS × (DecoProgram × List ℕ)) (DecoProgram × List ℕ) _ dCtxB := projectSecond _ _
  let a := (projectFirst NB NB).comp ((projectFirst _ _).comp ((projectFirst _ _).comp st))
  let j := (projectSecond NB NB).comp ((projectFirst _ _).comp ((projectFirst _ _).comp st))
  let fl := (projectFirst BB _).comp ((projectSecond _ _).comp ((projectFirst _ _).comp st))
  let ds := (projectSecond BB _).comp ((projectSecond _ _).comp ((projectFirst _ _).comp st))
  let res := (projectSecond _ (optionBitEncoding LLB)).comp st
  let P := (projectFirst decoProgramBits _).comp ctx
  let lens := (projectSecond decoProgramBits _).comp ctx
  let code := decoCodeProgram.comp (getDP a P .empty)
  let t := (projectFirst NB _).comp code
  let x := (projectFirst NB _).comp ((projectSecond NB _).comp code)
  let y := (projectFirst NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp code))
  let z := (projectFirst NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp
    code)))
  let o := (projectSecond NB BB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp
    code)))
  let len (i : Program (DLS × (DecoProgram × List ℕ)) ℕ _ NB) := getDP i lens 0
  let mk (a' j' : Program (DLS × (DecoProgram × List ℕ)) ℕ _ NB) (fl' : Program (DLS × (DecoProgram × List ℕ)) Bool _ BB)
      (ds' : Program (DLS × (DecoProgram × List ℕ)) (List ℕ) _ (listBitEncoding NB))
      (res' : Program (DLS × (DecoProgram × List ℕ)) (Option (Letter × (ℕ × ℕ))) _ (optionBitEncoding LLB)) :
      Program (DLS × (DecoProgram × List ℕ)) DLS _ DLSB :=
    ((a'.fanout j').fanout (fl'.fanout ds')).fanout res'
  let noneP : Program (DLS × (DecoProgram × List ℕ)) (Option (Letter × (ℕ × ℕ))) _ (optionBitEncoding LLB) :=
    constant _ _ none
  let someD : Program (DLS × (DecoProgram × List ℕ)) (Option (Letter × (ℕ × ℕ))) _ (optionBitEncoding LLB) :=
    constant _ _ (some dfltLL)
  let stop := mk a j fl ds someD
  let L := ifProgram (ltP x a) (len x) (natProgram 0)
  let catB := ifProgram (ltP j L) (mk x j fl ds noneP) (ifProgram (ltP y a) (mk y (subP j L) fl ds noneP) stop)
  let dualB := ifProgram (andP (ltP x a) (ltP j (len x))) (mk x (subP (subP (len x) (natProgram 1)) j) (notP fl) ds noneP) stop
  let decoB := ifProgram (andP (ltP y a) (ltP j (len y))) (mk y j fl (appP ds (singleProgram x)) noneP) stop
  let letB := mk a j fl ds ((optionSome LLB).comp (ifProgram (isNatProgram j 0) ((x.fanout o).fanout (y.fanout z))
    (constant _ LLB dfltLL)))
  ifProgram ((optionIsSome LLB).comp res) st
    (ifProgram (isNatProgram t 0) stop (ifProgram (isNatProgram t 1) letB (ifProgram (isNatProgram t 2) catB (ifProgram (isNatProgram t 3) dualB
      (ifProgram (isNatProgram t 4) decoB stop)))))

theorem decoStepP_run (s : DLS) (P : DecoProgram) (lens : List ℕ) :
    decoStepP.run (s, (P, lens)) = decoStep P lens s := by
  obtain ⟨⟨⟨a, j⟩, ⟨fl, ds⟩⟩, res⟩ := s
  cases res with
  | some v => simp [decoStepP, decoStep, optionIsSome_run]
  | none =>
      simp only [decoStepP, decoStep, ifProgram_run, Program.comp_run, optionIsSome_run, projectFirst_run,
        projectSecond_run, getDP_run, decoCodeProgram_run, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
        DecoProgram.node, isNatProgram_run, Program.fanout_run, constant_run, ltP_run, andP_run, subP_run, notP_run,
        appP_run, singleProgram_run, natProgram_run, optionSome_run]
      cases P.getD a DecoNode.empty with
      | empty => simp [decoNodeCode, constant_run]
      | letter p =>
          dsimp only
          obtain ⟨⟨x, o⟩, y, z⟩ := p
          by_cases hj : j = 0 <;> simp [decoNodeCode, constant_run, optionSome_run, hj]
      | cat l r =>
          simp only [decoNodeCode, isNatProgram_run, ltP_run, natProgram_run, subP_run, constant_run, Program.fanout_run]
          by_cases hl : l < a <;> by_cases hr : r < a <;> simp [hl, hr, getDP_run, constant_run] <;> split_ifs <;> simp
      | dual i =>
          simp only [decoNodeCode]
          by_cases hi : i < a <;> by_cases hj : j < lens.getD i 0 <;>
            simp [hi, hj, andP_run, ltP_run, constant_run, notP_run, subP_run, natProgram_run] <;> omega
      | deco h i =>
          simp only [decoNodeCode]
          by_cases hi : i < a <;> by_cases hj : j < lens.getD i 0 <;>
            simp [hi, hj, andP_run, ltP_run, constant_run, appP_run, singleProgram_run]

theorem getD_size_le {α : Type} (e : BitEncoding α) (l : List α) (i : ℕ) (d : α) :
    e.size (l.getD i d) ≤ (listBitEncoding e).size l + e.size d := by
  induction l generalizing i with
  | nil => simp
  | cons x l ih =>
      rw [listBitEncoding_size_cons']
      cases i with
      | zero => simp; omega
      | succ i => have := ih i; simp only [List.getD_cons_succ]; omega

/-- **A round of the walk grows the state by at most the bits of the context.** -/
theorem decoStep_size (s : DLS) (P : DecoProgram) (lens : List ℕ) :
    DLSB.size (decoStep P lens s) ≤ DLSB.size s + 8 * dCtxB.size (P, lens) + 100 := by
  obtain ⟨⟨⟨a, j⟩, ⟨fl, ds⟩⟩, res⟩ := s
  have hctx : dCtxB.size (P, lens) = 2 * (listBitEncoding decoNodeBits).size P + 1 +
      (listBitEncoding NB).size lens := prodBitEncoding_size _ _ _
  rw [hctx]
  cases res with
  | some v => simp only [decoStep]; omega
  | none =>
      have hnode := getD_size_le decoNodeBits P a .empty
      have he : decoNodeBits.size DecoNode.empty = 5 := by
        show decoCodeBits.size (0, 0, 0, 0, false) = 5
        simp [natBitEncoding_size_eq_natSize, boolBitEncoding_size]
      have hn : P.getD a .empty = P.node a := rfl
      rw [hn, he] at hnode
      have hd : LLB.size dfltLL = 6 := by simp [natBitEncoding_size_eq_natSize, boolBitEncoding_size]
      simp only [decoStep]
      cases hP : P.node a with
      | empty =>
          dsimp only
          rw [hP] at hnode
          simp only [DLSB, prodBitEncoding_size, optionBitEncoding_size_some, optionBitEncoding_size_none] at hd ⊢
          (try simp only [natBitEncoding_size_eq_natSize] at *)
          omega
      | letter p =>
          obtain ⟨⟨x, o⟩, y, z⟩ := p
          rw [hP] at hnode
          have hc : decoNodeBits.size (DecoNode.letter ((x, o), y, z)) =
              decoCodeBits.size (1, x, y, z, o) := rfl
          simp only [hc, prodBitEncoding_size, boolBitEncoding_size] at hnode
          split_ifs <;>
            simp only [DLSB, LLB, prodBitEncoding_size, optionBitEncoding_size_some, optionBitEncoding_size_none,
              boolBitEncoding_size] at hd ⊢ <;> (try simp only [natBitEncoding_size_eq_natSize] at *) <;> omega
      | cat l r =>
          dsimp only
          rw [hP] at hnode
          have hc : decoNodeBits.size (DecoNode.cat l r) = decoCodeBits.size (2, l, r, 0, false) := rfl
          simp only [hc, prodBitEncoding_size, boolBitEncoding_size] at hnode
          by_cases hla : l < a
          · have hj := natBitEncoding_size_mono (Nat.sub_le j (lens.getD l 0))
            simp only [hla, if_true]
            split_ifs <;>
              simp only [DLSB, LLB, prodBitEncoding_size, optionBitEncoding_size_some, optionBitEncoding_size_none,
                boolBitEncoding_size] at hd hj ⊢ <;> (try simp only [natBitEncoding_size_eq_natSize] at *) <;> omega
          · simp only [hla, if_false, Nat.sub_zero, Nat.not_lt_zero]
            split_ifs <;>
              simp only [DLSB, LLB, prodBitEncoding_size, optionBitEncoding_size_some, optionBitEncoding_size_none,
                boolBitEncoding_size] at hd ⊢ <;> (try simp only [natBitEncoding_size_eq_natSize] at *) <;> omega
      | dual i =>
          dsimp only
          rw [hP] at hnode
          have hc : decoNodeBits.size (DecoNode.dual i) = decoCodeBits.size (3, i, 0, 0, false) := rfl
          simp only [hc, prodBitEncoding_size, boolBitEncoding_size] at hnode
          have hj := natBitEncoding_size_mono (show lens.getD i 0 - 1 - j ≤ lens.getD i 0 by omega)
          have hl : NB.size (lens.getD i 0) ≤ (listBitEncoding NB).size lens := lsize_getD_le lens i
          split_ifs <;>
            simp only [DLSB, LLB, prodBitEncoding_size, optionBitEncoding_size_some, optionBitEncoding_size_none,
              boolBitEncoding_size] at hd hj ⊢ <;> (try simp only [natBitEncoding_size_eq_natSize] at *) <;> omega
      | deco h i =>
          dsimp only
          rw [hP] at hnode
          have hc : decoNodeBits.size (DecoNode.deco h i) = decoCodeBits.size (4, h, i, 0, false) := rfl
          simp only [hc, prodBitEncoding_size, boolBitEncoding_size] at hnode
          have hs := lsize_snoc NB ds h
          split_ifs <;>
            simp only [DLSB, LLB, prodBitEncoding_size, optionBitEncoding_size_some, optionBitEncoding_size_none,
              boolBitEncoding_size] at hd hs ⊢ <;> (try simp only [natBitEncoding_size_eq_natSize] at *) <;> omega

end Prog

theorem decoStepP_size (s : DLS) (c : DecoProgram × List ℕ) :
    DLSB.size (decoStepP.run (s, c)) ≤ DLSB.size s + 8 * dCtxB.size c + 100 := by
  obtain ⟨P, lens⟩ := c
  rw [decoStepP_run]
  exact decoStep_size s P lens

/-! ## The lengths of the words of a decorated program -/

section Lens

variable {J : Type} {eJ : BitEncoding J}

/-- The code of the erasure of a decorated node at the address `k`, from the code of the node. -/
def eraseCode (c : ℕ × ℕ × ℕ × ℕ × Bool) (k : ℕ) : ℕ × ℕ × ℕ :=
  if c.1 = 1 then (if c.2.2.2.2 then 2 else 1, c.2.1, 0) else if c.1 = 2 then (3, c.2.1, c.2.2.1)
  else if c.1 = 3 then (4, c.2.1, 0) else if c.1 = 4 then (3, c.2.2.1, k) else (0, 0, 0)

theorem eraseCode_spec (m : DecoNode) (k : ℕ) :
    eraseCode (decoNodeCode m) k = SymPlGH.Record.Direct.wordNodeCode (m.eraseAt k) := by
  rcases m with _ | ⟨⟨x, o⟩, y, z⟩ | ⟨l, r⟩ | i | ⟨h, i⟩
  · rfl
  · cases o <;> rfl
  · rfl
  · rfl
  · rfl

/-- **The erasure of a node of a decorated program at its address** (`DecoNode.eraseAt`), as a program. -/
def eraseNodeP (k : Program J ℕ eJ NB) (n : Program J DecoNode eJ decoNodeBits) :
    Program J (WordNode ℕ ℕ) eJ wordNodeBits :=
  let c := decoCodeProgram.comp n
  let t := (projectFirst NB _).comp c
  let x := (projectFirst NB _).comp ((projectSecond NB _).comp c)
  let y := (projectFirst NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp c))
  let o := (projectSecond NB BB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp c)))
  let z0 : Program J ℕ eJ NB := natProgram 0
  nodeOfCodeProgram
    (ifProgram (isNatProgram t 1) ((ifProgram o (natProgram 2) (natProgram 1)).fanout (x.fanout z0))
      (ifProgram (isNatProgram t 2) ((natProgram 3).fanout (x.fanout y))
        (ifProgram (isNatProgram t 3) ((natProgram 4).fanout (x.fanout z0))
          (ifProgram (isNatProgram t 4) ((natProgram 3).fanout (y.fanout k)) ((natProgram 0).fanout (z0.fanout z0))))))
    (fun i => (n.run i).eraseAt (k.run i)) fun i => by
      simp (config := {zetaDelta := true}) only [ifProgram_run, isNatProgram_run, Program.comp_run, Program.fanout_run,
        projectFirst_run, projectSecond_run, decoCodeProgram_run, natProgram_run]
      clear z0 o y x t c
      rw [← eraseCode_spec (n.run i) (k.run i)]
      unfold eraseCode
      split_ifs <;> simp_all

@[simp] theorem eraseNodeP_run (k : Program J ℕ eJ NB) (n : Program J DecoNode eJ decoNodeBits) (j : J) :
    (eraseNodeP k n).run j = (n.run j).eraseAt (k.run j) := by
  simp [eraseNodeP, nodeOfCodeProgram]

/-- **The word program of a decorated program** (`eraseDecorated`), as a program. -/
def eraseDecoratedP (PP : Program J DecoProgram eJ decoProgramBits) : Program J WordProgram eJ (listBitEncoding wordNodeBits) :=
  mapWithProgram (enumProgram PP) (eraseNodeP ((projectFirst NB _).comp (entProgram _)) ((projectSecond NB _).comp (entProgram _)))

theorem eraseDecoratedP_run (PP : Program J DecoProgram eJ decoProgramBits) (j : J) :
    (eraseDecoratedP PP).run j = eraseDecorated (PP.run j) := by
  simp only [eraseDecoratedP, mapWithProgram_run, enumProgram_run, eraseDecorated]
  apply List.ext_getElem (by simp)
  intro k h1 h2
  simp

/-- **The lengths of the words of the nodes of a decorated program**, as a program. -/
def decoLensP (PP : Program J DecoProgram eJ decoProgramBits) : Program J (List ℕ) eJ (listBitEncoding NB) :=
  wordLensProgram.comp (eraseDecoratedP PP)

theorem decoLensP_getD (PP : Program J DecoProgram eJ decoProgramBits) (z : J) (i : ℕ) :
    ((decoLensP PP).run z).getD i 0 = ((PP.run z).word i).length := by
  rw [decoLensP, Program.comp_run, wordLensProgram_run, eraseDecoratedP_run, ← word_length, ← word_eraseDecorated,
    List.length_map]

end Lens

/-! ## The decorated letter as a program -/

section Letter

variable {J : Type} {eJ : BitEncoding J}

/-- The encoding of a decorated letter. -/
abbrev DLtB : BitEncoding DecoLetter := prodBitEncoding PB (prodBitEncoding (prodBitEncoding NB NB) (listBitEncoding NB))

/-- The decorated letter of a state of the walk (`decoFinish`), as a program. -/
def decoFinishP : Program DLS DecoLetter DLSB DLtB :=
  let st : Program DLS DLS DLSB DLSB := Program.identity DLSB
  let fl := (projectFirst BB _).comp ((projectSecond _ _).comp ((projectFirst _ _).comp st))
  let ds := (projectSecond BB _).comp ((projectSecond _ _).comp ((projectFirst _ _).comp st))
  let rr := (optionGetD LLB dfltLL).comp ((projectSecond _ (optionBitEncoding LLB)).comp st)
  let x := (projectFirst PB _).comp rr
  let b := (projectSecond NB BB).comp x
  ((((projectFirst NB BB).comp x).fanout (ifProgram fl (notP b) b)).fanout (((projectSecond PB _).comp rr).fanout ds))

theorem decoFinishP_run (s : DLS) : decoFinishP.run s = decoFinish s := by
  obtain ⟨⟨⟨a, j⟩, ⟨fl, ds⟩⟩, res⟩ := s
  simp only [decoFinishP, decoFinish, applyWrap, Program.fanout_run, Program.comp_run, projectFirst_run,
    projectSecond_run, Program.identity_run, optionGetD_run, ifProgram_run, notP_run, List.append_nil]
  cases fl <;> simp

theorem decoAt_out (P : DecoProgram) (lens : List ℕ) (f a j : ℕ) (h : P.length ≤ a) :
    decoAt P lens (f + 1) a j = portDflt := by
  have hn : P.node a = .empty := by unfold DecoProgram.node; rw [List.getD_eq_default _ _ h]
  simp [decoAt, hn]

variable (PP : Program J DecoProgram eJ decoProgramBits) (aP jProgram : Program J ℕ eJ NB)

/-- **The decorated letter `j` of the word of the node `a` of a decorated word program**, as a program: the walk
with one round per node and one more. -/
def decoLetterP : Program J DecoLetter eJ DLtB :=
  let ctx : Program J (DecoProgram × List ℕ) eJ dCtxB := PP.fanout (decoLensP PP)
  let init : Program J DLS eJ DLSB :=
    ((aP.fanout jProgram).fanout ((constant _ BB false).fanout (constant _ (listBitEncoding NB) []))).fanout
      (constant _ (optionBitEncoding LLB) none)
  decoFinishP.comp ((linFold DLSB dCtxB decoStepP 8 100 decoStepP_size).comp
    (init.fanout (mapWithProgram (appP PP (singleProgram (constant _ decoNodeBits .empty))) (inProgram ctx))))

/-- **The program finds the decorated letter**, never expanding a word. -/
theorem decoLetterP_run (z : J) : (decoLetterP PP aP jProgram).run z = decoLetterAt (PP.run z) (aP.run z) (jProgram.run z) := by
  simp only [decoLetterP, Program.comp_run, Program.fanout_run, linFold_run, mapWithProgram_run, inProgram_run, appP_run,
    singleProgram_run, constant_run, List.foldl_map, decoStepP_run, decoFinishP_run]
  rw [foldl_decoStep (PP.run z) ((decoLensP PP).run z)]
  simp only [List.length_append, List.length_singleton]
  have happ : ∀ t : DecoLetter, applyWrap false [] t = t := fun t => by
    obtain ⟨⟨x, o⟩, l, e⟩ := t; cases o <;> rfl
  rw [happ]
  by_cases ha : aP.run z < (PP.run z).length + 1
  · exact decoAt_eq _ _ (decoLensP_getD PP z) _ _ _ ha
  · rw [decoAt_out _ _ _ _ _ (by omega)]
    unfold decoLetterAt
    rw [DecoProgram.word_of_length_le _ (by omega)]
    rfl

end Letter

end SymPlGH.Paper.Section14Record
