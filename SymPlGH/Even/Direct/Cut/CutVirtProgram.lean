module

public import SymPlGH.Even.Direct.Cut.CutVirtStarts

/-!
# The letter and the start at every starting end as a program

Lemma 14.23 (the letters carry the start variable of their strand; a start
reader is applied after the stored state, directly on the indicated letter) and Lemma 14.37 (no word is expanded).

The descent to the copy of the first letter of a strand meeting no port is a bounded fold over the word program, one
step per node (`occStepProgram`, `occFoldProgram`); along it the node never grows, the index stays in the word of the
node, and the base and the size of the tree of the node never pass their start (`occStep_inv`), so the states stay
within a fixed multiple of the input. From the address of the copy of the recipe word and the size of its tree the
program finds the address of the copy of the letter (`virtAddrProgram`, `virtAddrProgram_run`); the fresh label is one
past the largest strand start (`freshRibbonProgram`). Together with the letter and the start at a place on a ribbon
this gives the letter and the start at every end from a representative of its strand (`startLettersProgram`,
`startLettersProgram_run`), without the decorated program; at the route, at the listed starts of the coupon nodes and
the reads at the owners, these are the letter and the start of the decorated program
(`startLettersProgram_portStarts_route`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CutGraph

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.Record.Direct.DecoProgram
open SymPlGH.Record.Direct.CompileProg hiding readsProgram readsProgram_run readEntryProgram readEntryProgram_run appP
  appP_run
open SymPlGH.Record.Direct.CoreProg (nsB entProgram entProgram_run inProgram inProgram_run listMaxProgram listMaxProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (boundedFold boundedFold_run)

/-! ## The descent, step by step -/

/-- **One step of the descent keeps it within its start**: the node does not grow, the index stays in the word of the
node, whose length does not grow, and the base and the size of the tree of the node do not grow. -/
theorem occStep_inv (ws : WordProgram) (s : ℕ × ℕ × ℕ) (hj : s.2.1 < (ws.word s.1).length) :
    (occStep ws (CoreProg.wordLens ws) (treeSizes ws) s).1 ≤ s.1 ∧
      (occStep ws (CoreProg.wordLens ws) (treeSizes ws) s).2.1 <
        (ws.word (occStep ws (CoreProg.wordLens ws) (treeSizes ws) s).1).length ∧
      (ws.word (occStep ws (CoreProg.wordLens ws) (treeSizes ws) s).1).length ≤ (ws.word s.1).length ∧
      (occStep ws (CoreProg.wordLens ws) (treeSizes ws) s).2.2 +
          treeSize ws (occStep ws (CoreProg.wordLens ws) (treeSizes ws) s).1 ≤ s.2.2 + treeSize ws s.1 := by
  obtain ⟨a, j, b⟩ := s
  simp only at hj ⊢
  have hw := word_eq_read_getD ws a
  have hlen : ∀ c, (CoreProg.wordLens ws).getD c 0 = (ws.word c).length := fun c => (CoreProg.word_length ws c).symm
  cases hn : ws.getD a .empty with
  | empty =>
      have hs : occStep ws (CoreProg.wordLens ws) (treeSizes ws) (a, j, b) = (a, j, b) := by
        simp only [occStep, occNext, hn]
      rw [hs]
      dsimp only
      exact ⟨le_rfl, hj, le_rfl, le_rfl⟩
  | letter x d =>
      have hs : occStep ws (CoreProg.wordLens ws) (treeSizes ws) (a, j, b) = (a, j, b) := by
        simp only [occStep, occNext, hn]
      rw [hs]
      dsimp only
      exact ⟨le_rfl, hj, le_rfl, le_rfl⟩
  | cat l r =>
      rw [hn] at hw
      simp only [WordNode.read] at hw
      have ht := treeSize_cat hn
      by_cases hl : l < a
      · by_cases hjl : j < (CoreProg.wordLens ws).getD l 0
        · have hs : occStep ws (CoreProg.wordLens ws) (treeSizes ws) (a, j, b) = (l, j, b) := by
            simp only [occStep, occNext, hn, hl, hjl, and_self, ↓reduceIte]
          rw [hs]
          dsimp only
          simp only [hl, ↓reduceIte] at hw ht
          rw [hlen] at hjl
          refine ⟨hl.le, hjl, ?_, ?_⟩
          · rw [hw, List.length_append]
            omega
          · omega
        · by_cases hr : r < a
          · have hs : occStep ws (CoreProg.wordLens ws) (treeSizes ws) (a, j, b) =
                (r, j - (CoreProg.wordLens ws).getD l 0, b + (treeSizes ws).getD l 1) := by
              simp only [occStep, occNext, hn, hl, hjl, hr, and_false, ↓reduceIte]
            rw [hs, getD_treeSizes, hlen]
            dsimp only
            simp only [hl, hr, ↓reduceIte] at hw ht
            rw [hlen] at hjl
            rw [hw, List.length_append] at hj
            refine ⟨hr.le, by omega, ?_, by omega⟩
            rw [hw, List.length_append]
            omega
          · have hs : occStep ws (CoreProg.wordLens ws) (treeSizes ws) (a, j, b) = (a, j, b) := by
              simp only [occStep, occNext, hn, hl, hjl, hr, and_false, ↓reduceIte]
            rw [hs]
            dsimp only
            exact ⟨le_rfl, hj, le_rfl, le_rfl⟩
      · by_cases hr : r < a
        · have hs : occStep ws (CoreProg.wordLens ws) (treeSizes ws) (a, j, b) = (r, j, b) := by
            simp only [occStep, occNext, hn, hl, hr, false_and, ↓reduceIte, Nat.sub_zero, Nat.add_zero]
          rw [hs]
          dsimp only
          simp only [hl, hr, ↓reduceIte, List.nil_append] at hw ht
          rw [hw] at hj
          refine ⟨hr.le, hj, by rw [hw], by omega⟩
        · have hs : occStep ws (CoreProg.wordLens ws) (treeSizes ws) (a, j, b) = (a, j, b) := by
            simp only [occStep, occNext, hn, hl, hr, false_and, ↓reduceIte]
          rw [hs]
          dsimp only
          exact ⟨le_rfl, hj, le_rfl, le_rfl⟩
  | dual x =>
      rw [hn] at hw
      simp only [WordNode.read] at hw
      have ht := treeSize_dual hn
      by_cases hx : x < a
      · have hs : occStep ws (CoreProg.wordLens ws) (treeSizes ws) (a, j, b) =
            (x, (CoreProg.wordLens ws).getD x 0 - 1 - j, b) := by
          simp only [occStep, occNext, hn, hx, ↓reduceIte]
        rw [hs, hlen]
        dsimp only
        simp only [hx, ↓reduceIte] at hw ht
        rw [hw, WordNode.dualWord, List.length_map, List.length_reverse] at hj
        refine ⟨hx.le, by omega, ?_, by omega⟩
        rw [hw, WordNode.dualWord, List.length_map, List.length_reverse]
      · have hs : occStep ws (CoreProg.wordLens ws) (treeSizes ws) (a, j, b) = (a, j, b) := by
          simp only [occStep, occNext, hn, hx, ↓reduceIte]
        rw [hs]
        dsimp only
        exact ⟨le_rfl, hj, le_rfl, le_rfl⟩

/-- **The descent stays within its start** after any number of steps. -/
theorem occStep_iterate_inv (ws : WordProgram) (s : ℕ × ℕ × ℕ) (hj : s.2.1 < (ws.word s.1).length) :
    ∀ k, ((occStep ws (CoreProg.wordLens ws) (treeSizes ws))^[k] s).1 ≤ s.1 ∧
      ((occStep ws (CoreProg.wordLens ws) (treeSizes ws))^[k] s).2.1 <
        (ws.word ((occStep ws (CoreProg.wordLens ws) (treeSizes ws))^[k] s).1).length ∧
      (ws.word ((occStep ws (CoreProg.wordLens ws) (treeSizes ws))^[k] s).1).length ≤ (ws.word s.1).length ∧
      ((occStep ws (CoreProg.wordLens ws) (treeSizes ws))^[k] s).2.2 +
          treeSize ws ((occStep ws (CoreProg.wordLens ws) (treeSizes ws))^[k] s).1 ≤ s.2.2 + treeSize ws s.1
  | 0 => ⟨le_rfl, hj, le_rfl, le_rfl⟩
  | k + 1 => by
      obtain ⟨h1, h2, h3, h4⟩ := occStep_iterate_inv ws s hj k
      obtain ⟨g1, g2, g3, g4⟩ := occStep_inv ws _ h2
      rw [Function.iterate_succ_apply']
      exact ⟨g1.trans h1, g2, g3.trans h3, g4.trans h4⟩

/-! ## The descent as a program -/

/-- The context of the descent: the word program, the lengths of its words and the sizes of their trees. -/
abbrev OccCtx := WordProgram × (List ℕ × List ℕ)

/-- The bit encoding of the occurrence context. -/
abbrev occCtxB : BitEncoding OccCtx := prodBitEncoding WPB (prodBitEncoding nsB nsB)

/-- The state of the descent: the node, the index and the base, with the context. -/
abbrev OccSt := (ℕ × ℕ × ℕ) × OccCtx

/-- The bit encoding of the occurrence state. -/
abbrev occStB : BitEncoding OccSt := prodBitEncoding (prodBitEncoding NB (prodBitEncoding NB NB)) occCtxB

/-- One step of the descent on its state, the context kept. -/
def occStepT (s : OccSt) : OccSt := (occStep s.2.1 s.2.2.1 s.2.2.2 s.1, s.2)

/-- **One step of the descent**, input `(state, node)`, the node not read. -/
def occStepProgram : Program (OccSt × WordNode ℕ ℕ) OccSt (prodBitEncoding occStB wordNodeBits) occStB :=
  let I := prodBitEncoding occStB wordNodeBits
  let st : Program _ OccSt I occStB := projectFirst _ _
  let s : Program _ (ℕ × ℕ × ℕ) I (prodBitEncoding NB (prodBitEncoding NB NB)) := (projectFirst _ occCtxB).comp st
  let c : Program _ OccCtx I occCtxB := (projectSecond _ occCtxB).comp st
  let a : Program _ ℕ I NB := (projectFirst NB _).comp s
  let j : Program _ ℕ I NB := (projectFirst NB NB).comp ((projectSecond NB _).comp s)
  let b : Program _ ℕ I NB := (projectSecond NB NB).comp ((projectSecond NB _).comp s)
  let ws : Program _ WordProgram I WPB := (projectFirst WPB _).comp c
  let lens : Program _ (List ℕ) I nsB := (projectFirst nsB nsB).comp ((projectSecond WPB _).comp c)
  let tss : Program _ (List ℕ) I nsB := (projectSecond nsB nsB).comp ((projectSecond WPB _).comp c)
  let code : Program _ (ℕ × ℕ × ℕ) I CodeB :=
    wordNodeCodeProgram.comp ((selectFramedListGetD wordNodeBits .empty).comp (a.fanout ws))
  let tag : Program _ ℕ I NB := (projectFirst NB _).comp code
  let x : Program _ ℕ I NB := (projectFirst NB NB).comp ((projectSecond NB _).comp code)
  let y : Program _ ℕ I NB := (projectSecond NB NB).comp ((projectSecond NB _).comp code)
  let lx : Program _ ℕ I NB := (selectFramedListGetD NB 0).comp (x.fanout lens)
  let tx : Program _ ℕ I NB := (selectFramedListGetD NB 1).comp (x.fanout tss)
  let hl : Program _ Bool I BB := ltP x a
  let catS : Program _ (ℕ × ℕ × ℕ) I (prodBitEncoding NB (prodBitEncoding NB NB)) :=
    ifProgram (andP hl (ltP j lx)) (x.fanout (j.fanout b))
      (ifProgram (ltP y a) (y.fanout ((subtract.comp (j.fanout (ifProgram hl lx (constant I NB 0)))).fanout
        (add.comp (b.fanout (ifProgram hl tx (constant I NB 0)))))) s)
  let dualS : Program _ (ℕ × ℕ × ℕ) I (prodBitEncoding NB (prodBitEncoding NB NB)) :=
    ifProgram (ltP x a) (x.fanout ((subtract.comp ((subtract.comp (lx.fanout (constant I NB 1))).fanout j)).fanout b)) s
  (ifProgram (eqP tag (constant I NB 3)) catS (ifProgram (eqP tag (constant I NB 4)) dualS s)).fanout c

/-- The step read off the code of the node. -/
theorem occNext_code (lens tss : List ℕ) (a j b : ℕ) (nd : WordNode ℕ ℕ) :
    (if (wordNodeCode nd).1 = 3 then
        (if (wordNodeCode nd).2.1 < a ∧ j < lens.getD (wordNodeCode nd).2.1 0 then ((wordNodeCode nd).2.1, j, b)
        else if (wordNodeCode nd).2.2 < a then
          ((wordNodeCode nd).2.2, j - (if (wordNodeCode nd).2.1 < a then lens.getD (wordNodeCode nd).2.1 0 else 0),
            b + (if (wordNodeCode nd).2.1 < a then tss.getD (wordNodeCode nd).2.1 1 else 0))
        else (a, j, b))
      else if (wordNodeCode nd).1 = 4 then
        (if (wordNodeCode nd).2.1 < a then
          ((wordNodeCode nd).2.1, lens.getD (wordNodeCode nd).2.1 0 - 1 - j, b) else (a, j, b))
      else (a, j, b)) = occNext lens tss (a, j, b) nd := by
  cases nd with
  | empty => rfl
  | letter u o => cases o <;> rfl
  | cat l r => rfl
  | dual u => rfl

/-- Running the program `occStepProgram` on `(s, nd)` returns `occStepT s`. -/
theorem occStepProgram_run (s : OccSt) (nd : WordNode ℕ ℕ) : occStepProgram.run (s, nd) = occStepT s := by
  obtain ⟨⟨a, j, b⟩, ws, lens, tss⟩ := s
  simp only [occStepProgram, Program.fanout_run, Program.comp_run, projectFirst_run, projectSecond_run, ifProgram_run,
    eqP_run, ltP_run, andP_run, constant_run, subtract_run, add_run, selectFramedListGetD_run,
    wordNodeCodeProgram_run, occStepT, occStep, decide_eq_true_eq, Bool.and_eq_true, ← List.getD_eq_getElem?_getD]
  rw [occNext_code]

/-- **The descent as a bounded fold**, one step per node of the word program. -/
def occFoldProgram : Program (OccSt × List (WordNode ℕ ℕ)) OccSt (prodBitEncoding occStB (listBitEncoding wordNodeBits))
    occStB :=
  boundedFold occStB wordNodeBits occStepProgram ((0, 0, 0), ([], ([], []))) 16 1

/-- Iterating the occurrence step with its context is iterating the occurrence step. -/
theorem iterate_occStepT (c : OccCtx) : ∀ (k : ℕ) (s : ℕ × ℕ × ℕ),
    occStepT^[k] (s, c) = ((occStep c.1 c.2.1 c.2.2)^[k] s, c)
  | 0, _ => rfl
  | k + 1, s => by
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      exact iterate_occStepT c k _

/-- The size of an entry with default is at most the size of the list plus that of the default. -/
theorem size_getD_le (l : List ℕ) (i d : ℕ) :
    natBitEncoding.size (l.getD i d) ≤ nsB.size l + natBitEncoding.size d := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l[i]? with
  | none => simp
  | some v =>
      have hv : v ∈ l := List.mem_of_getElem? h
      have : natBitEncoding.size v ≤ nsB.size l := elementSize_le_listBitEncodingSize natBitEncoding hv
      simp only [Option.getD_some]
      omega

/-- **The bounded fold is the descent** at the tables of the word program, from an index in the word of the node. -/
theorem occFoldProgram_run (ws : WordProgram) (s : ℕ × ℕ × ℕ) (hj : s.2.1 < (ws.word s.1).length) :
    occFoldProgram.run ((s, (ws, (CoreProg.wordLens ws, treeSizes ws))), ws) =
      ((occStep ws (CoreProg.wordLens ws) (treeSizes ws))^[ws.length] s,
        (ws, (CoreProg.wordLens ws, treeSizes ws))) := by
  have hstep : (fun st (x : WordNode ℕ ℕ) => occStepProgram.run (st, x)) = fun st _ => occStepT st := by
    funext st x
    exact occStepProgram_run st x
  unfold occFoldProgram
  rw [boundedFold_run, hstep, foldl_ignore_iterate, iterate_occStepT]
  intro consumed remaining _
  rw [TM2ThreadedListFold.stateAfter, hstep, foldl_ignore_iterate, iterate_occStepT]
  obtain ⟨a, j, b⟩ := s
  obtain ⟨h1, h2, h3, h4⟩ := occStep_iterate_inv ws (a, j, b) hj consumed.length
  generalize (occStep ws (CoreProg.wordLens ws) (treeSizes ws))^[consumed.length] (a, j, b) = t at h1 h2 h3 h4
  obtain ⟨a', j', b'⟩ := t
  simp only at h1 h2 h3 h4 hj
  have sa : natBitEncoding.size a' ≤ natBitEncoding.size a := natBitEncoding_size_mono h1
  have sj : natBitEncoding.size j' ≤ natBitEncoding.size ((CoreProg.wordLens ws).getD a 0) := by
    rw [← CoreProg.word_length]
    exact natBitEncoding_size_mono (by omega)
  have sj' := size_getD_le (CoreProg.wordLens ws) a 0
  have sb : natBitEncoding.size b' ≤ natBitEncoding.size (b + (treeSizes ws).getD a 1) := by
    rw [getD_treeSizes]
    exact natBitEncoding_size_mono (by omega)
  have sb' := natBitEncoding_size_add_le b ((treeSizes ws).getD a 1)
  have st' := size_getD_le (treeSizes ws) a 1
  have s1 : natBitEncoding.size 1 = 1 := rfl
  have s0 : natBitEncoding.size 0 = 0 := rfl
  have eS : ∀ (u v w : ℕ) (c : OccCtx), occStB.size ((u, v, w), c) =
      2 * (2 * natBitEncoding.size u + 1 + (2 * natBitEncoding.size v + 1 + natBitEncoding.size w)) + 1 +
        occCtxB.size c := by
    intro u v w c
    simp only [prodBitEncoding_size]
  have eC : occCtxB.size (ws, (CoreProg.wordLens ws, treeSizes ws)) =
      2 * WPB.size ws + 1 + (2 * nsB.size (CoreProg.wordLens ws) + 1 + nsB.size (treeSizes ws)) := by
    simp only [prodBitEncoding_size]
  have eI : (prodBitEncoding occStB (listBitEncoding wordNodeBits)).size
      (((a, j, b), (ws, (CoreProg.wordLens ws, treeSizes ws))), ws) =
      2 * occStB.size ((a, j, b), (ws, (CoreProg.wordLens ws, treeSizes ws))) + 1 +
        (listBitEncoding wordNodeBits).size ws := prodBitEncoding_size _ _ _
  rw [eS] at eI ⊢
  rw [eC] at eI ⊢
  rw [pow_one]
  omega

/-! ## The address of the copy of a letter -/

/-- A recipe datum: no segments, no members, no cuts. -/
def emptyDatum : RecipeDatum := ⟨fun _ => [], fun _ _ => .one, []⟩

/-- **The address of the copy of the first letter of a strand meeting no port**, input `(state, (w, j))`: the descent
from the copy of the recipe word `w` to its letter `j`. -/
def virtAddrProgram : Program (MacroState × (ℕ × ℕ)) ℕ (prodBitEncoding macroStateBits (prodBitEncoding NB NB)) NB :=
  let I := prodBitEncoding macroStateBits (prodBitEncoding NB NB)
  let p : Program _ MacroState I macroStateBits := projectFirst _ _
  let w : Program _ ℕ I NB := (projectFirst NB NB).comp (projectSecond _ _)
  let j : Program _ ℕ I NB := (projectSecond NB NB).comp (projectSecond _ _)
  let ws : Program _ WordProgram I WPB := DerivedProg.wordsP.comp p
  let lens : Program _ (List ℕ) I nsB := CoreProg.wordLensProgram.comp ws
  let tss : Program _ (List ℕ) I nsB := DerivedProg.treeSizesProgram.comp ws
  let root : Program _ ℕ I NB := tableAddrProgram.comp (w.fanout (DerivedProg.derivedRaTableProgram.comp p))
  let base : Program _ ℕ I NB :=
    subtract.comp ((add.comp (root.fanout (constant I NB 1))).fanout ((selectFramedListGetD NB 1).comp (w.fanout tss)))
  let init : Program _ OccSt I occStB := (w.fanout (j.fanout base)).fanout (ws.fanout (lens.fanout tss))
  (projectSecond NB NB).comp ((projectSecond NB _).comp ((projectFirst _ occCtxB).comp (occFoldProgram.comp
    (init.fanout ws))))

/-- **The program computes the address of the copy of the letter**, for a letter of a recipe word. -/
theorem virtAddrProgram_run (p : MacroState) {y : ℕ × ℕ} (hy : y.1 ∈ recipeAddrs p)
    (hj : y.2 < (p.1.1.word y.1).length) : virtAddrProgram.run (p, y) = virtAddr p y := by
  have hroot : CompileProg.tableAddr (DerivedProg.derivedRaTableProgram.run p) y.1 = (chainSkeleton p).2 y.1 := by
    rw [← DerivedProg.derivedRa_program (fun _ => emptyDatum) p]
    unfold derivedRa
    rw [derivedChains_snd]
  simp only [virtAddrProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    DerivedProg.wordsP_run, CoreProg.wordLensProgram_run, DerivedProg.treeSizesProgram_run, tableAddrProgram_run, add_run,
    subtract_run, constant_run, selectFramedListGetD_run, hroot]
  rw [← List.getD_eq_getElem?_getD, getD_treeSizes, occFoldProgram_run p.1.1 _ hj, virtAddr_eq p hy hj]

/-! ## The fresh label -/

/-- **The fresh label of the copies**: one past the largest ribbon of a strand start. -/
def freshRibbonProgram : Program MacroState ℕ macroStateBits NB :=
  let I := macroStateBits
  let strands : Program _ (List StrandStart) I (listBitEncoding sSB) :=
    (projectFirst _ _).comp ((projectSecond _ _).comp (projectSecond macroBits _))
  add.comp ((listMaxProgram ((mapFramedList (projectFirst NB NB)).comp strands)).fanout (constant I NB 1))

/-- Running the program `freshRibbonProgram` on `p` returns `freshRibbon p`. -/
theorem freshRibbonProgram_run (p : MacroState) : freshRibbonProgram.run p = freshRibbon p := by
  simp only [freshRibbonProgram, Program.comp_run, Program.fanout_run, add_run, listMaxProgram_run, mapFramedList_run,
    projectFirst_run, projectSecond_run, constant_run, freshRibbon]
  rfl

/-! ## The letter and the start at every end -/

/-- The decoding of a representative into its two kinds. -/
def startRepSumProgram : Program StartRep ((ℕ × ℕ) ⊕ (ℕ × ℕ)) startRepBits repSumB :=
  Program.ofEncodedWord repSumB (encodeAsBits startRepBits) StartRep.toSum fun _ => rfl

/-- Running the program `startRepSumProgram` on `r` returns `r.toSum`. -/
@[simp] theorem startRepSumProgram_run (r : StartRep) : startRepSumProgram.run r = r.toSum := rfl

/-- The input of the letter program. -/
abbrev LetIn := MacroState × (CEnd × StartRep)
/-- The bit encoding of the input of the letter program. -/
abbrev letInB : BitEncoding LetIn := prodBitEncoding macroStateBits (prodBitEncoding cEndBits startRepBits)

/-- **The letter and the start at an end from a representative of its strand** (Lemma 14.34), input
`(state, (s, r))`: at a place on a ribbon the letter of the end and the label of the place in the replay of the starts;
at a recipe letter of a strand meeting no port the letter of the end and the fresh label of the copy of the letter. -/
def startLettersProgram : Program LetIn (Letter × (ℕ × ℕ)) letInB LabB :=
  let I := letInB
  let p : Program _ MacroState I macroStateBits := projectFirst _ _
  let s : Program _ CEnd I cEndBits := (projectFirst _ _).comp (projectSecond _ _)
  let r : Program _ StartRep I startRepBits := (projectSecond _ _).comp (projectSecond _ _)
  let kinds : Program _ (Option (ℕ × ℕ) × Option (ℕ × ℕ)) I _ :=
    (twoWaySumProgram ((optionSome (prodBitEncoding NB NB)).fanout (constant _ _ none))
      ((constant _ _ none).fanout (optionSome (prodBitEncoding NB NB)))).comp (startRepSumProgram.comp r)
  let J := prodBitEncoding (prodBitEncoding NB NB) I
  let pJ : Program ((ℕ × ℕ) × LetIn) MacroState J macroStateBits := inProgram p
  let sJ : Program ((ℕ × ℕ) × LetIn) CEnd J cEndBits := inProgram s
  let ej : Program ((ℕ × ℕ) × LetIn) (ℕ × ℕ) J (prodBitEncoding NB NB) := entProgram _
  let portB : Program ((ℕ × ℕ) × LetIn) (Letter × (ℕ × ℕ)) J LabB :=
    startLetterPortProgram.comp (pJ.fanout (sJ.fanout ej))
  let virtB : Program ((ℕ × ℕ) × LetIn) (Letter × (ℕ × ℕ)) J LabB :=
    (endLetterProgram.comp (sJ.fanout (lCtxProgram.comp pJ))).fanout
      ((freshRibbonProgram.comp pJ).fanout (virtAddrProgram.comp (pJ.fanout ej)))
  optCase ((projectFirst _ _).comp kinds) (0, 0) portB
    (optCase ((projectSecond _ _).comp kinds) (0, 0) virtB (constant I LabB ((0, false), (0, 0))))

/-- **The program computes the letter and the start of an end from a representative of its strand**, a recipe letter
lying in its recipe word. -/
theorem startLettersProgram_run (p : MacroState) (s : CEnd) (r : StartRep)
    (hr : ∀ y, r = .virt y → y.1 ∈ recipeAddrs p ∧ y.2 < (p.1.1.word y.1).length) :
    startLettersProgram.run (p, (s, r)) = startLetterOf p s r := by
  simp only [startLettersProgram]
  rw [optCase_run]
  cases r with
  | port e j =>
      simp only [Program.comp_run, projectFirst_run, projectSecond_run, startRepSumProgram_run, StartRep.toSum,
        twoWaySumProgram_run_inl, Program.fanout_run, optionSome_run, constant_run, inProgram_run, entProgram_run]
      exact startLetterPortProgram_run p s e j
  | virt y =>
      obtain ⟨hy, hj⟩ := hr y rfl
      simp only [Program.comp_run, projectFirst_run, projectSecond_run, startRepSumProgram_run, StartRep.toSum,
        twoWaySumProgram_run_inr, Program.fanout_run, optionSome_run, constant_run]
      rw [optCase_run]
      simp only [Program.comp_run, projectFirst_run, projectSecond_run, startRepSumProgram_run, StartRep.toSum,
        twoWaySumProgram_run_inr, Program.fanout_run, optionSome_run, constant_run, inProgram_run, entProgram_run,
        lCtxProgram_run, endLetterProgram_run, endLetterT_lCtxOf, freshRibbonProgram_run, virtAddrProgram_run p hy hj]
      rfl

/-- The representative of a listed start at a coupon node or at an owner is a place on a ribbon. -/
theorem rep_port_of_mem (p : MacroState) {ns : List StrandStart} {sr : CEnd × StartRep}
    (hsr : sr ∈ couponPortStartsR ns p ++ readStartsR ns p)
    (y : ℕ × ℕ) : sr.2 ≠ .virt y := by
  rcases List.mem_append.mp hsr with h | h
  · unfold couponPortStartsR at h
    obtain ⟨v, -, hm⟩ := List.mem_flatMap.mp h
    split at hm
    · obtain ⟨k, -, hm⟩ := List.mem_flatMap.mp hm
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hm
      exact StartRep.noConfusion
    · simp at hm
  · unfold readStartsR at h
    obtain ⟨v, -, hm⟩ := List.mem_flatMap.mp h
    split at hm
    · obtain ⟨k, -, hm⟩ := List.mem_flatMap.mp hm
      obtain ⟨iv, -, rfl⟩ := List.mem_map.mp hm
      exact StartRep.noConfusion
    · simp at hm

section Route

open SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle

end Route

end SymPlGH.Record.Direct.CutGraph
