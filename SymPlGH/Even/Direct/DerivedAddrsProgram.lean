module

public import SymPlGH.Even.Direct.DerivedAddrs
public import SymPlGH.Even.Direct.Core.CoreWordLens
public import SymPlGH.Even.Direct.Core.CoreChordSeg
public import SymPlGH.Even.Direct.Replay.ReplayRespellProgram
public import SymPlGH.Even.Direct.LabelStartsProgram

/-!
# The addresses of the decorated replay as programs

Lemma 14.37 (every stored word has an immutable address) and Lemma 14.34 (the compilation is computed in polynomial
time). The addresses at which the compilation over
the decorated replay reads the words of the ribbons and of the recipe words are computed from the state without
writing any copy:

* the sizes of the trees of the addresses of the word program come from one pass over its nodes (`treeSizesProgram`, run
  `treeSizes`), a bounded fold, since the size of a tree after `k` nodes is below `2 ^ k`;
* the replay of the starts is computed by its program (`labelTableProgram`), so the length of its program
  (`realLenProgram`) and of the program with the wrappers of the ribbons (`ribbonLenProgram`) are programs;
* the wrappers of the ribbons lie at consecutive addresses after the replay of the starts (`wrapperTableProgram`,
  `wrapperAddr_program`);
* the copies of the recipe words follow the wrappers, in the order of the recipe addresses, each ending at the sizes of
  the trees copied so far (`derivedRaTableProgram`, `derivedRa_program`), and the recipe chains end at the sizes of all
  of them (`chainsLenProgram`, `length_derivedChains_program`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct.DerivedProg

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold
open SymPlGH.Record SymPlGH.Record.Direct
open SymPlGH.Record.Direct.CompileProg (NB BB tableB TSB sSB ifProgram ifProgram_run wordNodeCodeProgram
  wordNodeCodeProgram_run startsFoldProgram startsFoldProgram_run replayTProgram replayTProgram_run tableAddr)
open SymPlGH.Record.Direct.CoreProg (nsB mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run natProgram natProgram_run lengthProgram
  lengthProgram_run takeP takeP_run enumProgram enumProgram_run sumNP sumNP_run dedupLP dedupLP_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run isNatProgram isNatProgram_run addP addP_run subP subP_run appP
  appP_run singleProgram singleProgram_run boundedFold boundedFold_run)

/-! ## The sizes of the trees -/

/-- **One step of the pass of the sizes of the trees**: the size of the tree of the next node appended. -/
def treeStepProgram : Program (List ℕ × WordNode ℕ ℕ) (List ℕ) (prodBitEncoding nsB wordNodeBits) nsB :=
  let acc : Program (List ℕ × WordNode ℕ ℕ) (List ℕ) (prodBitEncoding nsB wordNodeBits) nsB :=
    projectFirst nsB wordNodeBits
  let code : Program (List ℕ × WordNode ℕ ℕ) (ℕ × ℕ × ℕ) (prodBitEncoding nsB wordNodeBits)
      (prodBitEncoding NB (prodBitEncoding NB NB)) :=
    wordNodeCodeProgram.comp (projectSecond nsB wordNodeBits)
  let tag := (projectFirst NB _).comp code
  let x := (projectFirst NB NB).comp ((projectSecond NB _).comp code)
  let y := (projectSecond NB NB).comp ((projectSecond NB _).comp code)
  appP acc (singleProgram (ifProgram (isNatProgram tag 3) (addP (addP (natProgram 1) (getDP x acc 0)) (getDP y acc 0))
    (ifProgram (isNatProgram tag 4) (addP (natProgram 1) (getDP x acc 0)) (natProgram 1))))

/-- Running the program `treeStepProgram` on `(acc, w)` returns `acc ++ [nodeTreeSize acc w]`. -/
theorem treeStepProgram_run (acc : List ℕ) (w : WordNode ℕ ℕ) :
    treeStepProgram.run (acc, w) = acc ++ [nodeTreeSize acc w] := by
  rcases w with _ | ⟨a, _ | _⟩ | ⟨x, y⟩ | x <;>
    simp [treeStepProgram, nodeTreeSize, wordNodeCode, isNatProgram_run, getDP_run]

/-- Folding the tree step program is folding the node tree size. -/
theorem treeStep_foldl : ∀ (ws : WordProgram) (acc : List ℕ),
    ws.foldl (fun s x => treeStepProgram.run (s, x)) acc = ws.foldl (fun a w => a ++ [nodeTreeSize a w]) acc
  | [], _ => rfl
  | w :: ws, acc => by
      rw [List.foldl_cons, List.foldl_cons, treeStepProgram_run]
      exact treeStep_foldl ws _

/-- The node tree size on sizes below `2 ^ k` is below `2 ^ (k + 1)`. -/
theorem nodeTreeSize_lt {acc : List ℕ} {k : ℕ} (h : ∀ x ∈ acc, x < 2 ^ k) (w : WordNode ℕ ℕ) :
    nodeTreeSize acc w < 2 ^ (k + 1) := by
  have hg : ∀ j, acc.getD j 0 < 2 ^ k := fun j => by
    rw [List.getD_eq_getElem?_getD]
    cases hj : acc[j]? with
    | none => exact Nat.one_le_two_pow
    | some x => exact h x (List.mem_of_getElem? hj)
  have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  cases w with
  | empty => simp only [nodeTreeSize]; omega
  | letter a o => simp only [nodeTreeSize]; omega
  | cat x y =>
      have := hg x
      have := hg y
      simp only [nodeTreeSize]
      omega
  | dual x =>
      have := hg x
      simp only [nodeTreeSize]
      omega

/-- Every size after `k` nodes is below `2 ^ k`. -/
theorem foldl_treeSizes_lt : ∀ (ws : WordProgram) (acc : List ℕ), (∀ x ∈ acc, x < 2 ^ acc.length) →
    (∀ x ∈ ws.foldl (fun a w => a ++ [nodeTreeSize a w]) acc, x < 2 ^ (acc.length + ws.length)) ∧
      (ws.foldl (fun a w => a ++ [nodeTreeSize a w]) acc).length = acc.length + ws.length
  | [], acc, h => by simpa using h
  | w :: ws, acc, h => by
      rw [List.foldl_cons]
      have h' : ∀ x ∈ acc ++ [nodeTreeSize acc w], x < 2 ^ (acc ++ [nodeTreeSize acc w]).length := by
        intro x hx
        rw [List.length_append, List.length_singleton]
        rcases List.mem_append.mp hx with hx | hx
        · exact lt_of_lt_of_le (h x hx) (Nat.pow_le_pow_right (by norm_num) (by omega))
        · rw [List.mem_singleton] at hx
          rw [hx]
          exact nodeTreeSize_lt h w
      obtain ⟨hle, hlen⟩ := foldl_treeSizes_lt ws _ h'
      have e : (acc ++ [nodeTreeSize acc w]).length + ws.length = acc.length + (w :: ws).length := by
        rw [List.length_append, List.length_singleton, List.length_cons]
        omega
      rw [e] at hle hlen
      exact ⟨hle, hlen⟩

/-- **The pass of the sizes of the trees**, a bounded fold. -/
def treeSizesProgram : Program WordProgram (List ℕ) (listBitEncoding wordNodeBits) nsB :=
  (boundedFold nsB wordNodeBits treeStepProgram [] 8 2).comp ((constant _ nsB []).fanout (Program.identity _))

/-- **The program computes the sizes of the trees** of every word program. -/
theorem treeSizesProgram_run (ws : WordProgram) : treeSizesProgram.run ws = treeSizes ws := by
  simp only [treeSizesProgram, Program.comp_run, Program.fanout_run, constant_run, Program.identity_run]
  rw [boundedFold_run, treeStep_foldl]
  · rfl
  intro consumed remaining hsplit
  rw [stateAfter, treeStep_foldl]
  obtain ⟨hle, hlen⟩ := foldl_treeSizes_lt consumed [] (by simp)
  simp only [List.length_nil, Nat.zero_add] at hle hlen
  have hn : ws.length ≤ (prodBitEncoding nsB (listBitEncoding wordNodeBits)).size ([], ws) := by
    have e := prodBitEncoding_size nsB (listBitEncoding wordNodeBits) ([], ws)
    have : ws.length ≤ (listBitEncoding wordNodeBits).size ws := length_le_listBitEncodingSize wordNodeBits ws
    dsimp only at e
    omega
  generalize (prodBitEncoding nsB (listBitEncoding wordNodeBits)).size ([], ws) = n at hn ⊢
  generalize hst : consumed.foldl (fun a w => a ++ [nodeTreeSize a w]) [] = st at hle hlen ⊢
  have hc : consumed.length ≤ ws.length := by rw [hsplit]; simp
  have hs : nsB.size st ≤ 2 * (st.length * ((consumed.length + 1) + 1) + 1) :=
    listBitEncoding_size_le NB st (consumed.length + 1) fun x hx => by
      rw [natBitEncoding_size_eq_natSize]
      exact Nat.size_le.mpr (lt_of_lt_of_le (hle x hx) (Nat.pow_le_pow_right (by norm_num) (by omega)))
  rw [hlen] at hs
  have hcn : consumed.length ≤ n := by omega
  have : 2 * (consumed.length * (consumed.length + 1 + 1) + 1) ≤ 8 * (n + 1) ^ 2 := by nlinarith
  omega

/-! ## The projections of the state -/

/-- The word program of the drawing of a state. -/
def wordsP : Program MacroState WordProgram macroStateBits (listBitEncoding wordNodeBits) :=
  (projectFirst _ _).comp (projectFirst _ _)

/-- The ribbons of the drawing of a state, with their addresses. -/
def ribbonsP : Program MacroState (List (ℕ × ℕ)) macroStateBits tableB :=
  (projectFirst tableB _).comp ((projectSecond _ _).comp (projectFirst _ _))

/-- The nodes of the drawing of a state. -/
def verticesP : Program MacroState (List MacroVertex) macroStateBits (listBitEncoding macroVertexBits) :=
  (projectSecond tableB _).comp ((projectSecond _ _).comp (projectFirst _ _))

/-- Running the program `wordsP` on `p` returns `p.1.1`. -/
theorem wordsP_run (p : MacroState) : wordsP.run p = p.1.1 := rfl

/-- Running the program `ribbonsP` on `p` returns `p.1.2.1`. -/
theorem ribbonsP_run (p : MacroState) : ribbonsP.run p = p.1.2.1 := rfl

/-- Running the program `verticesP` on `p` returns `p.1.2.2`. -/
theorem verticesP_run (p : MacroState) : verticesP.run p = p.1.2.2 := rfl

/-! ## The lengths of the replay of the starts and of the ribbon program -/

/-- **The replay of the starts** (`labelTable`): the starts written letter by letter, then the record replayed. -/
def labelTableProgram : Program MacroState TableState macroStateBits TSB :=
  let I := macroStateBits
  let strands : Program _ (List StrandStart) I (listBitEncoding sSB) :=
    (projectFirst _ _).comp ((projectSecond _ _).comp (projectSecond macroBits _))
  let wiring : Program _ (List WiringEvent) I (listBitEncoding wiringEventBits) :=
    (projectFirst _ _).comp (projectSecond macroBits _)
  replayTProgram.comp ((startsFoldProgram.comp strands).fanout wiring)

/-- Running the program `labelTableProgram` on `p` returns `labelTable p`. -/
theorem labelTableProgram_run (p : MacroState) : labelTableProgram.run p = labelTable p := by
  simp only [labelTableProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    startsFoldProgram_run, replayTProgram_run]
  rfl

/-- **The length of the replay of the starts.** -/
def realLenProgram : Program MacroState ℕ macroStateBits NB :=
  lengthProgram ((projectFirst _ tableB).comp labelTableProgram)

/-- Running the program `realLenProgram` on `p` returns `(realProgram p).length`. -/
theorem realLenProgram_run (p : MacroState) : realLenProgram.run p = (realProgram p).length := by
  simp only [realLenProgram, lengthProgram_run, Program.comp_run, projectFirst_run, labelTableProgram_run,
    length_realProgram]

/-- **The length of the ribbon program**: the replay of the starts and one wrapper per ribbon. -/
def ribbonLenProgram : Program MacroState ℕ macroStateBits NB :=
  addP realLenProgram (lengthProgram ribbonsP)

/-- Running the program `ribbonLenProgram` on `p` returns `(ribbonProgram p).length`. -/
theorem ribbonLenProgram_run (p : MacroState) : ribbonLenProgram.run p = (ribbonProgram p).length := by
  simp only [ribbonLenProgram, addP_run, realLenProgram_run, lengthProgram_run, ribbonsP_run, length_ribbonProgram]

/-! ## The tables of the addresses -/

/-- Mapping after an indexed map is an indexed map. -/
alias map_mapIdx_eq := SymPlGH.Record.Direct.CoreProg.map_mapIdx_eq

section Tables

variable {I : Type} {eI : BitEncoding I}

/-- **A table of consecutive addresses** (`idxTable`) as a program on a start and a list of names. -/
def idxTableProgram (R : Program I ℕ eI NB) (names : Program I (List ℕ) eI nsB) : Program I (List (ℕ × ℕ)) eI tableB :=
  let E := prodBitEncoding (prodBitEncoding NB NB) eI
  let idx : Program ((ℕ × ℕ) × I) ℕ E NB := (projectFirst NB NB).comp (entProgram _)
  let name : Program ((ℕ × ℕ) × I) ℕ E NB := (projectSecond NB NB).comp (entProgram _)
  mapWithProgram (enumProgram names) (name.fanout (addP (inProgram R) idx))

/-- Running the program `idxTableProgram R names` on `i` returns `idxTable (R.run i) (names.run i)`. -/
theorem idxTableProgram_run (R : Program I ℕ eI NB) (names : Program I (List ℕ) eI nsB) (i : I) :
    (idxTableProgram R names).run i = idxTable (R.run i) (names.run i) := by
  simp only [idxTableProgram, mapWithProgram_run, enumProgram_run, map_mapIdx_eq, idxTable]
  rfl

/-- **The table of the addresses of the copies of the recipe words** (`raTable`) as a program on the length before
the copies, the sizes of the trees and the recipe addresses. -/
def raTableProgram (L : Program I ℕ eI NB) (sizes addrs : Program I (List ℕ) eI nsB) : Program I (List (ℕ × ℕ)) eI tableB :=
  let E := prodBitEncoding (prodBitEncoding NB NB) eI
  let idx : Program ((ℕ × ℕ) × I) ℕ E NB := (projectFirst NB NB).comp (entProgram _)
  let name : Program ((ℕ × ℕ) × I) ℕ E NB := (projectSecond NB NB).comp (entProgram _)
  let pre : Program ((ℕ × ℕ) × I) (List ℕ) E nsB := takeP (addP idx (natProgram 1)) (inProgram addrs)
  let sz : Program ((ℕ × ℕ) × I) (List ℕ) E nsB := mapWithProgram pre (getDP (entProgram NB) (inProgram (inProgram sizes)) 1)
  mapWithProgram (enumProgram addrs) (name.fanout (subP (addP (inProgram L) (sumNP sz)) (natProgram 1)))

/-- Running the program `raTableProgram L sizes addrs` on `i` returns `raTable (L.run i) (sizes.run i)
(addrs.run i)`. -/
theorem raTableProgram_run (L : Program I ℕ eI NB) (sizes addrs : Program I (List ℕ) eI nsB) (i : I) :
    (raTableProgram L sizes addrs).run i = raTable (L.run i) (sizes.run i) (addrs.run i) := by
  simp only [raTableProgram, mapWithProgram_run, enumProgram_run, map_mapIdx_eq, raTable, Program.fanout_run, Program.comp_run,
    projectFirst_run, projectSecond_run, entProgram_run, subP_run, addP_run, inProgram_run, sumNP_run, takeP_run, natProgram_run,
    getDP_run]

end Tables

/-- **The table of the wrappers of the ribbons**: the ribbons in order, at consecutive addresses after the replay of
the starts. -/
def wrapperTableProgram : Program MacroState (List (ℕ × ℕ)) macroStateBits tableB :=
  idxTableProgram realLenProgram ((mapFramedList (projectFirst NB NB)).comp ribbonsP)

/-- **The address of the wrapper of a ribbon is the lookup in the table of the wrappers.** -/
theorem wrapperAddr_program (p : MacroState) : wrapperAddr p = tableAddr (wrapperTableProgram.run p) := by
  rw [wrapperAddr_idxTable, wrapperTableProgram, idxTableProgram_run, realLenProgram_run]
  simp only [Program.comp_run, mapFramedList_run, ribbonsP_run]
  rfl

/-- **The recipe addresses of a state** (`recipeAddrs`): the word occurrences of the owners, without repetitions. -/
def recipeAddrsProgram : Program MacroState (List ℕ) macroStateBits nsB :=
  dedupLP (ownerAddrsProgram.comp verticesP)

/-- Running the program `recipeAddrsProgram` on `p` returns `recipeAddrs p`. -/
theorem recipeAddrsProgram_run (p : MacroState) : recipeAddrsProgram.run p = recipeAddrs p := by
  rw [recipeAddrsProgram, dedupLP_run, Program.comp_run, ownerAddrsProgram_run, verticesP_run]
  rfl

/-- **The table of the addresses of the copies of the recipe words**, from the length of the ribbon program, the
sizes of the trees of the drawing and the recipe addresses. -/
def derivedRaTableProgram : Program MacroState (List (ℕ × ℕ)) macroStateBits tableB :=
  raTableProgram ribbonLenProgram (treeSizesProgram.comp wordsP) recipeAddrsProgram

/-- **The address of the copy of a recipe word is the lookup in the table of the copies**, for every recipe datum. -/
theorem derivedRa_program (dd : MacroState → RecipeDatum) (p : MacroState) :
    derivedRa dd p = tableAddr (derivedRaTableProgram.run p) := by
  rw [derivedRa_raTable, derivedRaTableProgram, raTableProgram_run, ribbonLenProgram_run, Program.comp_run,
    treeSizesProgram_run, wordsP_run, recipeAddrsProgram_run]

/-- **The length of the recipe chains**: the length of the ribbon program and the sizes of the trees of the recipe
words. -/
def chainsLenProgram : Program MacroState ℕ macroStateBits NB :=
  addP ribbonLenProgram (sumNP (mapWithProgram recipeAddrsProgram (getDP (entProgram NB) (inProgram (treeSizesProgram.comp wordsP)) 1)))

/-- The length of the derived chains is computed by the chain length program. -/
theorem length_derivedChains_program (p : MacroState) (d : RecipeDatum) :
    (derivedChains p d).1.length = chainsLenProgram.run p := by
  rw [length_derivedChains_treeSizes]
  simp only [chainsLenProgram, addP_run, ribbonLenProgram_run, sumNP_run, mapWithProgram_run, recipeAddrsProgram_run,
    getDP_run, entProgram_run, inProgram_run, Program.comp_run, treeSizesProgram_run, wordsP_run]

end SymPlGH.Record.Direct.DerivedProg
