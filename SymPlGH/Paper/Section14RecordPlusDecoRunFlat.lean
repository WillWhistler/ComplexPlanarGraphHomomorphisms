module

public import SymPlGH.Paper.Section14RecordPlusEntryDecoFlat
public import SymPlGH.Paper.Section14RecordProgramBits
public import SymPlGH.Even.Direct.Compile.CompileProgramDeco
public import SymPlGH.Even.Direct.Compile.CompileProgramWindowsFold
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkEnvProgram
public import SymPlGH.Complexity.Structured.NaturalListSum

/-!
# The decorated program of the strings as a program (Section 14.10, Lemma 14.47)

The decorated program of the strings `decoFlat wl lab ws` (Lemma 14.47) is computed in polynomial time from
the program `ws`, the spelled letters `flatLetter wl` and the labels `lab`: the start of the block of the node `k` is
one more than the sum of the lengths of the blocks before it (`blocksFrom_eq`), its last node is the address of the node
(`addrsFrom_eq`), and the labelled spelling of a word is the empty word followed by one triple of nodes for every
letter, from the last one (`spellD_eq`).

* `decoNodeP`, `letterNP`, `catNP`, `decoNP`, `dualNP`, `emptyNP`: the nodes of a decorated program, as programs;
* `decoFlatP`, `decoFlatP_run`: the decorated program of the strings as a program.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (TB RB PB ifProgram ifProgram_run wordNodeCodeProgram wordNodeCodeProgram_run CodeB)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run natProgram natProgram_run takeP takeP_run
  dropP dropP_run lengthProgram lengthProgram_run enumProgram enumProgram_run flatMapWithProgram flatMapWithProgram_run revProgram revProgram_run natMulProgram
  natMulProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run singleProgram singleProgram_run consP consP_run
  addP addP_run subP subP_run ltP ltP_run isNatProgram isNatProgram_run notP notP_run)

/-! ## The nodes of a decorated program -/

section Nodes

variable {I : Type} {eI : BitEncoding I}

/-- The encoding of a label. -/
abbrev LabB : BitEncoding (ℕ × ℕ) := prodBitEncoding NB NB

/-- **A node of a decorated program from a program of its code.** -/
def decoNodeP (f : I → DecoNode) (c : Program I (ℕ × ℕ × ℕ × ℕ × Bool) eI decoCodeBits)
    (h : ∀ i, c.run i = decoNodeCode (f i)) : Program I DecoNode eI decoNodeBits :=
  Program.ofEncodedWord decoNodeBits ((encodeAsBits decoCodeBits).comp c) f fun i => by
    simp only [Program.comp_run, encodeAsBits_run, h]
    rfl

@[simp] theorem decoNodeProgram_run (f : I → DecoNode) (c : Program I (ℕ × ℕ × ℕ × ℕ × Bool) eI decoCodeBits)
    (h : ∀ i, c.run i = decoNodeCode (f i)) (i : I) : (decoNodeP f c h).run i = f i := rfl

/-- A code of five fields. -/
def code5P (t a b c : Program I ℕ eI NB) (o : Program I Bool eI BB) :
    Program I (ℕ × ℕ × ℕ × ℕ × Bool) eI decoCodeBits :=
  t.fanout (a.fanout (b.fanout (c.fanout o)))

@[simp] theorem code5P_run (t a b c : Program I ℕ eI NB) (o : Program I Bool eI BB) (i : I) :
    (code5P t a b c o).run i = (t.run i, a.run i, b.run i, c.run i, o.run i) := by
  simp [code5P]

/-- **A labelled letter.** -/
def letterNP (x : Program I Letter eI PB) (lab : Program I (ℕ × ℕ) eI LabB) : Program I DecoNode eI decoNodeBits :=
  decoNodeP (fun i => .letter (x.run i, lab.run i))
    (code5P (natProgram 1) ((projectFirst NB BB).comp x) ((projectFirst NB NB).comp lab) ((projectSecond NB NB).comp lab)
      ((projectSecond NB BB).comp x)) fun i => by
    simp [decoNodeCode]

@[simp] theorem letterNP_run (x : Program I Letter eI PB) (lab : Program I (ℕ × ℕ) eI LabB) (i : I) :
    (letterNP x lab).run i = .letter (x.run i, lab.run i) := rfl

/-- **A concatenation.** -/
def catNP (l r : Program I ℕ eI NB) : Program I DecoNode eI decoNodeBits :=
  decoNodeP (fun i => .cat (l.run i) (r.run i)) (code5P (natProgram 2) l r (natProgram 0) (constant eI BB false)) fun i => by
    simp [decoNodeCode, constant_run]

@[simp] theorem catNP_run (l r : Program I ℕ eI NB) (i : I) : (catNP l r).run i = .cat (l.run i) (r.run i) := rfl

/-- **A dual.** -/
def dualNP (j : Program I ℕ eI NB) : Program I DecoNode eI decoNodeBits :=
  decoNodeP (fun i => .dual (j.run i)) (code5P (natProgram 3) j (natProgram 0) (natProgram 0) (constant eI BB false)) fun i => by
    simp [decoNodeCode, constant_run]

@[simp] theorem dualNP_run (j : Program I ℕ eI NB) (i : I) : (dualNP j).run i = .dual (j.run i) := rfl

/-- **A decoration** of the word at `h` by the decoration `h` (the node `.deco h j`). -/
def decoNP (h j : Program I ℕ eI NB) : Program I DecoNode eI decoNodeBits :=
  decoNodeP (fun i => .deco (h.run i) (j.run i)) (code5P (natProgram 4) h j (natProgram 0) (constant eI BB false)) fun i => by
    simp [decoNodeCode, constant_run]

@[simp] theorem decoNP_run (h j : Program I ℕ eI NB) (i : I) : (decoNP h j).run i = .deco (h.run i) (j.run i) := rfl

/-- **The empty word.** -/
def emptyNP : Program I DecoNode eI decoNodeBits := constant eI decoNodeBits .empty

@[simp] theorem emptyNP_run (i : I) : (emptyNP (eI := eI)).run i = .empty := by simp [emptyNP, constant_run]

end Nodes

/-! ## Closed forms -/

variable (wl : ℕ → Word)

theorem mapIdx_append_single {α β : Type} (f : ℕ → α → β) (l : List α) (x : α) :
    (l ++ [x]).mapIdx f = l.mapIdx f ++ [f l.length x] := by
  rw [List.mapIdx_append]
  simp

/-- The triple of nodes of the letter `x` spelled `m` letters from the end, from the address `b`. -/
def spellTriple (L : ℕ → ℕ × ℕ) (b m : ℕ) (x : Letter) : DecoProgram :=
  [.letter (x, L m), .deco (b + 3 * m + 2) (b + 3 * m + 1), .cat (b + 3 * m + 2) (b + 3 * m)]

/-- **The labelled spelling of a word**: the empty word, then one triple for every letter, from the last one. -/
theorem spellD_eq (L : ℕ → ℕ × ℕ) (b : ℕ) (w : Word) :
    spellD L b w = .empty :: (w.reverse.mapIdx fun m x => spellTriple L b m x).flatten := by
  induction w with
  | nil => rfl
  | cons x w ih =>
      rw [spellD, ih, List.reverse_cons, mapIdx_append_single, List.flatten_append, List.length_reverse]
      simp [spellTriple]

/-- **The addresses of the nodes**: the last node of the block of the node `k`. -/
theorem addrsFrom_eq : ∀ (b : ℕ) (ws : WordProgram),
    addrsFrom wl b ws = ws.mapIdx fun k _ => b + ((ws.take (k + 1)).map (blockLen wl)).sum - 1
  | _, [] => rfl
  | b, n :: rest => by
      rw [addrsFrom, addrsFrom_eq (b + blockLen wl n) rest, List.mapIdx_cons]
      simp [Nat.add_assoc]

/-- **The blocks of the nodes**: the block of the node `k` starts after the blocks before it. -/
theorem blocksFrom_eq (lab : ℕ → ℕ → ℕ × ℕ) (A : List ℕ) : ∀ (b i : ℕ) (ws : WordProgram),
    blocksFrom wl lab A b i ws =
      (ws.mapIdx fun k n => blockD wl lab A (b + ((ws.take k).map (blockLen wl)).sum) (i + k) n).flatten
  | _, _, [] => rfl
  | b, i, n :: rest => by
      rw [blocksFrom, blocksFrom_eq lab A (b + blockLen wl n) (i + 1) rest, List.mapIdx_cons, List.flatten_cons]
      congr 2
      congr 1
      funext k m
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
      rw [Nat.add_assoc b, show i + 1 + k = i + (k + 1) by omega]

theorem map_mapIdx' {α β γ : Type} (f : ℕ → α → β) (g : β → γ) (l : List α) :
    (l.mapIdx f).map g = l.mapIdx fun k a => g (f k a) := by
  apply List.ext_getElem
  · simp
  · intro k h1 h2
    simp

theorem flatMap_mapIdx_pair {α β : Type} (l : List α) (g : ℕ × α → List β) :
    (l.mapIdx fun k a => (k, a)).flatMap g = (l.mapIdx fun k a => g (k, a)).flatten := by
  rw [List.flatMap_def, map_mapIdx']

/-- **The decorated program of the strings, in closed form.** -/
theorem decoFlat_eq (lab : ℕ → ℕ → ℕ × ℕ) (ws : WordProgram) :
    decoFlat wl lab ws = .empty :: (ws.mapIdx fun k n =>
      blockD wl lab (ws.mapIdx fun k _ => ((ws.take (k + 1)).map (blockLen wl)).sum)
        (1 + ((ws.take k).map (blockLen wl)).sum) k n).flatten := by
  unfold decoFlat
  rw [blocksFrom_eq, addrsFrom_eq]
  congr 2
  apply List.ext_getElem
  · simp
  · intro k h1 h2
    simp only [List.getElem_mapIdx, Nat.zero_add]
    congr 1
    apply List.ext_getElem
    · simp
    · intro j _ _
      simp only [List.getElem_mapIdx]
      omega

/-! ## The program -/

section Prog

variable {I : Type} {eI : BitEncoding I} (wsP : Program I WordProgram eI programBits)
  (flP : Program Letter Word PB (listBitEncoding PB)) (labP : Program ((ℕ × ℕ) × I) (ℕ × ℕ) (prodBitEncoding LabB eI) LabB)

/-- The code of a node read in a map body. -/
abbrev nodeCodeProgram {J : Type} {eJ : BitEncoding J} (n : Program J (WordNode ℕ ℕ) eJ wordNodeBits) :
    Program J (ℕ × ℕ × ℕ) eJ CodeB :=
  wordNodeCodeProgram.comp n

/-- The letter of a letter node, from its code. -/
abbrev codeLetterP {J : Type} {eJ : BitEncoding J} (c : Program J (ℕ × ℕ × ℕ) eJ CodeB) : Program J Letter eJ PB :=
  ((projectFirst NB NB).comp ((projectSecond NB _).comp c)).fanout (isNatProgram ((projectFirst NB _).comp c) 2)

/-- **The length of the block of a node.** -/
def blockLenProgram : Program (WordNode ℕ ℕ × I) ℕ (prodBitEncoding wordNodeBits eI) NB :=
  let c := nodeCodeProgram (entProgram wordNodeBits)
  let t := (projectFirst NB _).comp c
  ifProgram (isNatProgram t 3) (natProgram 3) (ifProgram (isNatProgram t 4) (natProgram 2) (ifProgram (isNatProgram t 0) (natProgram 1)
    (addP (natMulProgram (natProgram 3) (lengthProgram (flP.comp (codeLetterP c)))) (natProgram 1))))

include flP in
theorem blockLenProgram_run (hfl : ∀ a, flP.run a = flatLetter wl a) (n : WordNode ℕ ℕ) (i : I) :
    (blockLenProgram (eI := eI) flP).run (n, i) = blockLen wl n := by
  rcases n with _ | ⟨a, _ | _⟩ | ⟨x, y⟩ | x <;>
    simp [blockLenProgram, blockLen, Direct.wordNodeCode, hfl, natProgram_run]

/-- The lengths of the blocks of the nodes. -/
abbrev blockLensP : Program I (List ℕ) eI (listBitEncoding NB) := mapWithProgram wsP (blockLenProgram flP)

/-- The addresses of the nodes. -/
abbrev addrsP : Program I (List ℕ) eI (listBitEncoding NB) :=
  mapWithProgram (enumProgram wsP) (naturalListSum.comp (takeP (addP ((projectFirst NB wordNodeBits).comp (entProgram _)) (natProgram 1))
    (inProgram (blockLensP wsP flP))))

/-- The context of a block: the node with its number, and the input. -/
abbrev BX (I : Type) : Type := (ℕ × WordNode ℕ ℕ) × I

/-- The encoding of the context of a block. -/
abbrev BXB (eI : BitEncoding I) : BitEncoding (BX I) := prodBitEncoding (prodBitEncoding NB wordNodeBits) eI

/-- The number of the node of a block. -/
abbrev bK : Program (BX I) ℕ (BXB eI) NB := (projectFirst NB wordNodeBits).comp (entProgram _)

/-- The node of a block. -/
abbrev bN : Program (BX I) (WordNode ℕ ℕ) (BXB eI) wordNodeBits := (projectSecond NB wordNodeBits).comp (entProgram _)

/-- The start of a block. -/
abbrev bStart : Program (BX I) ℕ (BXB eI) NB :=
  addP (natProgram 1) (naturalListSum.comp (takeP bK (inProgram (blockLensP wsP flP))))

/-- The address of the node named by a field of the code of a node. -/
abbrev bAddr (j : Program (BX I) ℕ (BXB eI) NB) : Program (BX I) ℕ (BXB eI) NB := getDP j (inProgram (addrsP wsP flP)) 0

/-- The spelled letters of a letter node. -/
abbrev bFl : Program (BX I) Word (BXB eI) (listBitEncoding PB) := flP.comp (codeLetterP (nodeCodeProgram bN))

/-- The context of a triple of a spelling. -/
abbrev TXs (I : Type) : Type := (ℕ × Letter) × BX I

/-- The encoding of the context of a triple. -/
abbrev TXsB (eI : BitEncoding I) : BitEncoding (TXs I) := prodBitEncoding (prodBitEncoding NB PB) (BXB eI)

/-- **The triple of a spelling** in its context. -/
def tripleP : Program (TXs I) DecoProgram (TXsB eI) decoProgramBits :=
  let m : Program (TXs I) ℕ (TXsB eI) NB := (projectFirst NB PB).comp (entProgram _)
  let x : Program (TXs I) Letter (TXsB eI) PB := (projectSecond NB PB).comp (entProgram _)
  let b : Program (TXs I) ℕ (TXsB eI) NB := inProgram (bStart wsP flP)
  let lab : Program (TXs I) (ℕ × ℕ) (TXsB eI) LabB :=
    labP.comp ((inProgram bK).fanout (subP (subP (lengthProgram (inProgram (bFl flP))) (natProgram 1)) m) |>.fanout
      ((projectSecond _ eI).comp (projectSecond _ (BXB eI))))
  let a (c : ℕ) : Program (TXs I) ℕ (TXsB eI) NB := addP (addP b (natMulProgram (natProgram 3) m)) (natProgram c)
  consP (letterNP x lab) (consP (decoNP (a 2) (a 1)) (singleProgram (catNP (a 2) (a 0))))

/-- **The block of a node** in its context. -/
def blockDP : Program (BX I) DecoProgram (BXB eI) decoProgramBits :=
  let c := nodeCodeProgram (bN (eI := eI))
  let t := (projectFirst NB _).comp c
  let f1 := (projectFirst NB NB).comp ((projectSecond NB _).comp c)
  let f2 := (projectSecond NB NB).comp ((projectSecond NB _).comp c)
  let b := bStart wsP flP
  ifProgram (isNatProgram t 3)
    (consP (decoNP b (bAddr wsP flP f1)) (consP (decoNP (addP b (natProgram 1)) (bAddr wsP flP f2))
      (singleProgram (catNP b (addP b (natProgram 1))))))
    (ifProgram (isNatProgram t 4) (consP (decoNP b (bAddr wsP flP f1)) (singleProgram (dualNP b)))
      (ifProgram (isNatProgram t 0) (singleProgram emptyNP)
        (consP emptyNP (flatMapWithProgram (enumProgram (revProgram (bFl flP))) (tripleP wsP flP labP)))))

/-- **The decorated program of the strings as a program.** -/
def decoFlatP : Program I DecoProgram eI decoProgramBits :=
  consP emptyNP (flatMapWithProgram (enumProgram wsP) (blockDP wsP flP labP))

variable (hfl : ∀ a, flP.run a = flatLetter wl a)
include hfl

theorem blockLensP_run (i : I) : (blockLensP wsP flP).run i = (wsP.run i).map (blockLen wl) := by
  simp [blockLensP, blockLenProgram_run wl flP hfl]

theorem addrsP_run (i : I) : (addrsP wsP flP).run i =
    (wsP.run i).mapIdx fun k _ => (((wsP.run i).take (k + 1)).map (blockLen wl)).sum := by
  simp [addrsP, blockLenProgram_run wl flP hfl, map_mapIdx', List.map_take, Function.comp_def]

omit hfl in
theorem spell_rev_mapIdx (L : ℕ → ℕ × ℕ) (b : ℕ) (w : Word) :
    ((w.reverse.mapIdx fun k a => (k, a)).flatMap fun p => spellTriple L b p.1 p.2) =
      (w.reverse.mapIdx fun m x => spellTriple L b m x).flatten :=
  flatMap_mapIdx_pair _ _

theorem blockDP_letter (k : ℕ) (a : ℕ) (o : Bool) (t : ℕ) (hc : Direct.wordNodeCode (.letter a o) = (t, a, 0))
    (h3 : t ≠ 3) (h4 : t ≠ 4) (h0 : t ≠ 0) (ho : decide (t = 2) = o) (i : I) :
    (blockDP wsP flP labP).run ((k, .letter a o), i) =
      blockD wl (fun i' k' => labP.run ((i', k'), i))
        ((wsP.run i).mapIdx fun k _ => (((wsP.run i).take (k + 1)).map (blockLen wl)).sum)
        (1 + (((wsP.run i).take k).map (blockLen wl)).sum) k (.letter a o) := by
  have hL := blockLensP_run wl wsP flP hfl i
  rw [blockD, spellD_eq]
  simp only [blockDP, ifProgram_run, isNatProgram_run, Program.comp_run, wordNodeCodeProgram_run, bN, entProgram_run,
    projectSecond_run, projectFirst_run, hc, h3, h4, h0, decide_false, Bool.false_eq_true, if_false, consP_run,
    emptyNP_run, flatMapWithProgram_run, enumProgram_run, revProgram_run, bFl, codeLetterP, nodeCodeProgram, Program.fanout_run, ho, hfl]
  rw [flatMap_mapIdx_pair]
  congr 2
  apply List.ext_getElem
  · simp
  · intro m h1 h2
    simp only [List.getElem_mapIdx, tripleP, consP_run, singleProgram_run, letterNP_run, decoNP_run, catNP_run,
      addP_run, natMulProgram_run, natProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
      entProgram_run, inProgram_run, subP_run, lengthProgram_run, naturalListSum_run, takeP_run, hL, hfl, bStart, bK, bFl,
      codeLetterP, nodeCodeProgram, bN, wordNodeCodeProgram_run, hc, isNatProgram_run, ho, spellTriple, List.map_take,
      blockLenProgram_run wl flP hfl, Nat.add_zero]

theorem blockDP_run (k : ℕ) (n : WordNode ℕ ℕ) (i : I) :
    (blockDP wsP flP labP).run ((k, n), i) =
      blockD wl (fun i' k' => labP.run ((i', k'), i))
        ((wsP.run i).mapIdx fun k _ => (((wsP.run i).take (k + 1)).map (blockLen wl)).sum)
        (1 + (((wsP.run i).take k).map (blockLen wl)).sum) k n := by
  have hA := addrsP_run wl wsP flP hfl i
  have hL := blockLensP_run wl wsP flP hfl i
  rcases n with _ | ⟨a, _ | _⟩ | ⟨x, y⟩ | x
  · simp [blockDP, blockD, Direct.wordNodeCode]
  · exact blockDP_letter wl wsP flP labP hfl k a false 1 rfl (by omega) (by omega) (by omega) rfl i
  · exact blockDP_letter wl wsP flP labP hfl k a true 2 rfl (by omega) (by omega) (by omega) rfl i
  · simp [blockDP, blockD, Direct.wordNodeCode, bAddr, bStart, hA, hL, List.map_take,
      blockLenProgram_run wl flP hfl, Function.comp_def]
  · simp [blockDP, blockD, Direct.wordNodeCode, bAddr, bStart, hA, hL, List.map_take,
      blockLenProgram_run wl flP hfl, Function.comp_def]

/-- **The program prints the decorated program of the strings.** -/
theorem decoFlatP_run (i : I) :
    (decoFlatP wsP flP labP).run i = decoFlat wl (fun i' k' => labP.run ((i', k'), i)) (wsP.run i) := by
  rw [decoFlat_eq]
  simp only [decoFlatP, consP_run, emptyNP_run, flatMapWithProgram_run, enumProgram_run]
  rw [flatMap_mapIdx_pair]
  congr 2
  apply List.ext_getElem
  · simp
  · intro k h1 h2
    simp only [List.getElem_mapIdx]
    exact blockDP_run wl wsP flP labP hfl k _ i

end Prog

end SymPlGH.Paper.Section14Record
