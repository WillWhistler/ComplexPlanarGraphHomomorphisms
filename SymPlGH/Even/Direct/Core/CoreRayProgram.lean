module

public import SymPlGH.Even.Direct.Core.CoreRayEval
public import SymPlGH.Even.Direct.Compile.CompileProgramNodeRun
public import SymPlGH.Evaluation.Odd.Record.Even.EvenMemoBits
public import SymPlGH.Complexity.Structured.FramedListEqual
public import SymPlGH.Complexity.Structured.FramedListOptionalLookup

/-!
# The program of the choice of the vacuum

Lemma 14.22: the
choice of the vacuum of a root tree runs in polynomial time on the compressed drawing. The tables of the word nodes at
the shore of the tree come from one pass over the word program (`WrapData.wordTabsProgram`) and the windows of the words
from another (`windowsProgram`). A decoder compares the window of its input with its type word, which is short
(`leafW`, `leafW_windows`). A chain of strips is a fold over its strips (`chainFromProgram`) and the grafts a fold over the
grafts (`graftsFoldProgram`); every symbol of these folds is a number of the input or of the fixed tables, so the folds are
exact on every input (`chainFromProgram_run`, `graftsFoldProgram_run`). The counit and the range tests of the vacua are fixed
tables (`chooseTab`). So the program of the choice computes the choice on the symbols for every tree and drawing
(`chooseProgram_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct.CoreProg

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold
open SymPlGH.Record SymPlGH.Record.Direct
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run WInfo winfo WIB wIsB windowsOf windowsProgram
  windowsProgram_run portBW portBW_eq portBWProgram portBWProgram_run tableAddr tableAddrProgram
  tableAddrProgram_run tableB RB oWB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run boundedFold boundedFold_run optCaseE optCaseE_run)

/-! ## The encodings of the trees -/

/-- The fields of a grafted decoder: its shore, root, links, decoder and input. -/
abbrev GraftTuple := Bool × ℕ × List StripLink × ℕ × ℕ

/-- The fields of a grafted decoder. -/
def graftTuple (g : GraftedDecoder) : GraftTuple := (g.shore, g.root, g.links, g.decoder, g.input)

/-- The grafted decoder of its fields. -/
def graftOf (x : GraftTuple) : GraftedDecoder := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2⟩

/-- The encoding of the fields of a grafted decoder. -/
abbrev gTB : BitEncoding GraftTuple :=
  prodBitEncoding BB (prodBitEncoding NB (prodBitEncoding (listBitEncoding LinkB) (prodBitEncoding NB NB)))

/-- The encoding of a grafted decoder, by its fields. -/
def graftBits : BitEncoding GraftedDecoder :=
  SymPlGH.Evaluation.Odd.Record.EvenProg.BitEncoding.ofPartialInverse gTB graftTuple (fun x => some (graftOf x))
    fun _ => rfl

/-- The fields of a root tree: its shore, legs and grafts. -/
abbrev TreeTuple := Bool × List ℕ × List GraftedDecoder

/-- The fields of a root tree. -/
def treeTuple (t : RootTree) : TreeTuple := (t.shore, t.legs, t.grafts)

/-- The root tree of its fields. -/
def treeOf (x : TreeTuple) : RootTree := ⟨x.1, x.2.1, x.2.2⟩

/-- The encoding of the fields of a root tree. -/
abbrev TTB : BitEncoding TreeTuple := prodBitEncoding BB (prodBitEncoding (listBitEncoding NB) (listBitEncoding graftBits))

/-- The encoding of a root tree, by its fields. -/
def rootTreeBits : BitEncoding RootTree :=
  SymPlGH.Evaluation.Odd.Record.EvenProg.BitEncoding.ofPartialInverse TTB treeTuple (fun x => some (treeOf x))
    fun _ => rfl

/-- The fields of a grafted decoder, read off its code. -/
def graftTupleProgram : Program GraftedDecoder GraftTuple graftBits gTB :=
  Program.ofEncodedWord gTB (encodeAsBits graftBits) graftTuple fun _ => rfl

/-- Running the program `graftTupleProgram` on `g` returns `graftTuple g`. -/
@[simp] theorem graftTupleProgram_run (g : GraftedDecoder) : graftTupleProgram.run g = graftTuple g := rfl

/-- The fields of a root tree, read off its code. -/
def treeTupleProgram : Program RootTree TreeTuple rootTreeBits TTB :=
  Program.ofEncodedWord TTB (encodeAsBits rootTreeBits) treeTuple fun _ => rfl

/-- Running the program `treeTupleProgram` on `t` returns `treeTuple t`. -/
@[simp] theorem treeTupleProgram_run (t : RootTree) : treeTupleProgram.run t = treeTuple t := rfl

/-- The code of a root tree from its fields. -/
def treeOfProgram : Program TreeTuple RootTree TTB rootTreeBits :=
  Program.ofEncodedWord rootTreeBits (encodeAsBits TTB) treeOf fun _ => rfl

/-- Running the program `treeOfProgram` on `x` returns `treeOf x`. -/
@[simp] theorem treeOfProgram_run (x : TreeTuple) : treeOfProgram.run x = treeOf x := rfl

/-- The code of a grafted decoder from its fields. -/
def graftOfProgram : Program GraftTuple GraftedDecoder gTB graftBits :=
  Program.ofEncodedWord graftBits (encodeAsBits gTB) graftOf fun _ => rfl

/-- Running the program `graftOfProgram` on `x` returns `graftOf x`. -/
@[simp] theorem graftOfProgram_run (x : GraftTuple) : graftOfProgram.run x = graftOf x := rfl

/-! ## Lookups -/

/-- Looking up is reading at the index of the key. -/
theorem lookup_eq_getElem?_idxOf {α β : Type} [BEq α] [LawfulBEq α] (l : List (α × β)) (a : α) :
    l.lookup a = (l.map Prod.snd)[(l.map Prod.fst).idxOf a]? := by
  induction l with
  | nil => rfl
  | cons p l ih =>
      obtain ⟨k, v⟩ := p
      by_cases h : a = k
      · subst h
        simp [List.lookup]
      · have hb : (a == k) = false := beq_false_of_ne h
        have hb' : (k == a) = false := beq_false_of_ne (Ne.symm h)
        simp only [List.lookup, hb, List.map_cons, List.idxOf_cons, hb', Bool.cond_false, List.getElem?_cons_succ]
        exact ih

/-- A successful lookup comes from an entry of the table. -/
theorem mem_of_lookup_eq_some {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ {l : List (α × β)} {a : α} {b : β}, l.lookup a = some b → (a, b) ∈ l
  | [], _, _, h => by simp [List.lookup] at h
  | (k, v) :: l, a, b, h => by
      simp only [List.lookup] at h
      split at h
      · rename_i hk
        simp only [Option.some.injEq] at h
        subst h
        simp only [beq_iff_eq] at hk
        subst hk
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_of_lookup_eq_some h)

/-! ## The context of a tree -/

/-- **The context of the folds of a tree**: its shore, the tables of the word nodes at the shore, the ribbon table
and the windows of the words. -/
abbrev TCtx := Bool × (List (Tab × Tab) × (List (ℕ × ℕ) × List WInfo))

/-- The encoding of the context. -/
abbrev TCB : BitEncoding TCtx := prodBitEncoding BB (prodBitEncoding tabsLB (prodBitEncoding tableB wIsB))

section Ctx

variable {I : Type} {eI : BitEncoding I} (ctx : Program I TCtx eI TCB)

/-- The shore of the context. -/
def cShore : Program I Bool eI BB := (projectFirst BB _).comp ctx
/-- The tables of the context. -/
def cTabs : Program I (List (Tab × Tab)) eI tabsLB := (projectFirst tabsLB _).comp ((projectSecond BB _).comp ctx)
/-- The ribbon table of the context. -/
def cTbl : Program I (List (ℕ × ℕ)) eI tableB :=
  (projectFirst tableB wIsB).comp ((projectSecond tabsLB _).comp ((projectSecond BB _).comp ctx))
/-- The windows of the context. -/
def cWins : Program I (List WInfo) eI wIsB :=
  (projectSecond tableB wIsB).comp ((projectSecond tabsLB _).comp ((projectSecond BB _).comp ctx))

/-- Running the program `cShore ctx` on `i` returns `(ctx.run i).1`. -/
@[simp] theorem cShore_run (i : I) : (cShore ctx).run i = (ctx.run i).1 := by simp [cShore]
/-- Running the program `cTabs ctx` on `i` returns `(ctx.run i).2.1`. -/
@[simp] theorem cTabs_run (i : I) : (cTabs ctx).run i = (ctx.run i).2.1 := by simp [cTabs]
/-- Running the program `cTbl ctx` on `i` returns `(ctx.run i).2.2.1`. -/
@[simp] theorem cTbl_run (i : I) : (cTbl ctx).run i = (ctx.run i).2.2.1 := by simp [cTbl]
/-- Running the program `cWins ctx` on `i` returns `(ctx.run i).2.2.2`. -/
@[simp] theorem cWins_run (i : I) : (cWins ctx).run i = (ctx.run i).2.2.2 := by simp [cWins]

end Ctx

namespace RayTabs

variable (A : RayTabs)

/-! ## The symbol at a decoder from the windows -/

/-- **The symbol at a decoder from the window of its input**: the fixed symbol when the input word is the type word
of the decoder. -/
def leafW (s : Bool) (dec : ℕ) (bw : Option Word) : ℕ :=
  match A.leafT.lookup (s, dec) with
  | some p => if bw = some p.1 then p.2 else A.zeroS
  | none => A.zeroS

/-- The length of the longest type word. -/
def typeB : ℕ := (A.leafT.map fun p => p.2.1.length).foldr max 0

/-- **The window of the input decides the type** (the type words are no longer than the windows). -/
theorem leafW_windows (ws : WordProgram) (s : Bool) (dec a : ℕ) :
    A.leafW s dec (portBW A.typeB (windowsOf A.typeB ws) (a, false)) = A.leafSym s dec (ws.word a) := by
  rw [portBW_eq]
  unfold leafW leafSym
  cases h : A.leafT.lookup (s, dec) with
  | none => rfl
  | some p =>
      have hp : p.1.length ≤ A.typeB :=
        WrapData.le_foldr_max (List.mem_map.mpr ⟨((s, dec), p), mem_of_lookup_eq_some h, rfl⟩)
      simp only [portWordAt, Bool.false_eq_true, ↓reduceIte]
      by_cases hw : ws.word a = p.1
      · rw [hw]
        simp [hp]
      · have hne : (if (ws.word a).length ≤ A.typeB then some (ws.word a) else none) ≠ some p.1 := by
          split_ifs <;> simp [hw]
        simp only [hne, hw, ↓reduceIte]

/-- The equality of an optional word with a word. -/
def eqOptProgram {I : Type} {eI : BitEncoding I} (x : Program I (Option Word) eI oWB) (y : Program I Word eI RB) :
    Program I Bool eI BB :=
  optCaseE x ((equalFramedLists (prodBitEncoding natBitEncoding boolBitEncoding)).comp
    ((projectFirst RB eI).fanout (y.comp (projectSecond RB eI)))) (constant _ BB false)

/-- Running the program `eqOptProgram x y` on `i` returns `decide (x.run i = some (y.run i))`. -/
@[simp] theorem eqOptProgram_run {I : Type} {eI : BitEncoding I} (x : Program I (Option Word) eI oWB)
    (y : Program I Word eI RB) (i : I) : (eqOptProgram x y).run i = decide (x.run i = some (y.run i)) := by
  simp only [eqOptProgram, optCaseE_run]
  cases x.run i with
  | none => simp
  | some w =>
      simp only [Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, equalFramedLists_run,
        Option.some.injEq]
      by_cases h : w = y.run i
      · simp [h]
      · simp [h]

/-- **The symbol at a decoder** from its shore, its label and the window of its input. -/
def leafP {I : Type} {eI : BitEncoding I} (s : Program I Bool eI BB) (dec : Program I ℕ eI NB)
    (bw : Program I (Option Word) eI oWB) : Program I ℕ eI NB :=
  let look : Program I (Option (Word × ℕ)) eI (optionBitEncoding (prodBitEncoding RB NB)) :=
    (firstOptionalValueForKey (prodBitEncoding BB NB) (prodBitEncoding RB NB)).comp ((s.fanout dec).fanout
      ((constant _ (listBitEncoding (prodBitEncoding BB NB)) (A.leafT.map Prod.fst)).fanout
        (constant _ (listBitEncoding (prodBitEncoding RB NB)) (A.leafT.map Prod.snd))))
  optCaseE look
    (ifProgram (eqOptProgram (bw.comp (projectSecond _ eI)) ((projectFirst RB NB).comp (projectFirst _ eI)))
      ((projectSecond RB NB).comp (projectFirst _ eI)) (constant _ NB A.zeroS))
    (constant _ NB A.zeroS)

/-- Running the program `A.leafP s dec bw` on `i` returns `A.leafW (s.run i) (dec.run i) (bw.run
i)`. -/
@[simp] theorem leafP_run {I : Type} {eI : BitEncoding I} (s : Program I Bool eI BB) (dec : Program I ℕ eI NB)
    (bw : Program I (Option Word) eI oWB) (i : I) :
    (A.leafP s dec bw).run i = A.leafW (s.run i) (dec.run i) (bw.run i) := by
  simp only [leafP, optCaseE_run, Program.comp_run, Program.fanout_run, constant_run, firstOptionalValueForKey_run]
  rw [← lookup_eq_getElem?_idxOf]
  unfold leafW
  cases A.leafT.lookup (s.run i, dec.run i) with
  | none => rfl
  | some p =>
      simp only [ifProgram_run, eqOptProgram_run, Program.comp_run, projectFirst_run, projectSecond_run, constant_run]
      by_cases h : bw.run i = some p.1
      · simp [h]
      · simp [h]

/-! ## The fold over the strips of a chain -/

/-- **The tables of the node at an address**, at the shore of the context (the tables of the empty word off the
list). -/
def nodeP {I : Type} {eI : BitEncoding I} (ctx : Program I TCtx eI TCB) (a : Program I ℕ eI NB) :
    Program I (Tab × Tab) eI tabsB :=
  ifProgram (cShore ctx) (getDP a (cTabs ctx) (A.wrap true).idTabs) (getDP a (cTabs ctx) (A.wrap false).idTabs)

/-- Running the program `A.nodeP ctx a` on `i` returns `(ctx.run i).2.1.getD (a.run i) (A.wrap
(ctx.run i).1).idTabs`. -/
@[simp] theorem nodeP_run {I : Type} {eI : BitEncoding I} (ctx : Program I TCtx eI TCB) (a : Program I ℕ eI NB)
    (i : I) : (A.nodeP ctx a).run i = (ctx.run i).2.1.getD (a.run i) (A.wrap (ctx.run i).1).idTabs := by
  simp only [nodeP, ifProgram_run, cShore_run, getDP_run, cTabs_run]
  cases (ctx.run i).1 <;> rfl

/-- **One strip of a chain**: the symbol passed by the table of the word of the strip, in the direction of the
link. -/
def stripStepProgram : Program (ℕ × (StripLink × TCtx)) ℕ (prodBitEncoding NB (prodBitEncoding LinkB TCB)) NB :=
  let I := prodBitEncoding NB (prodBitEncoding LinkB TCB)
  let sym : Program (ℕ × (StripLink × TCtx)) ℕ I NB := projectFirst NB _
  let link : Program (ℕ × (StripLink × TCtx)) StripLink I LinkB := (projectFirst LinkB TCB).comp (projectSecond NB _)
  let ctx : Program (ℕ × (StripLink × TCtx)) TCtx I TCB := (projectSecond LinkB TCB).comp (projectSecond NB _)
  let e : Program (ℕ × (StripLink × TCtx)) ℕ I NB := (projectFirst NB _).comp link
  let fr : Program (ℕ × (StripLink × TCtx)) Bool I BB :=
    (projectSecond NB BB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp link))
  let node := A.nodeP ctx (tableAddrProgram.comp (e.fanout (cTbl ctx)))
  getDP sym (ifProgram fr ((projectFirst tabB tabB).comp node) ((projectSecond tabB tabB).comp node)) 0

/-- Running the program `A.stripStepProgram` on `(sym, (l, c))` returns `tabApply (A.stripTab c.1 c.2.1
(tableAddr c.2.2.1) l.1 l.2.2.2) sym`. -/
theorem stripStepProgram_run (sym : ℕ) (l : StripLink) (c : TCtx) :
    A.stripStepProgram.run (sym, (l, c)) = tabApply (A.stripTab c.1 c.2.1 (tableAddr c.2.2.1) l.1 l.2.2.2) sym := by
  obtain ⟨e, y, x, fr⟩ := l
  cases fr <;> simp only [stripStepProgram, getDP_run, ifProgram_run, nodeP_run, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, tableAddrProgram_run, cTbl_run, stripTab, tabApply]

/-- The bound of the size of the symbols of the tables of the empty word. -/
def idB : ℕ := 2 * Nat.size (max (A.wrap true).n (A.wrap false).n) + 1

/-- The bit size of a table application is bounded by the size of the tables and the automaton. -/
theorem tabApply_size_le (tabs : List (Tab × Tab)) (s : Bool) (a : ℕ) (fr : Bool) (sym : ℕ) :
    NB.size (tabApply (if fr then (tabs.getD a (A.wrap s).idTabs).1 else (tabs.getD a (A.wrap s).idTabs).2) sym) ≤
      tabsLB.size tabs + A.idB := by
  have hid : ∀ x ∈ tabOf (A.wrap s).n id, NB.size x ≤ A.idB := by
    intro x hx
    simp only [tabOf, List.map_id_fun, id_eq, List.mem_range] at hx
    have hx' : x ≤ max (A.wrap true).n (A.wrap false).n := by
      cases s
      · exact (Nat.le_of_lt hx).trans (le_max_right _ _)
      · exact (Nat.le_of_lt hx).trans (le_max_left _ _)
    rw [natBitEncoding_size_eq_natSize]
    unfold idB
    have := Nat.size_le_size hx'
    omega
  have hmem : ∀ p ∈ tabs, ∀ x ∈ p.1 ++ p.2, NB.size x ≤ tabsLB.size tabs := by
    intro p hp x hx
    have hp' : tabsB.size p ≤ tabsLB.size tabs := bitEncoding_size_le_listBitEncoding_size_of_mem tabsB tabs p hp
    have e : tabsB.size p = 2 * tabB.size p.1 + 1 + tabB.size p.2 := prodBitEncoding_size tabB tabB p
    rcases List.mem_append.mp hx with hx | hx
    · have : NB.size x ≤ tabB.size p.1 := bitEncoding_size_le_listBitEncoding_size_of_mem NB p.1 x hx
      omega
    · have : NB.size x ≤ tabB.size p.2 := bitEncoding_size_le_listBitEncoding_size_of_mem NB p.2 x hx
      omega
  have hall : ∀ x ∈ (if fr then (tabs.getD a (A.wrap s).idTabs).1 else (tabs.getD a (A.wrap s).idTabs).2),
      NB.size x ≤ tabsLB.size tabs + A.idB := by
    intro x hx
    rw [List.getD_eq_getElem?_getD] at hx
    cases ht : tabs[a]? with
    | none =>
        rw [ht] at hx
        have : x ∈ tabOf (A.wrap s).n id := by
          cases fr <;> simpa [WrapData.idTabs] using hx
        have := hid x this
        omega
    | some p =>
        rw [ht] at hx
        have hp : p ∈ tabs := List.mem_of_getElem? ht
        have : x ∈ p.1 ++ p.2 := by
          cases fr
          · exact List.mem_append_right _ (by simpa using hx)
          · exact List.mem_append_left _ (by simpa using hx)
        have := hmem p hp x this
        omega
  unfold tabApply
  rw [List.getD_eq_getElem?_getD]
  cases hx : (if fr then (tabs.getD a (A.wrap s).idTabs).1 else (tabs.getD a (A.wrap s).idTabs).2)[sym]? with
  | none =>
      simp only [Option.getD_none, natBitEncoding_size_eq_natSize, Nat.size_zero]
      unfold idB
      omega
  | some x => exact hall x (List.mem_of_getElem? hx)

/-- The state of the strip chain fold stays below a bound. -/
theorem chain_state_le (c : TCtx) : ∀ (xs : List (StripLink × TCtx)) (base : ℕ), (∀ x ∈ xs, x.2 = c) →
    NB.size (xs.foldl (fun s x => A.stripStepProgram.run (s, x)) base) ≤ max (NB.size base) (tabsLB.size c.2.1 + A.idB)
  | [], base, _ => le_max_left _ _
  | x :: xs, base, hx => by
      rw [List.foldl_cons]
      have h1 := chain_state_le c xs (A.stripStepProgram.run (base, x)) fun y hy => hx y (List.mem_cons_of_mem _ hy)
      have h2 : NB.size (A.stripStepProgram.run (base, x)) ≤ tabsLB.size c.2.1 + A.idB := by
        obtain ⟨l, c'⟩ := x
        have hc : c' = c := hx _ List.mem_cons_self
        subst hc
        rw [stripStepProgram_run]
        unfold stripTab
        exact A.tabApply_size_le _ _ _ _ _
      exact h1.trans (max_le (h2.trans (le_max_right _ _)) (le_max_right _ _))

/-- The constant of the cap of the fold over the strips. -/
def chainCapC : ℕ := A.idB + 2

/-- **The symbol of a chain of strips**: the fold over the strips, the last strip first. -/
def chainFromProgram : Program ((ℕ × List StripLink) × TCtx) ℕ
    (prodBitEncoding (prodBitEncoding NB (listBitEncoding LinkB)) TCB) NB :=
  let I := prodBitEncoding (prodBitEncoding NB (listBitEncoding LinkB)) TCB
  let base : Program ((ℕ × List StripLink) × TCtx) ℕ I NB := (projectFirst NB _).comp (projectFirst _ TCB)
  let links : Program ((ℕ × List StripLink) × TCtx) (List StripLink) I (listBitEncoding LinkB) :=
    (projectSecond NB _).comp (projectFirst _ TCB)
  let ctx : Program ((ℕ × List StripLink) × TCtx) TCtx I TCB := projectSecond _ TCB
  (boundedFold NB (prodBitEncoding LinkB TCB) A.stripStepProgram 0 A.chainCapC 1).comp
    (base.fanout ((attachRetainedToFramedList LinkB TCB).comp (((reverseFramedList LinkB).comp links).fanout ctx)))

/-- **The fold over the strips computes the symbol of the chain**, on every input. -/
theorem chainFromProgram_run (base : ℕ) (links : List StripLink) (c : TCtx) :
    A.chainFromProgram.run ((base, links), c) = A.chainFrom c.1 c.2.1 (tableAddr c.2.2.1) base links := by
  simp only [chainFromProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    attachRetainedToFramedList_run, reverseFramedList_run]
  rw [boundedFold_run]
  · rw [List.foldl_map]
    unfold chainFrom
    rw [← List.foldl_reverse]
    simp only [stripStepProgram_run]
  · intro consumed remaining hsplit
    rw [stateAfter]
    have hmem : ∀ x ∈ consumed, x.2 = c := by
      intro x hx
      have : x ∈ links.reverse.map (fun l => (l, c)) := by rw [hsplit]; exact List.mem_append_left _ hx
      obtain ⟨l, -, rfl⟩ := List.mem_map.mp this
      rfl
    have hb := A.chain_state_le c consumed base hmem
    have eN := prodBitEncoding_size NB (listBitEncoding (prodBitEncoding LinkB TCB))
      (base, links.reverse.map (fun l => (l, c)))
    dsimp only at eN
    generalize (prodBitEncoding NB (listBitEncoding (prodBitEncoding LinkB TCB))).size
      (base, links.reverse.map (fun l => (l, c))) = N at eN ⊢
    have e1 : A.chainCapC * (N + 1) ^ 1 = (A.idB + 2) * N + A.idB + 2 := by
      simp only [chainCapC, pow_one]
      ring
    rw [e1]
    cases consumed with
    | nil =>
        simp only [List.foldl_nil]
        have : (A.idB + 2) * N ≥ N := Nat.le_mul_of_pos_left N (by omega)
        omega
    | cons x xs =>
        have hx : x ∈ links.reverse.map (fun l => (l, c)) := by rw [hsplit]; exact List.mem_cons_self
        have hxc : x.2 = c := hmem x List.mem_cons_self
        have hs := bitEncoding_size_le_listBitEncoding_size_of_mem (prodBitEncoding LinkB TCB) _ x hx
        have ex : (prodBitEncoding LinkB TCB).size x = 2 * LinkB.size x.1 + 1 + TCB.size x.2 :=
          prodBitEncoding_size LinkB TCB x
        have ec : TCB.size c = 2 * BB.size c.1 + 1 +
            (2 * tabsLB.size c.2.1 + 1 + (prodBitEncoding tableB wIsB).size c.2.2) := by
          rw [prodBitEncoding_size, prodBitEncoding_size]
        rw [hxc] at ex
        have : (A.idB + 2) * N ≥ N := Nat.le_mul_of_pos_left N (by omega)
        omega

/-! ## The fold over the grafts -/

/-- The bound of the entries of the table of the COPY product. -/
def copyB : ℕ := (A.copyT.map fun t => t.foldr max 0).foldr max 0

/-- A table application is at most the maximum of the table. -/
theorem tabApply_le_foldr (t : Tab) (j : ℕ) : tabApply t j ≤ t.foldr max 0 := by
  unfold tabApply
  rw [List.getD_eq_getElem?_getD]
  cases h : t[j]? with
  | none => simp
  | some x => exact WrapData.le_foldr_max (List.mem_of_getElem? h)

/-- Every copy state is at most the copy bound. -/
theorem copy_le (i j : ℕ) : A.copy i j ≤ A.copyB := by
  unfold copy
  rw [List.getD_eq_getElem?_getD]
  cases h : A.copyT[i]? with
  | none => simp [tabApply]
  | some t =>
      exact (tabApply_le_foldr t j).trans
        (WrapData.le_foldr_max (List.mem_map.mpr ⟨t, List.mem_of_getElem? h, rfl⟩))

/-- **One graft**: the COPY product of the symbol of its chain with the symbol of the grafts after it. -/
def graftStepProgram : Program (ℕ × (GraftedDecoder × TCtx)) ℕ (prodBitEncoding NB (prodBitEncoding graftBits TCB)) NB :=
  let I := prodBitEncoding NB (prodBitEncoding graftBits TCB)
  let acc : Program (ℕ × (GraftedDecoder × TCtx)) ℕ I NB := projectFirst NB _
  let g : Program (ℕ × (GraftedDecoder × TCtx)) GraftTuple I gTB :=
    graftTupleProgram.comp ((projectFirst graftBits TCB).comp (projectSecond NB _))
  let ctx : Program (ℕ × (GraftedDecoder × TCtx)) TCtx I TCB := (projectSecond graftBits TCB).comp (projectSecond NB _)
  let rest : Program (ℕ × (GraftedDecoder × TCtx)) (List StripLink × ℕ × ℕ) I
      (prodBitEncoding (listBitEncoding LinkB) (prodBitEncoding NB NB)) :=
    (projectSecond NB _).comp ((projectSecond BB _).comp g)
  let links : Program (ℕ × (GraftedDecoder × TCtx)) (List StripLink) I (listBitEncoding LinkB) :=
    (projectFirst (listBitEncoding LinkB) _).comp rest
  let dec : Program (ℕ × (GraftedDecoder × TCtx)) ℕ I NB :=
    (projectFirst NB NB).comp ((projectSecond (listBitEncoding LinkB) _).comp rest)
  let input : Program (ℕ × (GraftedDecoder × TCtx)) ℕ I NB :=
    (projectSecond NB NB).comp ((projectSecond (listBitEncoding LinkB) _).comp rest)
  let bw : Program (ℕ × (GraftedDecoder × TCtx)) (Option Word) I oWB :=
    (portBWProgram A.typeB).comp (((tableAddrProgram.comp (input.fanout (cTbl ctx))).fanout
      (constant _ BB false)).fanout (cWins ctx))
  let chain : Program (ℕ × (GraftedDecoder × TCtx)) ℕ I NB :=
    A.chainFromProgram.comp (((A.leafP (cShore ctx) dec bw).fanout links).fanout ctx)
  getDP acc (getDP chain (constant _ (listBitEncoding tabB) A.copyT) []) 0

/-- Running the program `A.graftStepProgram` on `(acc, (g, c))` returns the value of `A.copy` given in the
statement. -/
theorem graftStepProgram_run (acc : ℕ) (g : GraftedDecoder) (c : TCtx) :
    A.graftStepProgram.run (acc, (g, c)) = A.copy (A.chainFrom c.1 c.2.1 (tableAddr c.2.2.1)
      (A.leafW c.1 g.decoder (portBW A.typeB c.2.2.2 (tableAddr c.2.2.1 g.input, false))) g.links) acc := by
  simp only [graftStepProgram, getDP_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    constant_run, graftTupleProgram_run, leafP_run, cShore_run, cTbl_run, cWins_run, portBWProgram_run,
    tableAddrProgram_run, chainFromProgram_run, graftTuple]
  rfl

/-- The state of the graft fold stays below a bound. -/
theorem grafts_state_le (c : TCtx) : ∀ (xs : List (GraftedDecoder × TCtx)) (base : ℕ),
    base ≤ max A.emptyS A.copyB →
    xs.foldl (fun s x => A.graftStepProgram.run (s, x)) base ≤ max A.emptyS A.copyB
  | [], _, h => h
  | x :: xs, base, _ => by
      rw [List.foldl_cons]
      apply grafts_state_le c xs
      obtain ⟨g, c'⟩ := x
      rw [graftStepProgram_run]
      exact (A.copy_le _ _).trans (le_max_right _ _)

/-- The constant of the cap of the fold over the grafts. -/
def graftsCapC : ℕ := 2 * Nat.size (max A.emptyS A.copyB) + 1

/-- **The symbol of the grafts**: the fold over the grafts, the last graft first. -/
def graftsFoldProgram : Program (List GraftedDecoder × TCtx) ℕ (prodBitEncoding (listBitEncoding graftBits) TCB) NB :=
  (boundedFold NB (prodBitEncoding graftBits TCB) A.graftStepProgram A.emptyS A.graftsCapC 0).comp
    ((constant _ NB A.emptyS).fanout ((attachRetainedToFramedList graftBits TCB).comp
      (((reverseFramedList graftBits).comp (projectFirst _ TCB)).fanout (projectSecond _ TCB))))

/-- **The fold over the grafts computes the symbol of the grafts**, on every input. -/
theorem graftsFoldProgram_run (gs : List GraftedDecoder) (c : TCtx) :
    A.graftsFoldProgram.run (gs, c) = gs.foldr (fun g acc => A.copy (A.chainFrom c.1 c.2.1 (tableAddr c.2.2.1)
      (A.leafW c.1 g.decoder (portBW A.typeB c.2.2.2 (tableAddr c.2.2.1 g.input, false))) g.links) acc) A.emptyS := by
  simp only [graftsFoldProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, constant_run,
    attachRetainedToFramedList_run, reverseFramedList_run]
  rw [boundedFold_run]
  · rw [List.foldl_map, ← List.foldl_reverse]
    simp only [graftStepProgram_run]
  · intro consumed remaining hsplit
    rw [stateAfter]
    have hmem : ∀ x ∈ consumed, x.2 = c := by
      intro x hx
      have : x ∈ gs.reverse.map (fun g => (g, c)) := by rw [hsplit]; exact List.mem_append_left _ hx
      obtain ⟨g, -, rfl⟩ := List.mem_map.mp this
      rfl
    have hb := A.grafts_state_le c consumed A.emptyS (le_max_left _ _)
    simp only [pow_zero, mul_one, graftsCapC]
    rw [natBitEncoding_size_eq_natSize]
    have := Nat.size_le_size hb
    omega

/-! ## The choice -/

/-- The bound of the symbols of the counit. -/
def cntB : ℕ := A.counitT.foldr max 0

/-- **The choice table of a shore**: the vacuum chosen for every symbol of a counit. -/
def chooseTab (vac : Bool → List ℕ) (s : Bool) : List (Option ℕ) :=
  (List.range (A.cntB + 1)).map fun i => (vac s).find? fun ω => A.range s ω i

/-- **The program of the choice of the vacuum of a root tree on the compressed drawing.** -/
def chooseP (vac : Bool → List ℕ) : Program (RootTree × Macro) (Option ℕ) (prodBitEncoding rootTreeBits MB)
    (optionBitEncoding NB) :=
  let I := prodBitEncoding rootTreeBits MB
  let t : Program (RootTree × Macro) TreeTuple I TTB := treeTupleProgram.comp (projectFirst _ MB)
  let s : Program (RootTree × Macro) Bool I BB := (projectFirst BB _).comp t
  let gs : Program (RootTree × Macro) (List GraftedDecoder) I (listBitEncoding graftBits) :=
    (projectSecond (listBitEncoding NB) _).comp ((projectSecond BB _).comp t)
  let ws : Program (RootTree × Macro) WordProgram I WPB := (projectFirst WPB _).comp (projectSecond rootTreeBits MB)
  let tbl : Program (RootTree × Macro) (List (ℕ × ℕ)) I tableB :=
    (projectFirst tableB _).comp ((projectSecond WPB _).comp (projectSecond rootTreeBits MB))
  let tabs : Program (RootTree × Macro) (List (Tab × Tab)) I tabsLB :=
    ifProgram s ((A.wrap true).wordTabsProgram.comp ws) ((A.wrap false).wordTabsProgram.comp ws)
  let wins : Program (RootTree × Macro) (List WInfo) I wIsB := (windowsProgram A.typeB).comp ws
  let ctx : Program (RootTree × Macro) TCtx I TCB := s.fanout (tabs.fanout (tbl.fanout wins))
  let root : Program (RootTree × Macro) ℕ I NB := getDP (A.graftsFoldProgram.comp (gs.fanout ctx)) (constant _ tabB A.counitT) 0
  ifProgram s (getDP root (constant _ (listBitEncoding (optionBitEncoding NB)) (A.chooseTab vac true)) none)
    (getDP root (constant _ (listBitEncoding (optionBitEncoding NB)) (A.chooseTab vac false)) none)

/-- Folding the grafts from the right, copying the chain symbol of each graft onto the accumulated
    symbol from the empty symbol, gives the graft symbol `graftsSym`. -/
theorem graftsFold_eq (ws : WordProgram) (tbl : List (ℕ × ℕ)) (s : Bool) (gs : List GraftedDecoder) :
    gs.foldr (fun g acc => A.copy (A.chainFrom s ((A.wrap s).wordTabs ws) (tableAddr tbl)
      (A.leafW s g.decoder (portBW A.typeB (windowsOf A.typeB ws) (tableAddr tbl g.input, false))) g.links) acc)
        A.emptyS = A.graftsSym s ws ((A.wrap s).wordTabs ws) (tableAddr tbl) gs := by
  unfold graftsSym chainSym
  congr 1
  funext g acc
  rw [leafW_windows]

/-- **The program of the choice computes the choice on the symbols**, for every tree and drawing. -/
theorem chooseProgram_run (vac : Bool → List ℕ) (t : RootTree) (m : Macro) :
    (A.chooseP vac).run (t, m) = A.chooseSym (vac t.shore) m.1 (tableAddr m.2.1) t := by
  have ht : (A.wrap t.shore).wordTabs m.1 = (if t.shore then (A.wrap true).wordTabs m.1
      else (A.wrap false).wordTabs m.1) := by
    cases t.shore <;> rfl
  have hroot : tabApply A.counitT (A.graftsSym t.shore m.1 ((A.wrap t.shore).wordTabs m.1) (tableAddr m.2.1)
      t.grafts) = A.rootSym m.1 (tableAddr m.2.1) t := rfl
  have hsym : ∀ x : ℕ, tabApply A.counitT x < A.cntB + 1 := fun x =>
    Nat.lt_succ_of_le (tabApply_le_foldr A.counitT x)
  have hch : ∀ (s : Bool) (x : ℕ), x < A.cntB + 1 →
      (A.chooseTab vac s).getD x none = (vac s).find? fun ω => A.range s ω x := by
    intro s x hx
    unfold chooseTab
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hx]
    rfl
  simp only [chooseP, ifProgram_run, getDP_run, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, constant_run, treeTupleProgram_run, graftsFoldProgram_run, WrapData.wordTabsProgram_run,
    windowsProgram_run, treeTuple]
  unfold chooseSym
  rw [← hroot]
  cases hs : t.shore
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← hch false _ (hsym _), ← A.graftsFold_eq m.1 m.2.1 false t.grafts]
    rfl
  · simp only [↓reduceIte]
    rw [← hch true _ (hsym _), ← A.graftsFold_eq m.1 m.2.1 true t.grafts]
    rfl

end RayTabs

end SymPlGH.Record.Direct.CoreProg
