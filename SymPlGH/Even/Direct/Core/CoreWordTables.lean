module

public import SymPlGH.Even.Direct.Core.CoreVertex
public import SymPlGH.Even.Direct.Compile.CompileProgramWindowsFold
public import SymPlGH.Even.Direct.WordCaps

/-!
# The maps of the words of a word program on a finite set of symbols

Lemma 14.22: a message passes a strip on a word letter by
letter, so on a finite set of symbols `0, …, n - 1` a word acts by the composite of the maps of its letters, the last
letter first (`wordMap`). The maps are kept as tables (`Tab`). On a word program every node has the table of its word
and the table of the dual word (`nodeTabs`): the empty word acts by the identity, a letter by its table, a
concatenation by the composite (the dual word of a concatenation is the concatenation of the duals in the other
order), and a dual node exchanges the two tables. One pass over the word program computes them (`wordTabs`,
`wordTabs_eq`), without expanding any word, and so does a program (`wordTabsProgram_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct.CoreProg

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold
open SymPlGH.Record SymPlGH.Record.Direct
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run wordNodeCodeProgram wordNodeCodeProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run isNatProgram isNatProgram_run optCaseE optCaseE_run boundedFold
  boundedFold_run)

/-! ## Tables -/

/-- A table of a map on the symbols: the image of every symbol, in order. -/
abbrev Tab := List ℕ

/-- The image of a symbol under a table (`0` off the table). -/
def tabApply (t : Tab) (j : ℕ) : ℕ := t.getD j 0

/-- The table of the composite: first `g`, then `f`. -/
def tabComp (f g : Tab) : Tab := g.map (tabApply f)

/-- The table of a map on the symbols below `n`. -/
def tabOf (n : ℕ) (F : ℕ → ℕ) : Tab := (List.range n).map F

/-- **The data of the letters**: the number of symbols and the tables of the letters that act; the other letters act
by the identity. -/
structure WrapData where
  n : ℕ
  tabs : List (Letter × Tab)

namespace WrapData

variable (W : WrapData)

/-- The table of a letter. -/
def wrapT (a : Letter) : Tab := (W.tabs.lookup a).getD (tabOf W.n id)

/-- The map of a letter. -/
def wrapFun (a : Letter) : ℕ → ℕ := tabApply (W.wrapT a)

/-- **The map of a word**: the maps of its letters, the last letter first. -/
def wordMap (Y : Word) : ℕ → ℕ := Y.foldr (fun a f => W.wrapFun a ∘ f) id

/-- The tables of a word and of its dual word. -/
def tabsOf (Y : Word) : Tab × Tab := (tabOf W.n (W.wordMap Y), tabOf W.n (W.wordMap (WordNode.dualWord Y)))

/-- The tables of the empty word. -/
def idTabs : Tab × Tab := (tabOf W.n id, tabOf W.n id)

/-- **The tables of a node** from the tables of the earlier nodes. -/
def nodeTabs (acc : List (Tab × Tab)) : WordNode ℕ ℕ → Tab × Tab
  | .empty => W.idTabs
  | .letter a o => (W.wrapT (a,o), W.wrapT (a,!o))
  | .cat x y => (tabComp (acc.getD x W.idTabs).1 (acc.getD y W.idTabs).1,
      tabComp (acc.getD y W.idTabs).2 (acc.getD x W.idTabs).2)
  | .dual x => ((acc.getD x W.idTabs).2, (acc.getD x W.idTabs).1)

/-- **The tables of all nodes of a word program**, by one pass. -/
def wordTabs (ws : WordProgram) : List (Tab × Tab) := ws.foldl (fun acc w => acc ++ [W.nodeTabs acc w]) []

/-- The tables of the letters act on the symbols. -/
def Valid : Prop := ∀ a, (W.wrapT a).length = W.n ∧ ∀ j ∈ W.wrapT a, j < W.n

end WrapData

/-! ## The tables of the words -/

namespace WrapData

variable (W : WrapData)

/-- The table of a function on the first `n` symbols applies it below `n`. -/
theorem tabOf_apply {F : ℕ → ℕ} {j : ℕ} (hj : j < W.n) : tabApply (tabOf W.n F) j = F j := by
  simp [tabApply, tabOf, List.getD_eq_getElem?_getD, hj]

/-- The wrap function of a valid automaton stays below the number of symbols. -/
theorem wrapFun_lt (hv : W.Valid) (a : Letter) {j : ℕ} (hj : j < W.n) : W.wrapFun a j < W.n := by
  unfold wrapFun tabApply
  rw [List.getD_eq_getElem?_getD]
  have hl := (hv a).1
  rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
  exact (hv a).2 _ (List.getElem_mem _)

/-- The word map of a valid automaton stays below the number of symbols. -/
theorem wordMap_lt (hv : W.Valid) : ∀ (Y : Word) {j : ℕ}, j < W.n → W.wordMap Y j < W.n
  | [], _, hj => hj
  | a :: Y, j, hj => by
      simp only [wordMap, List.foldr_cons, Function.comp_apply]
      exact W.wrapFun_lt hv a (wordMap_lt hv Y hj)

/-- The word map of a concatenation is the composite of the word maps. -/
theorem wordMap_append (U V : Word) : W.wordMap (U ++ V) = W.wordMap U ∘ W.wordMap V := by
  unfold wordMap
  rw [List.foldr_append]
  induction U with
  | nil => rfl
  | cons a U ih =>
      simp only [List.foldr_cons]
      rw [ih]
      rfl

/-- The table of the word map of one letter is the wrap table of the letter. -/
theorem tabOf_wrap (hv : W.Valid) (a : Letter) : tabOf W.n (W.wordMap [a]) = W.wrapT a := by
  apply List.ext_getElem
  · simp [tabOf, (hv a).1]
  · intro i h1 h2
    simp only [tabOf, List.getElem_map, List.getElem_range, wordMap, List.foldr_cons, List.foldr_nil,
      Function.comp_apply, id, wrapFun, tabApply, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem h2, Option.getD_some]

/-- Composing the tables of two word maps gives the table of the word map of the concatenation. -/
theorem tabComp_tabOf (hv : W.Valid) (U V : Word) :
    tabComp (tabOf W.n (W.wordMap U)) (tabOf W.n (W.wordMap V)) = tabOf W.n (W.wordMap (U ++ V)) := by
  rw [W.wordMap_append]
  simp only [tabComp, tabOf, List.map_map]
  apply List.map_congr_left
  intro j hj
  simp only [Function.comp_apply]
  exact W.tabOf_apply (W.wordMap_lt hv V (List.mem_range.mp hj))

/-- The identity tables are the tables of the empty word. -/
theorem idTabs_eq : W.idTabs = W.tabsOf [] := by
  simp [idTabs, tabsOf, wordMap, WordNode.dualWord]

/-- The tables at an index are the tables of the word there. -/
theorem getD_tabs (words : List Word) (x : ℕ) :
    (words.map W.tabsOf).getD x W.idTabs = W.tabsOf (words.getD x []) := by
  rw [W.idTabs_eq, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases words[x]? <;> rfl

/-- The node tables on the tables of words are the tables of the read word. -/
theorem nodeTabs_eq (hv : W.Valid) (words : List Word) (w : WordNode ℕ ℕ) :
    W.nodeTabs (words.map W.tabsOf) w = W.tabsOf (w.read fun i => words.getD i []) := by
  cases w with
  | empty => rw [nodeTabs, W.idTabs_eq]; rfl
  | letter a o =>
      have hd : WordNode.dualWord [((a, o) : Letter)] = [(a, !o)] := by simp [WordNode.dualWord]
      simp only [nodeTabs, WordNode.read, tabsOf]
      rw [hd, W.tabOf_wrap hv, W.tabOf_wrap hv]
  | cat x y =>
      simp only [nodeTabs, W.getD_tabs, WordNode.read, tabsOf, WordNode.dualWord_append]
      rw [W.tabComp_tabOf hv, W.tabComp_tabOf hv]
  | dual x =>
      simp only [nodeTabs, W.getD_tabs, WordNode.read, tabsOf, dualWord_dualWord]

/-- Folding the node tables computes the tables of the words of the program. -/
theorem foldl_tabs (hv : W.Valid) : ∀ (ws : WordProgram) (words : List Word),
    ws.foldl (fun acc w => acc ++ [W.nodeTabs acc w]) (words.map W.tabsOf) =
      (WordProgram.readsFrom words ws).map W.tabsOf
  | [], _ => rfl
  | w :: ws, words => by
      rw [List.foldl_cons, W.nodeTabs_eq hv, ← List.map_singleton, ← List.map_append]
      exact foldl_tabs hv ws _

/-- **The tables of the nodes are the tables of their words**, for valid letter tables. -/
theorem wordTabs_eq (hv : W.Valid) (ws : WordProgram) : W.wordTabs ws = ws.reads.map W.tabsOf := by
  have := W.foldl_tabs hv ws []
  simpa [wordTabs, WordProgram.reads] using this

end WrapData

/-! ## The pass of the tables as a program -/

/-- The encoding of a table. -/
abbrev tabB : BitEncoding Tab := listBitEncoding NB
/-- The encoding of the two tables of a node. -/
abbrev tabsB : BitEncoding (Tab × Tab) := prodBitEncoding tabB tabB
/-- The encoding of the tables of the nodes. -/
abbrev tabsLB : BitEncoding (List (Tab × Tab)) := listBitEncoding tabsB

section Prog

variable {I : Type} {eI : BitEncoding I}

/-- The table of the composite of two tables. -/
def tabCompProgram (f g : Program I Tab eI tabB) : Program I Tab eI tabB :=
  (mapFramedList ((selectFramedListGetD NB 0).comp ((projectFirst NB tabB).fanout (projectSecond NB tabB)))).comp
    ((attachRetainedToFramedList NB tabB).comp (g.fanout f))

/-- Running the program `tabCompProgram f g` on `i` returns `tabComp (f.run i) (g.run i)`. -/
@[simp] theorem tabCompProgram_run (f g : Program I Tab eI tabB) (i : I) : (tabCompProgram f g).run i = tabComp (f.run i) (g.run i) := by
  simp [tabCompProgram, tabComp, tabApply, selectFramedListGetD_run, List.getD_eq_getElem?_getD]

end Prog

namespace WrapData

variable (W : WrapData)

/-- Looking up is reading at the index of the key. -/
theorem lookup_eq_idx (l : List (Letter × Tab)) (a : Letter) :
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

/-- **The table of a letter**, by a lookup in the tables of the letters. -/
def wrapTP {I : Type} {eI : BitEncoding I} (a : Program I Letter eI (prodBitEncoding NB BB)) : Program I Tab eI tabB :=
  optCaseE ((firstOptionalValueForKey (prodBitEncoding NB BB) tabB).comp (a.fanout
      ((constant _ (listBitEncoding (prodBitEncoding NB BB)) (W.tabs.map Prod.fst)).fanout
        (constant _ (listBitEncoding tabB) (W.tabs.map Prod.snd)))))
    (projectFirst tabB eI) (constant _ tabB (tabOf W.n id))

/-- Running the program `W.wrapTP a` on `i` returns `W.wrapT (a.run i)`. -/
@[simp] theorem wrapTP_run {I : Type} {eI : BitEncoding I} (a : Program I Letter eI (prodBitEncoding NB BB)) (i : I) :
    (W.wrapTP a).run i = W.wrapT (a.run i) := by
  simp only [wrapTP, optCaseE_run, Program.comp_run, Program.fanout_run, constant_run,
    firstOptionalValueForKey_run, wrapT]
  rw [lookup_eq_idx]
  cases (W.tabs.map Prod.snd)[(W.tabs.map Prod.fst).idxOf (a.run i)]? <;> rfl

/-- The step of the pass of the tables: the tables of the next node from those of the earlier nodes. -/
def tabsStepProgram : Program (List (Tab × Tab) × WordNode ℕ ℕ) (List (Tab × Tab)) (prodBitEncoding tabsLB wordNodeBits) tabsLB :=
  let acc : Program (List (Tab × Tab) × WordNode ℕ ℕ) (List (Tab × Tab)) (prodBitEncoding tabsLB wordNodeBits) tabsLB :=
    projectFirst tabsLB wordNodeBits
  let code : Program (List (Tab × Tab) × WordNode ℕ ℕ) (ℕ × ℕ × ℕ) (prodBitEncoding tabsLB wordNodeBits)
      (prodBitEncoding NB (prodBitEncoding NB NB)) :=
    wordNodeCodeProgram.comp (projectSecond tabsLB wordNodeBits)
  let tag := (projectFirst NB _).comp code
  let x := (projectFirst NB NB).comp ((projectSecond NB _).comp code)
  let y := (projectSecond NB NB).comp ((projectSecond NB _).comp code)
  let at_ := fun (j : Program (List (Tab × Tab) × WordNode ℕ ℕ) ℕ (prodBitEncoding tabsLB wordNodeBits) NB) =>
    getDP j acc W.idTabs
  let fst := fun (p : Program (List (Tab × Tab) × WordNode ℕ ℕ) (Tab × Tab) (prodBitEncoding tabsLB wordNodeBits) tabsB) =>
    (projectFirst tabB tabB).comp p
  let snd := fun (p : Program (List (Tab × Tab) × WordNode ℕ ℕ) (Tab × Tab) (prodBitEncoding tabsLB wordNodeBits) tabsB) =>
    (projectSecond tabB tabB).comp p
  let letter := fun (o : Bool) => (W.wrapTP (x.fanout (constant _ BB o))).fanout (W.wrapTP (x.fanout (constant _ BB !o)))
  let node : Program (List (Tab × Tab) × WordNode ℕ ℕ) (Tab × Tab) (prodBitEncoding tabsLB wordNodeBits) tabsB :=
    ifProgram (isNatProgram tag 1) (letter false) (ifProgram (isNatProgram tag 2) (letter true)
      (ifProgram (isNatProgram tag 3) ((tabCompProgram (fst (at_ x)) (fst (at_ y))).fanout (tabCompProgram (snd (at_ y)) (snd (at_ x))))
        (ifProgram (isNatProgram tag 4) ((snd (at_ x)).fanout (fst (at_ x))) (constant _ tabsB W.idTabs))))
  (appendFramedList tabsB).comp (acc.fanout ((singletonFramedList tabsB).comp node))

/-- Running the program `W.tabsStepProgram` on `(acc, w)` returns `acc ++ [W.nodeTabs acc w]`. -/
theorem tabsStepProgram_run (acc : List (Tab × Tab)) (w : WordNode ℕ ℕ) :
    W.tabsStepProgram.run (acc, w) = acc ++ [W.nodeTabs acc w] := by
  simp only [tabsStepProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    appendFramedList_run, singletonFramedList_run, wordNodeCodeProgram_run]
  congr 2
  rcases w with _ | ⟨a, _ | _⟩ | ⟨x, y⟩ | x <;>
    simp [nodeTabs, wordNodeCode, isNatProgram_run, getDP_run, constant_run, List.getD_eq_getElem?_getD]

/-! ## The bound of the tables -/

/-- The bound of the lengths of the tables. -/
def lenB : ℕ := max W.n ((W.tabs.map fun p => p.2.length).foldr max 0)

/-- The bound of the entries of the tables. -/
def entB : ℕ := max W.n ((W.tabs.map fun p => p.2.foldr max 0).foldr max 0)

/-- A table of bounded length and entries. -/
def TabOK (t : Tab) : Prop := t.length ≤ W.lenB ∧ ∀ x ∈ t, x ≤ W.entB

/-- Every member of a list of naturals is at most its maximum. -/
theorem le_foldr_max {L : List ℕ} {x : ℕ} (h : x ∈ L) : x ≤ L.foldr max 0 := by
  induction L with
  | nil => exact absurd h List.not_mem_nil
  | cons a L ih =>
      rcases List.mem_cons.mp h with rfl | h
      · exact le_max_left _ _
      · exact (ih h).trans (le_max_right _ _)

/-- The identity table is admissible. -/
theorem tabOf_id_ok : W.TabOK (tabOf W.n id) := by
  refine ⟨?_, fun x hx => ?_⟩
  · simp only [tabOf, List.length_map, List.length_range, lenB]
    exact le_max_left _ _
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact (Nat.le_of_lt (List.mem_range.mp hy)).trans (le_max_left _ _)

/-- A successful lookup comes from an entry of the table. -/
theorem mem_of_lookup_some : ∀ {l : List (Letter × Tab)} {a : Letter} {t : Tab}, l.lookup a = some t → (a, t) ∈ l
  | [], _, _, h => by simp [List.lookup] at h
  | (k, v) :: l, a, t, h => by
      simp only [List.lookup] at h
      split at h
      · rename_i hk
        simp only [Option.some.injEq] at h
        subst h
        simp only [beq_iff_eq] at hk
        subst hk
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_of_lookup_some h)

/-- The wrap table of a letter is admissible. -/
theorem wrapT_ok (a : Letter) : W.TabOK (W.wrapT a) := by
  unfold wrapT
  cases h : W.tabs.lookup a with
  | none => exact W.tabOf_id_ok
  | some t =>
      have hm : (a, t) ∈ W.tabs := mem_of_lookup_some h
      simp only [Option.getD_some]
      refine ⟨?_, fun x hx => ?_⟩
      · exact (le_foldr_max (L := W.tabs.map fun p => p.2.length)
          (List.mem_map.mpr ⟨(a,t), hm, rfl⟩)).trans (le_max_right _ _)
      · exact (le_foldr_max hx).trans ((le_foldr_max (L := W.tabs.map fun p => p.2.foldr max 0)
          (List.mem_map.mpr ⟨(a,t), hm, rfl⟩)).trans (le_max_right _ _))

/-- The composite of admissible tables is admissible. -/
theorem tabComp_ok {f g : Tab} (hf : W.TabOK f) (hg : W.TabOK g) : W.TabOK (tabComp f g) := by
  refine ⟨by simpa [tabComp] using hg.1, fun x hx => ?_⟩
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
  unfold tabApply
  rw [List.getD_eq_getElem?_getD]
  cases hj : f[j]? with
  | none => simp
  | some v => exact hf.2 v (List.mem_of_getElem? hj)

/-- The node tables on admissible tables are admissible. -/
theorem nodeTabs_ok (acc : List (Tab × Tab)) (hacc : ∀ p ∈ acc, W.TabOK p.1 ∧ W.TabOK p.2) (w : WordNode ℕ ℕ) :
    W.TabOK (W.nodeTabs acc w).1 ∧ W.TabOK (W.nodeTabs acc w).2 := by
  have hget : ∀ x, W.TabOK (acc.getD x W.idTabs).1 ∧ W.TabOK (acc.getD x W.idTabs).2 := by
    intro x
    rw [List.getD_eq_getElem?_getD]
    cases hx : acc[x]? with
    | none => exact ⟨W.tabOf_id_ok, W.tabOf_id_ok⟩
    | some p => exact hacc p (List.mem_of_getElem? hx)
  cases w with
  | empty => exact ⟨W.tabOf_id_ok, W.tabOf_id_ok⟩
  | letter a o => exact ⟨W.wrapT_ok _, W.wrapT_ok _⟩
  | cat x y => exact ⟨W.tabComp_ok (hget x).1 (hget y).1, W.tabComp_ok (hget y).2 (hget x).2⟩
  | dual x => exact ⟨(hget x).2, (hget x).1⟩

/-- Folding the node tables keeps all tables admissible. -/
theorem tabs_ok : ∀ (ws : WordProgram) (acc : List (Tab × Tab)), (∀ p ∈ acc, W.TabOK p.1 ∧ W.TabOK p.2) →
    (∀ p ∈ ws.foldl (fun acc w => acc ++ [W.nodeTabs acc w]) acc, W.TabOK p.1 ∧ W.TabOK p.2) ∧
      (ws.foldl (fun acc w => acc ++ [W.nodeTabs acc w]) acc).length = acc.length + ws.length
  | [], _, h => ⟨h, by simp⟩
  | w :: ws, acc, h => by
      rw [List.foldl_cons]
      have h' : ∀ p ∈ acc ++ [W.nodeTabs acc w], W.TabOK p.1 ∧ W.TabOK p.2 := by
        intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · exact h p hp
        · rw [List.mem_singleton.mp hp]; exact W.nodeTabs_ok acc h w
      obtain ⟨h1, h2⟩ := tabs_ok ws _ h'
      exact ⟨h1, by rw [h2]; simp; omega⟩

/-- An admissible table has bounded bit size. -/
theorem tab_size_le {t : Tab} (h : W.TabOK t) : tabB.size t ≤ 2 * (W.lenB * (Nat.size W.entB + 1) + 1) := by
  have : tabB.size t ≤ 2 * (t.length * (Nat.size W.entB + 1) + 1) :=
    listBitEncoding_size_le NB t (Nat.size W.entB) fun x hx => by
      rw [natBitEncoding_size_eq_natSize]
      exact Nat.size_le_size (h.2 x hx)
  have hm : t.length * (Nat.size W.entB + 1) ≤ W.lenB * (Nat.size W.entB + 1) := Nat.mul_le_mul_right _ h.1
  omega

/-- The bound of the size of the two tables of a node. -/
def tabQ : ℕ := 2 * (2 * (W.lenB * (Nat.size W.entB + 1) + 1)) + 1 + 2 * (W.lenB * (Nat.size W.entB + 1) + 1)

/-- The constant of the cap of the pass of the tables. -/
def tabsCapC : ℕ := 2 * (W.tabQ + 1) + 4

/-- **The tables of the nodes of a word program**, by a bounded fold. -/
def wordTabsProgram : Program WordProgram (List (Tab × Tab)) (listBitEncoding wordNodeBits) tabsLB :=
  (boundedFold tabsLB wordNodeBits W.tabsStepProgram [] W.tabsCapC 1).comp
    ((constant _ tabsLB []).fanout (Program.identity _))

/-- Folding the table step program is folding the node tables. -/
theorem tabsStep_foldl : ∀ (ws : WordProgram) (acc : List (Tab × Tab)),
    ws.foldl (fun s x => W.tabsStepProgram.run (s,x)) acc = ws.foldl (fun acc w => acc ++ [W.nodeTabs acc w]) acc
  | [], _ => rfl
  | w :: ws, acc => by
      rw [List.foldl_cons, List.foldl_cons, tabsStepProgram_run]
      exact tabsStep_foldl ws _

/-- **The pass of the tables computes the tables of all nodes** on every word program. -/
theorem wordTabsProgram_run (ws : WordProgram) : W.wordTabsProgram.run ws = W.wordTabs ws := by
  simp only [wordTabsProgram, Program.comp_run, Program.fanout_run, constant_run, Program.identity_run]
  rw [boundedFold_run, W.tabsStep_foldl]
  · rfl
  intro consumed remaining hsplit
  rw [stateAfter, W.tabsStep_foldl]
  obtain ⟨hok, hlen⟩ := W.tabs_ok consumed [] (by simp)
  have hn : ws.length ≤ (prodBitEncoding tabsLB (listBitEncoding wordNodeBits)).size ([], ws) := by
    have e := prodBitEncoding_size tabsLB (listBitEncoding wordNodeBits) ([], ws)
    have : ws.length ≤ (listBitEncoding wordNodeBits).size ws := length_le_listBitEncodingSize wordNodeBits ws
    dsimp only at e
    omega
  generalize (prodBitEncoding tabsLB (listBitEncoding wordNodeBits)).size ([], ws) = n at hn ⊢
  generalize hst : consumed.foldl (fun acc w => acc ++ [W.nodeTabs acc w]) [] = st at hok hlen ⊢
  have hP : ∀ p ∈ st, tabsB.size p ≤ W.tabQ := by
    intro p hp
    obtain ⟨h1, h2⟩ := hok p hp
    have e : tabsB.size p = 2 * tabB.size p.1 + 1 + tabB.size p.2 := prodBitEncoding_size tabB tabB p
    have := W.tab_size_le h1
    have := W.tab_size_le h2
    unfold tabQ
    omega
  have hs : tabsLB.size st ≤ 2 * (st.length * (W.tabQ + 1) + 1) := listBitEncoding_size_le tabsB st _ hP
  have hc : consumed.length ≤ ws.length := by rw [hsplit]; simp
  simp only [List.length_nil, Nat.zero_add] at hlen
  have hm : st.length * (W.tabQ + 1) ≤ n * (W.tabQ + 1) := Nat.mul_le_mul_right _ (by omega)
  have e1 : W.tabsCapC * (n + 1) ^ 1 = 2 * (n * (W.tabQ + 1)) + 2 * (W.tabQ + 1) + 4 * n + 4 := by
    simp only [tabsCapC, pow_one]
    ring
  rw [e1]
  omega

end WrapData

end SymPlGH.Record.Direct.CoreProg
