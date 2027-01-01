module

public import SymPlGH.Even.Direct.Core.CoreFuseData

/-!
# The words and addresses of the fusion, read off finite data

Lemma 14.23: the fusion of a disk writes, after the word program
of the drawing, the atoms of the currents of the vacua and the concatenated word of every key: the dual of a word, the
input and output words of the transport of a current through the word of a crossing entry, the type of the adjoint of a
product of two currents, and the word of a row (`ReplayTable.FoldedExtraction.fuseMore`); the fusion reads these words
at their addresses (`fuseAddrsOf`, `fusePA`, `fuseRowAddr`). All of it is read off finite data: the keys as codes of
numbers (`keyCode`, injective), the crossing list of a key from its code (`listOfCode`), the transport of a current
through the word of an entry from the tables of the transports through the words of the program with its atoms
(`trOf`, `trOf_eq`), and the addresses of the words in closed form (`listAddrs`). The context of a fusion collects the
length of the program, the codes of the keys, the addresses of their words, the crossing entries with their addresses,
the tables, the ribbon table and the lengths of the words of the program with its atoms (`FCtx`, `fuseCtx`), so that
it reads which words of the crossing entries are empty (`emptyAt_iff`); on a drawing whose ribbons of the disk carry
old words (`FuseCtxOK`) it gives the addresses, the port addresses, the row addresses and the written words of the
fusion (`addrs_eq`, `pa_eq`, `rowAddr_eq`, `fuseMoreTab_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct.CoreProg

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record SymPlGH.Record.Direct
open SymPlGH.Record.Direct.CompileProg (tableAddr)

/-! ## Keys as codes -/

/-- The code of a key: a tag and three numbers. -/
abbrev KeyCode := ℕ × (ℕ × (ℕ × ℕ))

/-- The number of a flag. -/
def bitN (b : Bool) : ℕ := if b then 1 else 0

/-- **The code of a key of a word of the fusion.** -/
def keyCode : FuseWordKey → KeyCode
  | .dualOf a => (0, a, 0, 0)
  | .cut c M => (1, c.1, bitN c.2, M)
  | .whole c M => (2, c.1, bitN c.2, M)
  | .prod L R => (3, L, R, 0)
  | .row i => (4, i, 0, 0)

/-- The key of a code. -/
def keyOfCode (k : KeyCode) : FuseWordKey :=
  match k.1 with
  | 0 => .dualOf k.2.1
  | 1 => .cut (k.2.1, decide (k.2.2.1 = 1)) k.2.2.2
  | 2 => .whole (k.2.1, decide (k.2.2.1 = 1)) k.2.2.2
  | 3 => .prod k.2.1 k.2.2.1
  | _ => .row k.2.1

/-- Decoding the code of a word key gives the key. -/
theorem keyOfCode_keyCode (k : FuseWordKey) : keyOfCode (keyCode k) = k := by
  cases k with
  | dualOf a => rfl
  | cut c M =>
      obtain ⟨a, b⟩ := c
      cases b <;> rfl
  | whole c M =>
      obtain ⟨a, b⟩ := c
      cases b <;> rfl
  | prod L R => rfl
  | row i => rfl

/-- The code of word keys is injective. -/
theorem keyCode_injective : Function.Injective keyCode :=
  Function.LeftInverse.injective keyOfCode_keyCode

/-! ## The crossing lists of the keys -/

/-- The codes of the keys of the fusion. -/
def keyCodesOf (n : ℕ) (vl rs : List ℕ) (nrows : ℕ) : List KeyCode := (fuseKeys n vl rs nrows).map keyCode

/-- **The crossing list of a key code**, the transport through the word of an entry read by `trE` and the product
letters by `prod`. -/
def listOfCode (n : ℕ) (vl : List ℕ) (rows : List (List (ℕ × Bool))) (trE : ℕ × Bool → ℕ → ℕ) (prod : ℕ → ℕ → ℕ)
    (k : KeyCode) : List (ℕ × Bool) :=
  match k.1 with
  | 0 => [(k.2.1, true)]
  | 1 => [(k.2.1, decide (k.2.2.1 = 1)), (atomAddr n vl k.2.2.2, false)]
  | 2 => [(atomAddr n vl (trE (k.2.1, decide (k.2.2.1 = 1)) k.2.2.2), false), (k.2.1, decide (k.2.2.1 = 1))]
  | 3 => [(atomAddr n vl (prod k.2.2.1 k.2.1), false), (atomAddr n vl k.2.1, true), (atomAddr n vl k.2.2.1, true)]
  | _ => rows.getD k.2.1 []

/-- A whole key of the fusion comes from an entry and a vacuum letter. -/
theorem mem_fuseKeys_whole {n : ℕ} {vl rs : List ℕ} {nrows : ℕ} {c : ℕ × Bool} {M : ℕ}
    (h : FuseWordKey.whole c M ∈ fuseKeys n vl rs nrows) : c ∈ fuseEntries n vl rs ∧ M ∈ vl := by
  simp only [fuseKeys, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
    or_false] at h
  rcases h with ((⟨c', _, e⟩ | ⟨c', hc', M', hM', e⟩) | ⟨L, _, R, _, e⟩) | ⟨i, _, e⟩
  · cases e
  · rcases e with e | e
    · cases e
    · cases e
      exact ⟨hc', hM'⟩
  · cases e
  · cases e

/-- A product key of the fusion comes from two vacuum letters. -/
theorem mem_fuseKeys_prod {n : ℕ} {vl rs : List ℕ} {nrows : ℕ} {L R : ℕ}
    (h : FuseWordKey.prod L R ∈ fuseKeys n vl rs nrows) : L ∈ vl ∧ R ∈ vl := by
  simp only [fuseKeys, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
    or_false] at h
  rcases h with ((⟨c', _, e⟩ | ⟨c', _, M', _, e⟩) | ⟨L', hL, R', hR, e⟩) | ⟨i, _, e⟩
  · cases e
  · rcases e with e | e <;> cases e
  · cases e
    exact ⟨hL, hR⟩
  · cases e

section Lists

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} (X : T.FoldedExtraction)

/-- Decoding the code of a key gives its word list, given correct transport and product tables. -/
theorem listOfCode_keyCode (w : ℕ → Word) (n : ℕ) (vl : List ℕ) (rows : List (List (ℕ × Bool)))
    (trE : ℕ × Bool → ℕ → ℕ) (prod : ℕ → ℕ → ℕ) (k : FuseWordKey)
    (htr : ∀ c M, k = .whole c M → trE c M = X.transported (portWord w c) M)
    (hpr : ∀ L R, k = .prod L R → prod R L = X.productLetter R L) :
    listOfCode n vl rows trE prod (keyCode k) = X.fuseKeyList w n vl rows k := by
  cases k with
  | dualOf a => rfl
  | cut c M =>
      obtain ⟨a, b⟩ := c
      cases b <;> rfl
  | whole c M =>
      obtain ⟨a, b⟩ := c
      have e := htr (a, b) M rfl
      cases b <;> simp [listOfCode, keyCode, ReplayTable.FoldedExtraction.fuseKeyList, bitN, e]
  | prod L R => simp [listOfCode, keyCode, ReplayTable.FoldedExtraction.fuseKeyList, hpr L R rfl]
  | row i => rfl

/-- **The crossing lists of the keys, read off their codes.** -/
theorem fuseLists_eq (ws : WordProgram) (vl rs : List ℕ) (rows : List (List (ℕ × Bool)))
    (trE : ℕ × Bool → ℕ → ℕ) (prod : ℕ → ℕ → ℕ)
    (htr : ∀ c ∈ fuseEntries ws.length vl rs, ∀ M ∈ vl,
      trE c M = X.transported (portWord (ws ++ fuseAtoms vl).word c) M)
    (hpr : ∀ L ∈ vl, ∀ R ∈ vl, prod R L = X.productLetter R L) :
    (keyCodesOf ws.length vl rs rows.length).map (listOfCode ws.length vl rows trE prod) =
      X.fuseLists ws vl rs rows := by
  unfold keyCodesOf ReplayTable.FoldedExtraction.fuseLists
  rw [List.map_map]
  apply List.map_congr_left
  intro k hk
  refine listOfCode_keyCode X _ _ _ _ _ _ k (fun c M e => ?_) (fun L R e => ?_)
  · subst e
    obtain ⟨hc, hM⟩ := mem_fuseKeys_whole hk
    exact htr c hc M hM
  · subst e
    obtain ⟨hL, hR⟩ := mem_fuseKeys_prod hk
    exact hpr L hL R hR

end Lists

/-! ## The addresses of the words of the keys -/

/-- The addresses of the written words of the lists after `n₀` nodes, in order. -/
def listAddrs (n₀ : ℕ) (lists : List (List (ℕ × Bool))) : List ℕ :=
  lists.mapIdx fun i ξ => n₀ + seqOffset lists i + dualCount ξ + ξ.length

/-- The address of the `k`-th list is its crossing sequence address. -/
theorem listAddrs_getD (n₀ : ℕ) (lists : List (List (ℕ × Bool))) (k : ℕ) :
    (listAddrs n₀ lists).getD k 0 = crossSeqAddress id n₀ lists k := by
  rw [crossSeqAddress_eq]
  by_cases hk : k < lists.length
  · simp only [hk, ↓reduceIte, listAddrs, List.getD_eq_getElem?_getD, List.getElem?_mapIdx,
      List.getElem?_eq_getElem hk, Option.map_some, Option.getD_some]
  · have hk' : (listAddrs n₀ lists).length ≤ k := by simp [listAddrs]; omega
    simp only [hk, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_eq_none hk', Option.getD_none]

/-! ## The context of a fusion -/

/-- **The context of a fusion**: the length of the program, the codes of the keys, the addresses of their words, the
crossing entries with the addresses of their words, the tables of the transports through the words of the program with
its atoms, the ribbon table, and the lengths of the words of the program with its atoms. -/
abbrev FCtx :=
  ℕ × (List KeyCode × (List ℕ × (List (ℕ × (ℕ × Bool)) × (List (Tab × Tab) × (List (ℕ × ℕ) × List ℕ)))))

namespace FCtx

variable (c : FCtx)

/-- The address of the word of a key code. -/
def keyAddr (k : KeyCode) : ℕ := c.2.2.1.getD (c.2.1.idxOf k) 0

/-- The address of the word of a crossing entry. -/
def crossAddr (e : ℕ × Bool) : ℕ := if e.2 then c.keyAddr (0, e.1, 0, 0) else e.1

/-- The crossing entry of an address. -/
def entryOf (x : ℕ) : ℕ × Bool := (c.2.2.2.1.lookup x).getD (0, false)

/-- The address of the word of a ribbon. -/
def address (e : ℕ) : ℕ := tableAddr c.2.2.2.2.2.1 e

/-- **Whether the word of the entry of an address is empty**, read off the lengths of the words. -/
def emptyAt (x : ℕ) : Bool := decide (c.2.2.2.2.2.2.getD (c.entryOf x).1 0 = 0)

/-- The address of the word of a port. -/
def pa (q : ℕ × Bool) : ℕ := c.crossAddr (c.address q.1, q.2)

/-- The address of the word of a row. -/
def rowAddr (i : ℕ) : ℕ := c.keyAddr (4, i, 0, 0)

/-- **The addresses of the fusion**, the letters of the vacua `vl`. -/
def addrs (vl : List ℕ) : FuseAddrs :=
  ⟨c.1, fun M b => if b then c.keyAddr (0, atomAddr c.1 vl M, 0, 0) else atomAddr c.1 vl M,
    fun x M => c.keyAddr (1, (c.entryOf x).1, bitN (c.entryOf x).2, M),
    fun x M => c.keyAddr (2, (c.entryOf x).1, bitN (c.entryOf x).2, M), fun L R => c.keyAddr (3, L, R, 0)⟩

/-- **The current after the word of a crossing entry**, read off the tables. -/
def tr (tab : FuseTables) (e : ℕ × Bool) (M : ℕ) : ℕ :=
  tab.currents.getD (tabApply (if e.2 then (c.2.2.2.2.1.getD e.1 tab.wrap.idTabs).2
    else (c.2.2.2.2.1.getD e.1 tab.wrap.idTabs).1) (tab.currents.idxOf M)) 0

end FCtx

/-- The current after the word of a crossing entry, read off tables of the words. -/
def trOf (tab : FuseTables) (tabs : List (Tab × Tab)) (e : ℕ × Bool) (M : ℕ) : ℕ :=
  tab.currents.getD (tabApply (if e.2 then (tabs.getD e.1 tab.wrap.idTabs).2 else (tabs.getD e.1 tab.wrap.idTabs).1)
    (tab.currents.idxOf M)) 0

/-- The tables of the transports through the words of a program with the atoms of the currents of the vacua. -/
def fuseTabs (tab : FuseTables) (ws : WordProgram) : List (Tab × Tab) :=
  tab.wrap.wordTabs (ws ++ fuseAtoms tab.vacLetters)

/-- The lengths of the words of a program with the atoms of the currents of the vacua. -/
def fuseLens (tab : FuseTables) (ws : WordProgram) : List ℕ := wordLens (ws ++ fuseAtoms tab.vacLetters)

/-- The crossing lists of the keys of a fusion. -/
def fuseListsOf (tab : FuseTables) (m : Macro) (O : List MacroVertex) (IO : List ℕ) (Bd : List (ℕ × Bool)) :
    List (List (ℕ × Bool)) :=
  (keyCodesOf m.1.length tab.vacLetters (ReplayTable.FoldedExtraction.fuseRibs m IO Bd)
    (ReplayTable.FoldedExtraction.fuseRows m O).length).map
    (listOfCode m.1.length tab.vacLetters (ReplayTable.FoldedExtraction.fuseRows m O) (trOf tab (fuseTabs tab m.1))
      tab.prodL)

/-- **The context of the fusion of a disk.** -/
def fuseCtx (tab : FuseTables) (m : Macro) (O : List MacroVertex) (IO : List ℕ) (Bd : List (ℕ × Bool)) : FCtx :=
  let n := m.1.length
  let codes := keyCodesOf n tab.vacLetters (ReplayTable.FoldedExtraction.fuseRibs m IO Bd)
    (ReplayTable.FoldedExtraction.fuseRows m O).length
  let addrs := listAddrs (n + (tab.vacLetters.length + 1)) (fuseListsOf tab m O IO Bd)
  (n, codes, addrs, (fuseEntries n tab.vacLetters (ReplayTable.FoldedExtraction.fuseRibs m IO Bd)).map
    (fun e => (if e.2 then addrs.getD (codes.idxOf (0, e.1, 0, 0)) 0 else e.1, e)), fuseTabs tab m.1, m.2.1,
    fuseLens tab m.1)

/-- **The words written by the fusion of a disk**, read off the tables. -/
def fuseMoreTab (tab : FuseTables) (m : Macro) (O : List MacroVertex) (IO : List ℕ) (Bd : List (ℕ × Bool)) :
    WordProgram :=
  fuseAtoms tab.vacLetters ++ crossNodesSeq id (m.1.length + (tab.vacLetters.length + 1)) (fuseListsOf tab m O IO Bd)

/-! ## The context is that of the fusion -/

section Correct

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {X : T.FoldedExtraction} {tab : FuseTables}

/-- A correct table has a valid wrapper. -/
theorem wrap_valid (h : tab.Correct T X) : tab.wrap.Valid := by
  intro a
  by_cases ha : a.1 ∈ tab.oldLetters
  · have hw : tab.wrap.wrapT a = tab.letterTab a := by
      simp only [WrapData.wrapT, FuseTables.wrap]
      rw [lookup_pairTabs tab.letterTab a _ ha, Option.getD_some]
    rw [hw]
    refine ⟨by simp [FuseTables.letterTab, FuseTables.wrap], fun j hj => ?_⟩
    simp only [FuseTables.letterTab, List.mem_map] at hj
    obtain ⟨M, hM, rfl⟩ := hj
    have ha' : a.1 ∈ T.oldLetters := by rw [← h.oldLetters]; exact ha
    rw [h.tr1_eq ha' hM]
    exact List.idxOf_lt_length_of_mem (h.transportClosed a ha' M hM)
  · have hn : (tab.oldLetters.flatMap fun b => [((b, false), tab.letterTab (b, false)),
        ((b, true), tab.letterTab (b, true))]).lookup a = none := by
      rw [List.lookup_eq_none_iff]
      intro p hp
      simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hp
      obtain ⟨b, hb, hp⟩ := hp
      have hne : ∀ o : Bool, a ≠ (b, o) := fun o e => ha (by rw [e]; exact hb)
      rcases hp with rfl | rfl
      · simpa using hne false
      · simpa using hne true
    have hw : tab.wrap.wrapT a = tabOf tab.wrap.n id := by
      simp only [WrapData.wrapT, FuseTables.wrap]
      rw [hn, Option.getD_none]
    rw [hw]
    refine ⟨by simp [tabOf], fun j hj => ?_⟩
    simp only [tabOf, List.mem_map, List.mem_range, id] at hj
    obtain ⟨j', hj', rfl⟩ := hj
    exact hj'

/-- The table of the word at an address applied to the index of a bank current. -/
theorem trOf_apply (h : tab.Correct T X) (ws : WordProgram) (e : ℕ × Bool) {M : ℕ} (hM : M ∈ tab.currents) :
    trOf tab (tab.wrap.wordTabs ws) e M =
      tab.currents.getD (tab.wrap.wordMap (portWord ws.word e) (tab.currents.idxOf M)) 0 := by
  have hv := wrap_valid h
  have hj : tab.currents.idxOf M < tab.wrap.n := List.idxOf_lt_length_of_mem hM
  unfold trOf
  rw [tab.wrap.wordTabs_eq hv, tab.wrap.getD_tabs]
  obtain ⟨a, b⟩ := e
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, WrapData.tabsOf, portWord]
    rw [tab.wrap.tabOf_apply hj]
    rfl
  · simp only [↓reduceIte, WrapData.tabsOf, portWord]
    rw [tab.wrap.tabOf_apply hj]
    rfl

/-- **The current after the old word of an entry**, read off the tables, is the transport through the word. -/
theorem trOf_eq (h : tab.Correct T X) (ws : WordProgram) (e : ℕ × Bool)
    (old : ∀ a ∈ ws.word e.1, a.1 ∈ T.oldLetters) {M : ℕ} (hM : M ∈ tab.currents) :
    trOf tab (tab.wrap.wordTabs ws) e M = X.transported (portWord ws.word e) M := by
  rw [trOf_apply h ws e hM]
  have oldP : ∀ a ∈ portWord ws.word e, a.1 ∈ T.oldLetters := by
    intro a ha
    unfold portWord at ha
    split_ifs at ha
    · simp only [WordNode.dualWord, List.mem_map, List.mem_reverse] at ha
      obtain ⟨b, hb, rfl⟩ := ha
      exact old b hb
    · exact old a ha
  rw [h.wordMap_idx _ oldP M hM]
  obtain ⟨_, mem⟩ := h.trW_eq _ oldP M hM
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem mem), Option.getD_some,
    List.getElem_idxOf]

end Correct

/-! ## The context of a fusion is that of the extraction -/

section Ctx

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {X : T.FoldedExtraction} {tab : FuseTables}
  {m : Macro} {IO : List ℕ} {Bd : List (ℕ × Bool)}

/-- **The conditions of the context of a fusion**: the tables are those of the extraction, the drawing is well formed,
and the ribbons of the disk are ribbons of the drawing carrying words of old letters. -/
structure FuseCtxOK (T : ReplayTable K) (X : T.FoldedExtraction) (tab : FuseTables) (m : Macro) (IO : List ℕ)
    (Bd : List (ℕ × Bool)) : Prop where
  tab : tab.Correct T X
  wf : m.WellFormed
  in_names : ∀ e ∈ IO ++ Bd.map Prod.fst, e ∈ m.2.1.map Prod.fst
  old : ∀ e ∈ IO ++ Bd.map Prod.fst, ∀ a ∈ macroWord m e, a.1 ∈ T.oldLetters

/-- A vacuum letter is a current of a correct table. -/
theorem mem_currents_of_vacLetters (h : tab.Correct T X) {M : ℕ} (hM : M ∈ X.vacLetters) : M ∈ tab.currents := by
  simp only [ReplayTable.FoldedExtraction.vacLetters, List.mem_map, List.mem_append] at hM
  obtain ⟨ω, hω, rfl⟩ := hM
  rcases hω with hω | hω
  · exact h.currentsVac true ω hω
  · exact h.currentsVac false ω hω

/-- A vacuum letter is an old letter. -/
theorem old_of_vacLetters {M : ℕ} (hM : M ∈ X.vacLetters) : M ∈ T.oldLetters := by
  simp only [ReplayTable.FoldedExtraction.vacLetters, List.mem_map, List.mem_append] at hM
  obtain ⟨ω, hω, rfl⟩ := hM
  rcases hω with hω | hω
  · exact X.letterOld true ω hω
  · exact X.letterOld false ω hω

/-- The words of the crossing entries carry old letters. -/
theorem FuseCtxOK.entry_old (hc : FuseCtxOK T X tab m IO Bd) {e : ℕ × Bool}
    (he : e ∈ fuseEntries m.1.length X.vacLetters (ReplayTable.FoldedExtraction.fuseRibs m IO Bd)) :
    ∀ a ∈ (m.1 ++ fuseAtoms X.vacLetters).word e.1, a.1 ∈ T.oldLetters := by
  simp only [fuseEntries, ReplayTable.FoldedExtraction.fuseRibs, List.mem_append, List.mem_flatMap, List.mem_map,
    List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨r, ⟨e', he', rfl⟩, rfl | rfl⟩ | ⟨M, hM, rfl⟩
  · have he'' : e' ∈ IO ++ Bd.map Prod.fst := by simpa using he'
    intro a ha
    rw [word_fuseAtoms_old _ _ (m.address_lt hc.wf e' (hc.in_names e' he''))] at ha
    exact hc.old e' he'' a ha
  · have he'' : e' ∈ IO ++ Bd.map Prod.fst := by simpa using he'
    intro a ha
    rw [word_fuseAtoms_old _ _ (m.address_lt hc.wf e' (hc.in_names e' he''))] at ha
    exact hc.old e' he'' a ha
  · intro a ha
    simp only at ha
    rw [word_fuseAtoms_letter _ hM, List.mem_singleton] at ha
    rw [ha]
    exact old_of_vacLetters hM

variable (O : List MacroVertex)

/-- **The crossing lists of the context are those of the fusion.** -/
theorem fuseListsOf_eq (hc : FuseCtxOK T X tab m IO Bd) :
    fuseListsOf tab m O IO Bd = X.fuseLists m.1 X.vacLetters (ReplayTable.FoldedExtraction.fuseRibs m IO Bd)
      (ReplayTable.FoldedExtraction.fuseRows m O) := by
  have e := hc.tab.vacLetters_eq
  unfold fuseListsOf
  have htr : ∀ c ∈ fuseEntries m.1.length X.vacLetters (ReplayTable.FoldedExtraction.fuseRibs m IO Bd),
      ∀ M ∈ X.vacLetters,
      trOf tab (fuseTabs tab m.1) c M = X.transported (portWord (m.1 ++ fuseAtoms X.vacLetters).word c) M := by
    intro c hc' M hM
    rw [fuseTabs, e]
    exact trOf_eq hc.tab _ c (hc.entry_old hc') (mem_currents_of_vacLetters hc.tab hM)
  have hpr : ∀ L ∈ X.vacLetters, ∀ R ∈ X.vacLetters, tab.prodL R L = X.productLetter R L := fun L hL R hR =>
    hc.tab.prodL_eq (mem_currents_of_vacLetters hc.tab hR) (mem_currents_of_vacLetters hc.tab hL)
  rw [e]
  exact fuseLists_eq X _ _ _ _ _ _ htr hpr

/-- **The words written by the context are those of the fusion.** -/
theorem fuseMoreTab_eq (hc : FuseCtxOK T X tab m IO Bd) : fuseMoreTab tab m O IO Bd = X.fuseMoreOf m O IO Bd := by
  unfold fuseMoreTab ReplayTable.FoldedExtraction.fuseMoreOf ReplayTable.FoldedExtraction.fuseMore
  rw [fuseListsOf_eq O hc, hc.tab.vacLetters_eq]

/-- The address of the word of a key. -/
theorem keyAddr_eq (hc : FuseCtxOK T X tab m IO Bd) (k : FuseWordKey) :
    (fuseCtx tab m O IO Bd).keyAddr (keyCode k) = X.fuseKeyAddr m.1 X.vacLetters
      (ReplayTable.FoldedExtraction.fuseRibs m IO Bd) (ReplayTable.FoldedExtraction.fuseRows m O) k := by
  simp only [FCtx.keyAddr, fuseCtx]
  rw [keyCodesOf, SymPlGH.Source.idxOf_map_injective keyCode keyCode_injective, listAddrs_getD, fuseListsOf_eq O hc,
    hc.tab.vacLetters_eq]
  rfl

/-- The address of the word of a crossing entry. -/
theorem crossAddr_eq (hc : FuseCtxOK T X tab m IO Bd) (e : ℕ × Bool) :
    (fuseCtx tab m O IO Bd).crossAddr e = X.fuseCrossAddr m.1 X.vacLetters
      (ReplayTable.FoldedExtraction.fuseRibs m IO Bd) (ReplayTable.FoldedExtraction.fuseRows m O) e := by
  unfold FCtx.crossAddr ReplayTable.FoldedExtraction.fuseCrossAddr
  rw [← keyAddr_eq O hc]
  rfl

/-- The crossing entry of an address. -/
theorem entryOf_eq (hc : FuseCtxOK T X tab m IO Bd) (x : ℕ) :
    (fuseCtx tab m O IO Bd).entryOf x = X.fuseEntryOf m.1 X.vacLetters
      (ReplayTable.FoldedExtraction.fuseRibs m IO Bd) (ReplayTable.FoldedExtraction.fuseRows m O) x := by
  unfold FCtx.entryOf ReplayTable.FoldedExtraction.fuseEntryOf
  have e : (fuseCtx tab m O IO Bd).2.2.2.1 = (fuseEntries m.1.length tab.vacLetters
      (ReplayTable.FoldedExtraction.fuseRibs m IO Bd)).map fun c => ((fuseCtx tab m O IO Bd).crossAddr c, c) := rfl
  rw [e, hc.tab.vacLetters_eq]
  simp only [crossAddr_eq O hc]

/-- **The addresses of the context are those of the fusion.** -/
theorem addrs_eq (hc : FuseCtxOK T X tab m IO Bd) :
    (fuseCtx tab m O IO Bd).addrs tab.vacLetters = X.fuseF m O IO Bd := by
  rw [hc.tab.vacLetters_eq]
  unfold FCtx.addrs ReplayTable.FoldedExtraction.fuseF ReplayTable.FoldedExtraction.fuseAddrsOf
  congr 1
  · funext M b
    split_ifs
    · exact keyAddr_eq O hc (.dualOf _)
    · rfl
  · funext x M
    rw [entryOf_eq O hc]
    exact keyAddr_eq O hc (.cut _ M)
  · funext x M
    rw [entryOf_eq O hc]
    exact keyAddr_eq O hc (.whole _ M)
  · funext L R
    exact keyAddr_eq O hc (.prod L R)

/-- The address of the word of a port. -/
theorem pa_eq (hc : FuseCtxOK T X tab m IO Bd) (q : ℕ × Bool) :
    (fuseCtx tab m O IO Bd).pa q = X.fusePA m O IO Bd q := by
  unfold FCtx.pa FCtx.address ReplayTable.FoldedExtraction.fusePA
  rw [crossAddr_eq O hc]
  rfl

/-- The address of the word of a row. -/
theorem rowAddr_eq (hc : FuseCtxOK T X tab m IO Bd) (i : ℕ) :
    (fuseCtx tab m O IO Bd).rowAddr i = X.fuseRowAddr m O IO Bd i :=
  keyAddr_eq O hc (.row i)

/-- **The word of the entry of an address is empty exactly when the context reads it so** (Section 14). -/
theorem emptyAt_iff (x : ℕ) : (fuseCtx tab m O IO Bd).emptyAt x = true ↔
    (m.1 ++ fuseAtoms tab.vacLetters).word ((fuseCtx tab m O IO Bd).entryOf x).1 = [] := by
  show decide ((fuseLens tab m.1).getD _ 0 = 0) = true ↔ _
  rw [fuseLens, ← word_length, decide_eq_true_iff, List.length_eq_zero_iff]

/-- **The current after the word of a crossing entry**, read off the context. -/
theorem tr_eq (hc : FuseCtxOK T X tab m IO Bd) {e : ℕ × Bool}
    (he : e ∈ fuseEntries m.1.length X.vacLetters (ReplayTable.FoldedExtraction.fuseRibs m IO Bd)) {M : ℕ}
    (hM : M ∈ tab.currents) :
    (fuseCtx tab m O IO Bd).tr tab e M = X.transported (portWord (m.1 ++ fuseAtoms X.vacLetters).word e) M := by
  show trOf tab (tab.wrap.wordTabs (m.1 ++ fuseAtoms tab.vacLetters)) e M = _
  rw [hc.tab.vacLetters_eq]
  exact trOf_eq hc.tab _ e (hc.entry_old he) hM

end Ctx

end SymPlGH.Record.Direct.CoreProg
