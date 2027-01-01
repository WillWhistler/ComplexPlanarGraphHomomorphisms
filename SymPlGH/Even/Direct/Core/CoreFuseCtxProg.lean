module

public import SymPlGH.Even.Direct.Core.CoreFuseProgBasic
public import SymPlGH.Even.Direct.Core.CoreCross

/-!
# The context and the words of the fusion of a disk as programs

Lemmas 14.20, 14.23 and 14.37 (Section 14): from a drawing, a disk, its internal
ribbons and its boundary ports, the context of the fusion (`fuseCtx`) and the words the fusion writes
(`fuseMoreTab`) are programs for fixed tables: the ribbon addresses, the rows, the crossing entries, the codes of the
keys, the tables and the lengths of the words of the program with its atoms (`wordTabsProgram`, `wordLensProgram`), the crossing
list of every key read off its code and the tables (`listOfCodeProgram`), the addresses of their words (`listAddrs`), and
the words written one after another (`crossSeqProgram`, read with the identity table of the addresses of the lists).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct.CoreProg

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record SymPlGH.Record.Direct
open SymPlGH.Record.Direct.CompileProg (NB BB RB ifProgram ifProgram_run tableAddr)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run singleProgram singleProgram_run isNatProgram isNatProgram_run
  addP addP_run)

variable (tab : FuseTables)

/-! ## Generic pieces -/

section Generic

variable {I : Type} {eI : BitEncoding I}

/-- The address of the atom of a current after `n` nodes (`atomAddr`). -/
def atomAddrGP (n : Program I ℕ eI NB) (vl : List ℕ) (M : Program I ℕ eI NB) : Program I ℕ eI NB :=
  addP n (ifProgram (memP M (constant eI nsB vl)) (addP (idxOfProgram M (constant eI nsB vl)) (natProgram 1)) (natProgram 0))

/-- Running the program `atomAddrGP n vl M` on `i` returns `atomAddr (n.run i) vl (M.run i)`. -/
@[simp] theorem atomAddrGP_run (n : Program I ℕ eI NB) (vl : List ℕ) (M : Program I ℕ eI NB) (i : I) :
    (atomAddrGP n vl M).run i = atomAddr (n.run i) vl (M.run i) := by
  simp only [atomAddrGP, addP_run, ifProgram_run, memP_run, idxOfProgram_run, natProgram_run, constant_run]
  unfold atomAddr
  by_cases h : M.run i ∈ vl
  · simp [h]
  · simp [h]

/-- **The current after the word of a crossing entry**, read off tables of the words (`trOf`). -/
def trTabsProgram (tabs : Program I (List (Tab × Tab)) eI tabsLB) (e : Program I (ℕ × Bool) eI PortB)
    (M : Program I ℕ eI NB) : Program I ℕ eI NB :=
  getDP (getDP (idxOfProgram M (constant eI nsB tab.currents))
    (ifProgram (portSndProgram e) ((projectSecond tabB tabB).comp (getDP (portFstProgram e) tabs tab.wrap.idTabs))
      ((projectFirst tabB tabB).comp (getDP (portFstProgram e) tabs tab.wrap.idTabs))) 0)
    (constant eI nsB tab.currents) 0

/-- Running the program `trTabsProgram tab tabs e M` on `i` returns `trOf tab (tabs.run i) (e.run i)
(M.run i)`. -/
@[simp] theorem trTabsProgram_run (tabs : Program I (List (Tab × Tab)) eI tabsLB) (e : Program I (ℕ × Bool) eI PortB)
    (M : Program I ℕ eI NB) (i : I) : (trTabsProgram tab tabs e M).run i = trOf tab (tabs.run i) (e.run i) (M.run i) := by
  simp only [trTabsProgram, getDP_run, idxOfProgram_run, constant_run, ifProgram_run, portSndProgram_run, portFstProgram_run, Program.comp_run]
  rfl

/-- A list of two ports. -/
def twoPortsProgram (a b : Program I (ℕ × Bool) eI PortB) : Program I (List (ℕ × Bool)) eI RB :=
  appP (singleProgram a) (singleProgram b)

/-- Running the program `twoPortsProgram a b` on `i` returns `[a.run i, b.run i]`. -/
@[simp] theorem twoPortsProgram_run (a b : Program I (ℕ × Bool) eI PortB) (i : I) :
    (twoPortsProgram a b).run i = [a.run i, b.run i] := by
  simp [twoPortsProgram]

/-- A port from its two fields. -/
def portOfProgram (a : Program I ℕ eI NB) (b : Program I Bool eI BB) : Program I (ℕ × Bool) eI PortB := a.fanout b

/-- Running the program `portOfProgram a b` on `i` returns `(a.run i, b.run i)`. -/
@[simp] theorem portOfProgram_run (a : Program I ℕ eI NB) (b : Program I Bool eI BB) (i : I) :
    (portOfProgram a b).run i = (a.run i, b.run i) := rfl

/-- The tag of a key code. -/
def kcTagProgram (kc : Program I KeyCode eI keyCodeB) : Program I ℕ eI NB := (projectFirst _ _).comp kc

/-- The first number of a key code. -/
def kcAP (kc : Program I KeyCode eI keyCodeB) : Program I ℕ eI NB :=
  (projectFirst _ _).comp ((projectSecond _ _).comp kc)

/-- The second number of a key code. -/
def kcBP (kc : Program I KeyCode eI keyCodeB) : Program I ℕ eI NB :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp kc))

/-- The third number of a key code. -/
def kcDP (kc : Program I KeyCode eI keyCodeB) : Program I ℕ eI NB :=
  (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp kc))

/-- Running the program `kcTagProgram kc` on `i` returns `(kc.run i).1`. -/
@[simp] theorem kcTagProgram_run (kc : Program I KeyCode eI keyCodeB) (i : I) : (kcTagProgram kc).run i = (kc.run i).1 := rfl
/-- Running the program `kcAP kc` on `i` returns `(kc.run i).2.1`. -/
@[simp] theorem kcAP_run (kc : Program I KeyCode eI keyCodeB) (i : I) : (kcAP kc).run i = (kc.run i).2.1 := rfl
/-- Running the program `kcBP kc` on `i` returns `(kc.run i).2.2.1`. -/
@[simp] theorem kcBP_run (kc : Program I KeyCode eI keyCodeB) (i : I) : (kcBP kc).run i = (kc.run i).2.2.1 := rfl
/-- Running the program `kcDP kc` on `i` returns `(kc.run i).2.2.2`. -/
@[simp] theorem kcDP_run (kc : Program I KeyCode eI keyCodeB) (i : I) : (kcDP kc).run i = (kc.run i).2.2.2 := rfl

/-- **The crossing list of a key code** (`listOfCode`), the transports read off the tables of the words. -/
def listOfCodeProgram (n : Program I ℕ eI NB) (rows : Program I (List (List (ℕ × Bool))) eI (listBitEncoding RB))
    (tabs : Program I (List (Tab × Tab)) eI tabsLB) (kc : Program I KeyCode eI keyCodeB) :
    Program I (List (ℕ × Bool)) eI RB :=
  let flag : Program I Bool eI BB := isNatProgram (kcBP kc) 1
  ifProgram (isNatProgram (kcTagProgram kc) 0) (singleProgram (portOfProgram (kcAP kc) (constant _ BB true)))
    (ifProgram (isNatProgram (kcTagProgram kc) 1)
      (twoPortsProgram (portOfProgram (kcAP kc) flag) (portOfProgram (atomAddrGP n tab.vacLetters (kcDP kc)) (constant _ BB false)))
      (ifProgram (isNatProgram (kcTagProgram kc) 2)
        (twoPortsProgram (portOfProgram (atomAddrGP n tab.vacLetters (trTabsProgram tab tabs (portOfProgram (kcAP kc) flag) (kcDP kc)))
          (constant _ BB false)) (portOfProgram (kcAP kc) flag))
        (ifProgram (isNatProgram (kcTagProgram kc) 3)
          (appP (singleProgram (portOfProgram (atomAddrGP n tab.vacLetters (prodLP tab (kcBP kc) (kcAP kc))) (constant _ BB false)))
            (twoPortsProgram (portOfProgram (atomAddrGP n tab.vacLetters (kcAP kc)) (constant _ BB true))
              (portOfProgram (atomAddrGP n tab.vacLetters (kcBP kc)) (constant _ BB true))))
          (getDP (kcAP kc) rows []))))

/-- Running the program `listOfCodeProgram tab n rows tabs kc` on `i` returns the value of `listOfCode`
given in the statement. -/
theorem listOfCodeProgram_run (n : Program I ℕ eI NB) (rows : Program I (List (List (ℕ × Bool))) eI (listBitEncoding RB))
    (tabs : Program I (List (Tab × Tab)) eI tabsLB) (kc : Program I KeyCode eI keyCodeB) (i : I) :
    (listOfCodeProgram tab n rows tabs kc).run i =
      listOfCode (n.run i) tab.vacLetters (rows.run i) (trOf tab (tabs.run i)) tab.prodL (kc.run i) := by
  simp only [listOfCodeProgram]
  simp [ifProgram_run, isNatProgram_run]
  obtain ⟨t, a, b, d, h⟩ : ∃ t a b d, kc.run i = (t, a, b, d) := ⟨_, _, _, _, rfl⟩
  simp only [h]
  rcases t with _ | _ | _ | _ | t <;> simp [listOfCode]

end Generic

/-! ## The fields of the input -/

/-- The input of the fusion of a disk: the drawing, the disk, its internal ribbons and its boundary ports. -/
abbrev FuseIn := Macro × (List MacroVertex × (List ℕ × List (ℕ × Bool)))

/-- The encoding of the input of the fusion. -/
abbrev fuseInB : BitEncoding FuseIn := prodBitEncoding MB (prodBitEncoding VsB (prodBitEncoding nsB RB))

section Fields

/-- The drawing. -/
def fMacroProgram : Program FuseIn Macro fuseInB MB := projectFirst _ _

/-- The disk. -/
def fDiskProgram : Program FuseIn (List MacroVertex) fuseInB VsB := (projectFirst _ _).comp (projectSecond _ _)

/-- The internal ribbons. -/
def fIOP : Program FuseIn (List ℕ) fuseInB nsB := (projectFirst _ _).comp ((projectSecond _ _).comp (projectSecond _ _))

/-- The boundary ports. -/
def fBdProgram : Program FuseIn (List (ℕ × Bool)) fuseInB RB :=
  (projectSecond _ _).comp ((projectSecond _ _).comp (projectSecond _ _))

/-- Running the program `fMacroProgram` on `x` returns `x.1`. -/
@[simp] theorem fMacroProgram_run (x : FuseIn) : fMacroProgram.run x = x.1 := rfl
/-- Running the program `fDiskProgram` on `x` returns `x.2.1`. -/
@[simp] theorem fDiskProgram_run (x : FuseIn) : fDiskProgram.run x = x.2.1 := rfl
/-- Running the program `fIOP` on `x` returns `x.2.2.1`. -/
@[simp] theorem fIOP_run (x : FuseIn) : fIOP.run x = x.2.2.1 := rfl
/-- Running the program `fBdProgram` on `x` returns `x.2.2.2`. -/
@[simp] theorem fBdProgram_run (x : FuseIn) : fBdProgram.run x = x.2.2.2 := rfl

/-- The length of the word program. -/
def fLenProgram : Program FuseIn ℕ fuseInB NB := lengthProgram (wordsP fMacroProgram)

/-- Running the program `fLenProgram` on `x` returns `x.1.1.length`. -/
@[simp] theorem fLenProgram_run (x : FuseIn) : fLenProgram.run x = x.1.1.length := by simp [fLenProgram]

/-- **The addresses of the ribbons of the disk** (`fuseRibs`). -/
def fRibsProgram : Program FuseIn (List ℕ) fuseInB nsB :=
  mapWithProgram (appP fIOP (mapWithProgram fBdProgram (portFstProgram (entProgram PortB)))) (addressProgram (inProgram fMacroProgram) (entProgram NB))

/-- Running the program `fRibsProgram` on `x` returns `ReplayTable.FoldedExtraction.fuseRibs x.1 x.2.2.1
x.2.2.2`. -/
theorem fRibsProgram_run (x : FuseIn) :
    fRibsProgram.run x = ReplayTable.FoldedExtraction.fuseRibs x.1 x.2.2.1 x.2.2.2 := by
  simp only [fRibsProgram, mapWithProgram_run, appP_run, fIOP_run, fBdProgram_run, portFstProgram_run, entProgram_run, addressProgram_run, inProgram_run,
    fMacroProgram_run, ReplayTable.FoldedExtraction.fuseRibs]

/-- **The rows of the disk** (`fuseRows`). -/
def fRowsProgram : Program FuseIn (List (List (ℕ × Bool))) fuseInB (listBitEncoding RB) :=
  mapWithProgram fDiskProgram (mapWithProgram ((projectSecond _ _).comp (entProgram VB))
    (portOfProgram (addressProgram (inProgram (inProgram fMacroProgram)) (portFstProgram (entProgram PortB))) (portSndProgram (entProgram PortB))))

/-- Running the program `fRowsProgram` on `x` returns `ReplayTable.FoldedExtraction.fuseRows x.1 x.2.1`. -/
theorem fRowsProgram_run (x : FuseIn) : fRowsProgram.run x = ReplayTable.FoldedExtraction.fuseRows x.1 x.2.1 := by
  simp only [fRowsProgram, mapWithProgram_run, fDiskProgram_run, Program.comp_run, projectSecond_run, entProgram_run, portOfProgram_run,
    addressProgram_run, inProgram_run, fMacroProgram_run, portFstProgram_run, portSndProgram_run, ReplayTable.FoldedExtraction.fuseRows]

/-- **The crossing entries of the fusion** (`fuseEntries`). -/
def fEntriesProgram : Program FuseIn (List (ℕ × Bool)) fuseInB RB :=
  appP (flatMapWithProgram fRibsProgram
      (twoPortsProgram (portOfProgram (entProgram NB) (constant _ BB false)) (portOfProgram (entProgram NB) (constant _ BB true))))
    (mapWithProgram (constant _ nsB tab.vacLetters) (portOfProgram (atomAddrGP (inProgram fLenProgram) tab.vacLetters (entProgram NB))
      (constant _ BB true)))

/-- Running the program `fEntriesProgram tab` on `x` returns the value of `fuseEntries` given in the
statement. -/
theorem fEntriesProgram_run (x : FuseIn) :
    (fEntriesProgram tab).run x = fuseEntries x.1.1.length tab.vacLetters
      (ReplayTable.FoldedExtraction.fuseRibs x.1 x.2.2.1 x.2.2.2) := by
  simp only [fEntriesProgram, appP_run, flatMapWithProgram_run, twoPortsProgram_run, portOfProgram_run, entProgram_run, constant_run,
    mapWithProgram_run, atomAddrGP_run, inProgram_run, fLenProgram_run, fRibsProgram_run, fuseEntries]

/-- **The codes of the keys of the fusion** (`keyCodesOf`). -/
def fCodesProgram : Program FuseIn (List KeyCode) fuseInB (listBitEncoding keyCodeB) :=
  appP (appP (appP (mapWithProgram (fEntriesProgram tab) (keyCodeP (natProgram 0) (portFstProgram (entProgram PortB)) (natProgram 0) (natProgram 0)))
      (flatMapWithProgram (fEntriesProgram tab) (flatMapWithProgram (constant _ nsB tab.vacLetters)
        (appP (singleProgram (keyCodeP (natProgram 1) (portFstProgram (inProgram (entProgram PortB))) (bitNP (portSndProgram (inProgram (entProgram PortB))))
            (entProgram NB)))
          (singleProgram (keyCodeP (natProgram 2) (portFstProgram (inProgram (entProgram PortB))) (bitNP (portSndProgram (inProgram (entProgram PortB))))
            (entProgram NB)))))))
    (constant _ (listBitEncoding keyCodeB) (tab.vacLetters.flatMap fun L => tab.vacLetters.map fun R => (3, L, R, 0))))
    (mapWithProgram (enumProgram fDiskProgram) (keyCodeP (natProgram 4) ((projectFirst _ _).comp (entProgram (prodBitEncoding NB VB)))
      (natProgram 0) (natProgram 0)))

/-- Mapping over the range of the length is mapping over the indexed list. -/
theorem range_map_eq_mapIdx {α β : Type} (O : List α) (f : ℕ → β) :
    (List.range O.length).map f = (O.mapIdx fun i v => (i, v)).map fun p => f p.1 := by
  apply List.ext_getElem (by simp)
  intro n h1 h2
  simp

/-- Running the program `fCodesProgram tab` on `x` returns the value of `keyCodesOf` given in the
statement. -/
theorem fCodesProgram_run (x : FuseIn) :
    (fCodesProgram tab).run x = keyCodesOf x.1.1.length tab.vacLetters
      (ReplayTable.FoldedExtraction.fuseRibs x.1 x.2.2.1 x.2.2.2)
      (ReplayTable.FoldedExtraction.fuseRows x.1 x.2.1).length := by
  have hrows : (ReplayTable.FoldedExtraction.fuseRows x.1 x.2.1).length = x.2.1.length := by
    simp [ReplayTable.FoldedExtraction.fuseRows]
  rw [hrows]
  simp only [fCodesProgram, appP_run, mapWithProgram_run, flatMapWithProgram_run, singleProgram_run, keyCodeP_run, natProgram_run,
    portFstProgram_run, portSndProgram_run, entProgram_run, inProgram_run, bitNP_run, constant_run, enumProgram_run, fDiskProgram_run,
    Program.comp_run, projectFirst_run, fEntriesProgram_run]
  unfold keyCodesOf fuseKeys
  simp only [List.map_append, List.map_map, List.map_flatMap, range_map_eq_mapIdx]
  simp [keyCode, Function.comp_def, List.map_flatMap]

/-- The tables of the words of the program with its atoms (`fuseTabs`). -/
def fTabsProgram : Program FuseIn (List (Tab × Tab)) fuseInB tabsLB :=
  tab.wrap.wordTabsProgram.comp (appP (wordsP fMacroProgram) (constant _ WPB (fuseAtoms tab.vacLetters)))

/-- Running the program `fTabsProgram tab` on `x` returns `fuseTabs tab x.1.1`. -/
theorem fTabsProgram_run (x : FuseIn) : (fTabsProgram tab).run x = fuseTabs tab x.1.1 := by
  simp only [fTabsProgram, Program.comp_run, WrapData.wordTabsProgram_run, appP_run, wordsP_run, fMacroProgram_run, constant_run,
    fuseTabs]

/-- The lengths of the words of the program with its atoms (`fuseLens`). -/
def fLensProgram : Program FuseIn (List ℕ) fuseInB nsB :=
  wordLensProgram.comp (appP (wordsP fMacroProgram) (constant _ WPB (fuseAtoms tab.vacLetters)))

/-- Running the program `fLensProgram tab` on `x` returns `fuseLens tab x.1.1`. -/
theorem fLensProgram_run (x : FuseIn) : (fLensProgram tab).run x = fuseLens tab x.1.1 := by
  simp only [fLensProgram, Program.comp_run, wordLensProgram_run, appP_run, wordsP_run, fMacroProgram_run, constant_run, fuseLens]

/-- **The crossing lists of the keys** (`fuseListsOf`). -/
def fListsProgram : Program FuseIn (List (List (ℕ × Bool))) fuseInB (listBitEncoding RB) :=
  mapWithProgram (fCodesProgram tab) (listOfCodeProgram tab (inProgram fLenProgram) (inProgram fRowsProgram) (inProgram (fTabsProgram tab)) (entProgram keyCodeB))

/-- Running the program `fListsProgram tab` on `x` returns `fuseListsOf tab x.1 x.2.1 x.2.2.1 x.2.2.2`. -/
theorem fListsProgram_run (x : FuseIn) : (fListsProgram tab).run x = fuseListsOf tab x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  simp only [fListsProgram, mapWithProgram_run, listOfCodeProgram_run, inProgram_run, fLenProgram_run, fRowsProgram_run, fTabsProgram_run, entProgram_run,
    fCodesProgram_run, fuseListsOf]

/-- **The addresses of the words of the lists** (`listAddrs`). -/
def fAddrsProgram : Program FuseIn (List ℕ) fuseInB nsB :=
  mapWithProgram (enumProgram (fListsProgram tab))
    (addP (addP (addP (inProgram (addP fLenProgram (natProgram (tab.vacLetters.length + 1))))
      (seqOffsetProgram ((projectFirst _ _).comp (entProgram (prodBitEncoding NB RB))) (inProgram (fListsProgram tab))))
      (dualCountProgram ((projectSecond _ _).comp (entProgram (prodBitEncoding NB RB)))))
      (lengthProgram ((projectSecond _ _).comp (entProgram (prodBitEncoding NB RB)))))

/-- Running the program `fAddrsProgram tab` on `x` returns the value of `listAddrs` given in the
statement. -/
theorem fAddrsProgram_run (x : FuseIn) :
    (fAddrsProgram tab).run x =
      listAddrs (x.1.1.length + (tab.vacLetters.length + 1)) (fuseListsOf tab x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  simp only [fAddrsProgram, mapWithProgram_run, enumProgram_run, addP_run, inProgram_run, fLenProgram_run, natProgram_run, seqOffsetProgram_run,
    Program.comp_run, projectFirst_run, projectSecond_run, entProgram_run, dualCountProgram_run, lengthProgram_run, fListsProgram_run]
  unfold listAddrs
  rw [map_mapIdx_eq]

/-- **The crossing entries with the addresses of their words.** -/
def fEntsProgram : Program FuseIn (List (ℕ × (ℕ × Bool))) fuseInB (listBitEncoding entryB) :=
  mapWithProgram (fEntriesProgram tab)
    ((ifProgram (portSndProgram (entProgram PortB))
      (getDP ((firstIndexFramedList keyCodeB).comp
        ((keyCodeP (natProgram 0) (portFstProgram (entProgram PortB)) (natProgram 0) (natProgram 0)).fanout (inProgram (fCodesProgram tab))))
        (inProgram (fAddrsProgram tab)) 0)
      (portFstProgram (entProgram PortB))).fanout (entProgram PortB))

/-- **The context of the fusion of a disk** (`fuseCtx`). -/
def fuseCtxProgram : Program FuseIn FCtx fuseInB fCtxBits :=
  fLenProgram.fanout ((fCodesProgram tab).fanout ((fAddrsProgram tab).fanout ((fEntsProgram tab).fanout ((fTabsProgram tab).fanout
    ((ribsProgram fMacroProgram).fanout (fLensProgram tab))))))

/-- Running the program `fuseCtxProgram tab` on `x` returns `fuseCtx tab x.1 x.2.1 x.2.2.1 x.2.2.2`. -/
theorem fuseCtxProgram_run (x : FuseIn) : (fuseCtxProgram tab).run x = fuseCtx tab x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  simp only [fuseCtxProgram, fEntsProgram, Program.fanout_run, fLenProgram_run, fCodesProgram_run, fAddrsProgram_run, fTabsProgram_run, fLensProgram_run,
    ribsProgram_run, fMacroProgram_run, mapWithProgram_run, ifProgram_run, portSndProgram_run, entProgram_run, getDP_run, Program.comp_run,
    firstIndexFramedList_run, keyCodeP_run, natProgram_run, portFstProgram_run, inProgram_run, fEntriesProgram_run]
  unfold fuseCtx
  rfl

end Fields

/-! ## The words of the fusion -/

section Words

/-- The identity table of the addresses of crossing lists. -/
def idTable (ξs : List (List (ℕ × Bool))) : List (ℕ × ℕ) := ξs.flatten.map fun q => (q.1, q.1)

/-- The identity table sends every port of the crossing lists to its own address. -/
theorem tableAddr_idTable {ξs : List (List (ℕ × Bool))} {q : ℕ × Bool} (hq : q ∈ ξs.flatten) :
    tableAddr (idTable ξs) q.1 = q.1 := by
  unfold tableAddr idTable
  have : ∀ l : List (ℕ × Bool), q ∈ l → ((l.map fun q => (q.1, q.1)).lookup q.1).getD 0 = q.1 := by
    intro l hl
    induction l with
    | nil => cases hl
    | cons p l ih =>
      by_cases e : q.1 = p.1
      · simp [List.lookup, e]
      · have hb : (q.1 == p.1) = false := beq_false_of_ne e
        rcases List.mem_cons.mp hl with h | h
        · exact absurd (congrArg Prod.fst h) e
        · simp only [List.map_cons, List.lookup, hb]
          exact ih h
  exact this _ hq

/-- The crossing nodes depend only on the address map at the ports of the crossing list. -/
theorem crossNodes_congr {f g : ℕ → ℕ} : ∀ (n : ℕ) (ξ : List (ℕ × Bool)), (∀ q ∈ ξ, f q.1 = g q.1) →
    crossNodes f n ξ = crossNodes g n ξ
  | _, [], _ => rfl
  | n, (e, b) :: ξ, h => by
    have he := h (e, b) List.mem_cons_self
    have hξ : ∀ q ∈ ξ, f q.1 = g q.1 := fun q hq => h q (List.mem_cons_of_mem _ hq)
    simp only [crossNodes]
    rw [crossNodes_congr (n + 1) ξ hξ, crossNodes_congr n ξ hξ]
    simp only at he
    rw [he]

/-- The crossing node sequence depends only on the address map at the ports of the crossing lists. -/
theorem crossNodesSeq_congr {f g : ℕ → ℕ} : ∀ (n : ℕ) (ξs : List (List (ℕ × Bool))),
    (∀ q ∈ ξs.flatten, f q.1 = g q.1) → crossNodesSeq f n ξs = crossNodesSeq g n ξs
  | _, [], _ => rfl
  | n, ξ :: ξs, h => by
    have h₁ : ∀ q ∈ ξ, f q.1 = g q.1 := fun q hq => h q (List.mem_flatten.mpr ⟨ξ, List.mem_cons_self, hq⟩)
    have h₂ : ∀ q ∈ ξs.flatten, f q.1 = g q.1 := fun q hq => h q (by
      obtain ⟨l, hl, hq'⟩ := List.mem_flatten.mp hq
      exact List.mem_flatten.mpr ⟨l, List.mem_cons_of_mem _ hl, hq'⟩)
    simp only [crossNodesSeq]
    rw [crossNodes_congr n ξ h₁, crossNodesSeq_congr _ ξs h₂]

/-- **The words written by the fusion of a disk** (`fuseMoreTab`). -/
def fuseMoreProgram : Program FuseIn WordProgram fuseInB WPB :=
  appP (constant _ WPB (fuseAtoms tab.vacLetters))
    (crossSeqProgram.comp (((addP fLenProgram (natProgram (tab.vacLetters.length + 1))).fanout (fListsProgram tab)).fanout
      (mapWithProgram (flattenProgram (fListsProgram tab)) ((portFstProgram (entProgram PortB)).fanout (portFstProgram (entProgram PortB))))))

/-- Running the program `fuseMoreProgram tab` on `x` returns `fuseMoreTab tab x.1 x.2.1 x.2.2.1 x.2.2.2`. -/
theorem fuseMoreProgram_run (x : FuseIn) : (fuseMoreProgram tab).run x = fuseMoreTab tab x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  simp only [fuseMoreProgram, appP_run, constant_run, Program.comp_run, Program.fanout_run, addP_run, fLenProgram_run,
    natProgram_run, fListsProgram_run, mapWithProgram_run, flattenProgram_run, entProgram_run, portFstProgram_run, crossSeqProgram_run, fuseMoreTab]
  congr 1
  refine crossNodesSeq_congr _ _ fun q hq => ?_
  have e : ((fuseListsOf tab x.1 x.2.1 x.2.2.1 x.2.2.2).flatten.map fun a => (a.1, a.1)) =
      idTable (fuseListsOf tab x.1 x.2.1 x.2.2.1 x.2.2.2) := rfl
  rw [e, tableAddr_idTable hq]
  rfl

end Words

end SymPlGH.Record.Direct.CoreProg
