module

public import SymPlGH.Even.Direct.CompactSourcesClosed
public import SymPlGH.Even.Direct.RibbonReplayProgram
public import SymPlGH.Even.Direct.Cut.CutVirtProgram

/-!
# The sources of the compressed program as a program

Lemma 14.23 (the strings are stored by reference; the program has polynomial size and is
computed in polynomial time) and Lemma 14.37 (no word is expanded).

The sources of the compressed program (`slpSources`) are computed by one program from a budget of letters, a state and
the intervals of copies (`slpSourcesP`, `slpSourcesProgram_run`): the ribbon program (`ribbonReplayP`) and its
pointwise-flipped copy (`withFlipProgram`); the port words over the wrappers and over their flipped copies, in the closed
form of `portCat_closed` (`portCatProgram`); the fresh letters, each the letter of the drawing read by one descent and
labelled by the fresh ribbon and the address of its copy found by the descent of the copies (`freshLettersProgram`), up to
the budget; and the letters written one by one in the closed form of `pushLetters_closed` (`pushLettersProgram`). When the
budget covers the intervals and every interval lies in a recipe word, the program computes the sources.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

namespace KeyRuns

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.NativeOwner
open SymPlGH.Record.Direct.CompileProg (NB BB PB tableB LabB dCB ifProgram ifProgram_run optCase optCase_run tableAddr
  tableAddrProgram tableAddrProgram_run decoLetterAtProgram decoLetterAtProgram_run drawingProgProgram
  drawingProgProgram_run decoCodeProgram decoCodeProgram_run notP notP_run eqP eqP_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run natProgram natProgram_run natMulProgram
  natMulProgram_run lengthProgram lengthProgram_run revProgram revProgram_run takeP takeP_run flattenProgram flattenProgram_run flatMapWithProgram flatMapWithProgram_run
  enumProgram enumProgram_run)
open SymPlGH.Record.Direct.CutGraph (decoNodeProgram catNodeP catNodeP_run dualNodeP dualNodeP_run letterNodeP
  letterNodeP_run virtAddrProgram virtAddrProgram_run freshRibbonProgram freshRibbonProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (isNatProgram isNatProgram_run addP addP_run subP subP_run appP appP_run singleProgram
  singleProgram_run consP consP_run)

/-! ## Lists -/

/-- A map of the enumeration of a list is its indexed map. -/
theorem map_enum_mapIdx {α β : Type} (l : List α) (f : ℕ → α → β) :
    (l.mapIdx fun k a => (k, a)).map (fun x => f x.1 x.2) = l.mapIdx f := by
  apply List.ext_getElem (by simp)
  intro n h1 h2
  simp

/-- The entries with a true flag, by a flat map. -/
theorem flatMap_flag {β : Type} (l : List (ℕ × Bool)) (g : ℕ × Bool → β) :
    (l.flatMap fun q => if q.2 then [g q] else []) = (l.filter fun q => q.2).map g := by
  induction l with
  | nil => rfl
  | cons q l ih =>
      obtain ⟨e, b⟩ := q
      rw [List.flatMap_cons, List.filter_cons, ih]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append]
      · simp only [↓reduceIte, List.map_cons, List.singleton_append]

/-! ## The pointwise-flipped copy -/

/-- **The code of a node of the pointwise-flipped copy**, input `(node, length)`: a letter in the other orientation,
references shifted by the length. -/
def flipCodeProgram : Program (DecoNode × ℕ) (ℕ × ℕ × ℕ × ℕ × Bool) (prodBitEncoding decoNodeBits NB) dCB :=
  let I := prodBitEncoding decoNodeBits NB
  let code : Program _ (ℕ × ℕ × ℕ × ℕ × Bool) I dCB := decoCodeProgram.comp (projectFirst _ _)
  let L : Program _ ℕ I NB := projectSecond _ _
  let tag : Program _ ℕ I NB := (projectFirst NB _).comp code
  let x : Program _ ℕ I NB := (projectFirst NB _).comp ((projectSecond NB _).comp code)
  let y : Program _ ℕ I NB := (projectFirst NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp code))
  let z : Program _ ℕ I NB :=
    (projectFirst NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp code)))
  let o : Program _ Bool I BB :=
    (projectSecond NB BB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp code)))
  let letterC : Program _ (ℕ × ℕ × ℕ × ℕ × Bool) I dCB := tag.fanout (x.fanout (y.fanout (z.fanout (notP o))))
  let catC : Program _ (ℕ × ℕ × ℕ × ℕ × Bool) I dCB := tag.fanout ((addP L x).fanout ((addP L y).fanout (z.fanout o)))
  let dualC : Program _ (ℕ × ℕ × ℕ × ℕ × Bool) I dCB := tag.fanout ((addP L x).fanout (y.fanout (z.fanout o)))
  let decoC : Program _ (ℕ × ℕ × ℕ × ℕ × Bool) I dCB := tag.fanout (x.fanout ((addP L y).fanout (z.fanout o)))
  ifProgram (isNatProgram tag 1) letterC (ifProgram (isNatProgram tag 2) catC (ifProgram (isNatProgram tag 3) dualC (ifProgram (isNatProgram tag 4) decoC code)))

/-- Running the program `flipCodeProgram` on `(n, L)` returns `decoNodeCode (flipNode L n)`. -/
theorem flipCodeProgram_run (n : DecoNode) (L : ℕ) : flipCodeProgram.run (n, L) = decoNodeCode (flipNode L n) := by
  rcases n with _ | ⟨⟨x, o⟩, ⟨y, z⟩⟩ | ⟨a, b⟩ | a | ⟨h, a⟩ <;>
    simp [flipCodeProgram, decoNodeCode, flipNode, dualLabelled]

/-- **A node of the pointwise-flipped copy**, input `(node, length)`. -/
def flipNodeProgram : Program (DecoNode × ℕ) DecoNode (prodBitEncoding decoNodeBits NB) decoNodeBits :=
  decoNodeProgram flipCodeProgram (fun i => flipNode i.2 i.1) fun i => flipCodeProgram_run i.1 i.2

/-- Running the program `flipNodeProgram` on `(n, L)` returns `flipNode L n`. -/
theorem flipNodeProgram_run (n : DecoNode) (L : ℕ) : flipNodeProgram.run (n, L) = flipNode L n := rfl

/-- **A program followed by its pointwise-flipped copy** as a program. -/
def withFlipProgram : Program DecoProgram DecoProgram decoProgramBits decoProgramBits :=
  let ps : Program DecoProgram DecoProgram decoProgramBits decoProgramBits := Program.identity _
  appP ps (mapWithProgram ps (flipNodeProgram.comp ((entProgram decoNodeBits).fanout (inProgram (lengthProgram ps)))))

/-- Running the program `withFlipProgram` on `ps` returns `withFlip ps`. -/
theorem withFlipProgram_run (ps : DecoProgram) : withFlipProgram.run ps = withFlip ps := by
  simp only [withFlipProgram, appP_run, mapWithProgram_run, Program.identity_run, Program.comp_run, Program.fanout_run, entProgram_run,
    inProgram_run, lengthProgram_run, flipNodeProgram_run]
  rfl

/-! ## The port words -/

/-- The input of a port word: the program, the offset of the wrappers, the table of the wrappers, the ports. -/
abbrev PortIn := DecoProgram × (ℕ × (List (ℕ × ℕ) × List (ℕ × Bool)))

/-- The bit encoding of a list of ports. -/
abbrev PortsB : BitEncoding (List (ℕ × Bool)) := listBitEncoding (prodBitEncoding NB BB)

/-- The bit encoding of the input of the port writer. -/
abbrev portInB : BitEncoding PortIn :=
  prodBitEncoding decoProgramBits (prodBitEncoding NB (prodBitEncoding tableB PortsB))

/-- The wrapper of a port, at the offset of the input. -/
def portWa (x : PortIn) (e : ℕ) : ℕ := x.2.1 + tableAddr x.2.2.1 e

/-- The program reading the decorated program of a port input. -/
def portPsProgram : Program PortIn DecoProgram portInB decoProgramBits := projectFirst _ _

/-- The program reading the ports of a port input. -/
def portQsProgram : Program PortIn (List (ℕ × Bool)) portInB PortsB := (projectSecond _ _).comp ((projectSecond _ _).comp
  (projectSecond _ _))

/-- Running the program `portPsProgram` on `x` returns `x.1`. -/
@[simp] theorem portPsProgram_run (x : PortIn) : portPsProgram.run x = x.1 := rfl

/-- Running the program `portQsProgram` on `x` returns `x.2.2.2`. -/
@[simp] theorem portQsProgram_run (x : PortIn) : portQsProgram.run x = x.2.2.2 := rfl

/-- The wrapper of a port read in a map body. -/
def portWaProgram {A : Type} {eA : BitEncoding A} (e : Program (A × PortIn) ℕ (prodBitEncoding eA portInB) NB) :
    Program (A × PortIn) ℕ (prodBitEncoding eA portInB) NB :=
  addP (inProgram ((projectFirst _ _).comp (projectSecond _ _))) (tableAddrProgram.comp (e.fanout
    (inProgram ((projectFirst _ _).comp ((projectSecond _ _).comp (projectSecond _ _))))))

/-- Running the program `portWaProgram e` on `(a, x)` returns `portWa x (e.run (a, x))`. -/
@[simp] theorem portWaProgram_run {A : Type} {eA : BitEncoding A} (e : Program (A × PortIn) ℕ (prodBitEncoding eA portInB) NB)
    (a : A) (x : PortIn) : (portWaProgram e).run (a, x) = portWa x (e.run (a, x)) := by
  simp [portWaProgram, portWa, tableAddrProgram_run]

/-- The number of ports with a true flag in a list computed by a program. -/
def flagCountP {J : Type} {eJ : BitEncoding J} (l : Program J (List (ℕ × Bool)) eJ PortsB) : Program J ℕ eJ NB :=
  lengthProgram (flatMapWithProgram l (ifProgram ((projectSecond NB BB).comp (entProgram _)) (singleProgram (natProgram 0)) (constant _ (listBitEncoding NB)
    [])))

/-- Running the program `flagCountP l` on `x` returns `((l.run x).filter fun q => q.2).length`. -/
@[simp] theorem flagCountProgram_run {J : Type} {eJ : BitEncoding J} (l : Program J (List (ℕ × Bool)) eJ PortsB) (x : J) :
    (flagCountP l).run x = ((l.run x).filter fun q => q.2).length := by
  simp only [flagCountP, lengthProgram_run, flatMapWithProgram_run, ifProgram_run, Program.comp_run, entProgram_run, projectSecond_run,
    singleProgram_run, natProgram_run, constant_run]
  rw [flatMap_flag (l.run x) fun _ => 0, List.length_map]

/-- **The dual nodes of the port word.** -/
def portDualsProgram : Program PortIn (List DecoNode) portInB (listBitEncoding decoNodeBits) :=
  flatMapWithProgram portQsProgram (ifProgram ((projectSecond NB BB).comp (entProgram _))
    (singleProgram (dualNodeP (portWaProgram ((projectFirst NB BB).comp (entProgram _))))) (constant _ (listBitEncoding decoNodeBits) []))

/-- Running the program `portDualsProgram` on `x` returns `portDuals (portWa x) x.2.2.2`. -/
theorem portDualsProgram_run (x : PortIn) : portDualsProgram.run x = portDuals (portWa x) x.2.2.2 := by
  simp only [portDualsProgram, flatMapWithProgram_run, ifProgram_run, Program.comp_run, entProgram_run, projectSecond_run, projectFirst_run,
    singleProgram_run, dualNodeP_run, portWaProgram_run, constant_run, portQsProgram_run]
  rw [flatMap_flag x.2.2.2 fun q => DecoNode.dual (portWa x q.1)]
  rfl

/-- The concatenation of a port in a map body, entry `(index, port)`. -/
def portCatBodyProgram : Program ((ℕ × (ℕ × Bool)) × PortIn) DecoNode (prodBitEncoding (prodBitEncoding NB (prodBitEncoding
    NB BB)) portInB) decoNodeBits :=
  let iP : Program _ ℕ _ NB := (projectFirst NB _).comp (entProgram _)
  let qP : Program _ (ℕ × Bool) _ (prodBitEncoding NB BB) := (projectSecond NB _).comp (entProgram _)
  let L : Program _ ℕ _ NB := inProgram (lengthProgram portPsProgram)
  let m : Program _ ℕ _ NB := inProgram (lengthProgram portQsProgram)
  let D : Program _ ℕ _ NB := inProgram (flagCountP portQsProgram)
  let rank : Program _ ℕ _ NB := flagCountP (takeP iP (inProgram portQsProgram))
  catNodeP (ifProgram ((projectSecond NB BB).comp qP) (addP L rank) (portWaProgram ((projectFirst NB BB).comp qP)))
    (ifProgram (eqP (addP iP (natProgram 1)) m) (natProgram 0) (subP (subP (addP (addP L D) m) (natProgram 2)) iP))

/-- Running the program `portCatBodyProgram` on `(a, x)` returns `portCatNode (portWa x) 0 x.1.length
x.2.2.2 a.1 a.2`. -/
@[simp] theorem portCatBodyProgram_run (a : ℕ × (ℕ × Bool)) (x : PortIn) :
    portCatBodyProgram.run (a, x) = portCatNode (portWa x) 0 x.1.length x.2.2.2 a.1 a.2 := by
  simp [portCatBodyProgram, portCatNode, portRank, CoreProg.dualsBefore, portDualCount, CoreProg.dualCount]

/-- **The concatenations of the port word**, the last port first. -/
def portCatsProgram : Program PortIn (List DecoNode) portInB (listBitEncoding decoNodeBits) :=
  revProgram (mapWithProgram (enumProgram portQsProgram) portCatBodyProgram)

/-- Running the program `portCatsProgram` on `x` returns `portCats (portWa x) 0 x.1.length x.2.2.2`. -/
theorem portCatsProgram_run (x : PortIn) : portCatsProgram.run x = portCats (portWa x) 0 x.1.length x.2.2.2 := by
  simp only [portCatsProgram, revProgram_run, mapWithProgram_run, enumProgram_run, portCatBodyProgram_run, portQsProgram_run]
  unfold portCats
  congr 1
  exact map_enum_mapIdx x.2.2.2 (portCatNode (portWa x) 0 x.1.length x.2.2.2)

/-- The address of the port word. -/
def portAddrProgram : Program PortIn ℕ portInB NB :=
  ifProgram (isNatProgram (lengthProgram portQsProgram) 0) (natProgram 0)
    (subP (addP (addP (lengthProgram portPsProgram) (flagCountP portQsProgram)) (lengthProgram portQsProgram)) (natProgram 1))

/-- Running the program `portAddrProgram` on `x` returns `portAddr 0 x.1.length x.2.2.2`. -/
theorem portAddrProgram_run (x : PortIn) : portAddrProgram.run x = portAddr 0 x.1.length x.2.2.2 := by
  simp only [portAddrProgram, ifProgram_run, isNatProgram_run, lengthProgram_run, natProgram_run, subP_run, addP_run, flagCountProgram_run, portPsProgram,
    portQsProgram, Program.comp_run, projectFirst_run, projectSecond_run, decide_eq_true_eq, List.length_eq_zero_iff]
  rfl

/-- **The port word of a list of ports** as a program, input `(ps, (offset, (table, ports)))`: the wrapper of a port
at the offset plus its address in the table. -/
def portCatProgram : Program PortIn (DecoProgram × ℕ) portInB (prodBitEncoding decoProgramBits NB) :=
  (appP portPsProgram (appP portDualsProgram portCatsProgram)).fanout portAddrProgram

/-- Running the program `portCatProgram` on `(ps, (off, (tbl, qs)))` returns `portCat (fun e => off +
tableAddr tbl e) 0 ps qs`. -/
theorem portCatProgram_run (ps : DecoProgram) (off : ℕ) (tbl : List (ℕ × ℕ)) (qs : List (ℕ × Bool)) :
    portCatProgram.run (ps, (off, (tbl, qs))) = portCat (fun e => off + tableAddr tbl e) 0 ps qs := by
  rw [portCat_closed]
  simp only [portCatProgram, Program.fanout_run, appP_run, portDualsProgram_run, portCatsProgram_run, portAddrProgram_run, List.append_assoc]
  rfl

/-! ## The letters written one by one -/

/-- The letter node and the concatenation of a letter in a map body, entry `(index, letter)`, input `(ps, letters)`. -/
def letterPairProgram : Program ((ℕ × (Letter × StrandStart)) × (DecoProgram × List (Letter × StrandStart))) (List DecoNode)
    (prodBitEncoding (prodBitEncoding NB LabB) (prodBitEncoding decoProgramBits (listBitEncoding LabB)))
    (listBitEncoding decoNodeBits) :=
  let iP : Program _ ℕ _ NB := (projectFirst NB _).comp (entProgram _)
  let tP : Program _ (Letter × StrandStart) _ LabB := (projectSecond NB _).comp (entProgram _)
  let L : Program _ ℕ _ NB := inProgram (lengthProgram (projectFirst _ _))
  let twoI : Program _ ℕ _ NB := natMulProgram (natProgram 2) iP
  consP (letterNodeP ((projectFirst PB _).comp tP) ((projectSecond PB _).comp tP))
    (singleProgram (catNodeP (ifProgram (isNatProgram iP 0) (natProgram 0) (subP (addP L twoI) (natProgram 1))) (addP L twoI)))

/-- Running the program `letterPairProgram` on `(a, x)` returns `letterPair 0 x.1.length a.1 a.2`. -/
@[simp] theorem letterPairProgram_run (a : ℕ × (Letter × StrandStart)) (x : DecoProgram × List (Letter × StrandStart)) :
    letterPairProgram.run (a, x) = letterPair 0 x.1.length a.1 a.2 := by
  by_cases h : a.1 = 0 <;> simp [letterPairProgram, letterPair, h]

/-- **Letters written one by one** as a program, input `(ps, letters)`, the first concatenated to the empty word. -/
def pushLettersProgram : Program (DecoProgram × List (Letter × StrandStart)) (DecoProgram × ℕ)
    (prodBitEncoding decoProgramBits (listBitEncoding LabB)) (prodBitEncoding decoProgramBits NB) :=
  let ps : Program _ DecoProgram _ decoProgramBits := projectFirst _ _
  let ls : Program _ (List (Letter × StrandStart)) _ (listBitEncoding LabB) := projectSecond _ _
  (appP ps (flattenProgram (mapWithProgram (enumProgram ls) letterPairProgram))).fanout
    (ifProgram (isNatProgram (lengthProgram ls) 0) (natProgram 0) (subP (addP (lengthProgram ps) (natMulProgram (natProgram 2) (lengthProgram ls))) (natProgram 1)))

/-- Running the program `pushLettersProgram` on `(ps, ls)` returns `pushLetters ps 0 ls`. -/
theorem pushLettersProgram_run (ps : DecoProgram) (ls : List (Letter × StrandStart)) :
    pushLettersProgram.run (ps, ls) = pushLetters ps 0 ls := by
  rw [pushLetters_closed]
  simp only [pushLettersProgram, Program.fanout_run, appP_run, flattenProgram_run, mapWithProgram_run, enumProgram_run, letterPairProgram_run,
    projectFirst_run, projectSecond_run, ifProgram_run, isNatProgram_run, lengthProgram_run, natProgram_run, subP_run, addP_run, natMulProgram_run,
    decide_eq_true_eq, List.length_eq_zero_iff]
  rw [map_enum_mapIdx ls (letterPair 0 ps.length)]
  rfl

/-! ## The fresh letters -/

/-- **The fresh letter of a letter of a recipe word**, input `(state, (w, s))`: the letter of the drawing, by one
descent, labelled by the fresh ribbon and the address of the copy of the letter. -/
def freshLetterProgram : Program (MacroState × (ℕ × ℕ)) (Letter × StrandStart) (prodBitEncoding macroStateBits
    (prodBitEncoding NB NB)) LabB :=
  let I := prodBitEncoding macroStateBits (prodBitEncoding NB NB)
  let p : Program _ MacroState I macroStateBits := projectFirst _ _
  let at_ : Program _ (Option (Letter × (ℕ × ℕ))) I (optionBitEncoding LabB) :=
    decoLetterAtProgram.comp ((drawingProgProgram.comp p).fanout (projectSecond _ _))
  let x : Program _ Letter I PB :=
    optCase at_ ((0, false), (0, 0)) ((projectFirst PB _).comp (projectFirst LabB I)) (constant I PB (0, false))
  x.fanout ((freshRibbonProgram.comp p).fanout virtAddrProgram)

/-- Under `hw` and `hs`, running the program `freshLetterProgram` on `(p, (w, s))` returns `freshLetter p
w s`. -/
theorem freshLetterProgram_run (p : MacroState) {w s : ℕ} (hw : w ∈ recipeAddrs p) (hs : s < (p.1.1.word w).length) :
    freshLetterProgram.run (p, (w, s)) = freshLetter p w s := by
  have hwl : w < p.1.1.length := by
    by_contra hge
    rw [WordProgram.word_of_le _ (by omega)] at hs
    exact absurd hs (Nat.not_lt_zero _)
  have hword : ((drawingProg p).word w).map Prod.fst = p.1.1.word w := by
    rw [word_eraseDecorated]
    have := drawingProg_word_min p w
    rw [min_eq_left hwl.le] at this
    exact this
  rw [freshLetter_virt p hw hs]
  simp only [freshLetterProgram, Program.fanout_run, Program.comp_run, projectFirst_run, projectSecond_run,
    freshRibbonProgram_run, virtAddrProgram_run p (y := (w, s)) hw hs, drawingProgProgram_run, optCase_run,
    decoLetterAtProgram_run, constant_run]
  congr 1
  rw [← drawingProg, ← hword, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases ((drawingProg p).word w)[s]? <;> rfl

/-- The bit encoding of a list of representatives. -/
abbrev RepsB : BitEncoding (List (ℕ × ℕ × ℕ)) := listBitEncoding (prodBitEncoding NB (prodBitEncoding NB NB))

/-- The input of the writer of the fresh nodes. -/
abbrev FreshIn := List Unit × (MacroState × List (ℕ × ℕ × ℕ))

/-- The bit encoding of the input of the writer of the fresh nodes. -/
abbrev FreshInB : BitEncoding FreshIn := prodBitEncoding (listBitEncoding unitBitEncoding) (prodBitEncoding
  macroStateBits RepsB)

/-- The letters of an interval of copies up to the budget, in a map body, entry the interval. -/
def freshRunProgram : Program ((ℕ × ℕ × ℕ) × FreshIn) (List (Letter × StrandStart)) (prodBitEncoding (prodBitEncoding NB
    (prodBitEncoding NB NB)) FreshInB) (listBitEncoding LabB) :=
  let r : Program _ (ℕ × ℕ × ℕ) _ (prodBitEncoding NB (prodBitEncoding NB NB)) := entProgram _
  let B : Program _ (List Unit) _ (listBitEncoding unitBitEncoding) := inProgram (projectFirst _ _)
  let p : Program _ MacroState _ macroStateBits := inProgram ((projectFirst _ _).comp (projectSecond _ _))
  let w : Program _ ℕ _ NB := (projectFirst NB _).comp r
  let s0 : Program _ ℕ _ NB := (projectFirst NB NB).comp ((projectSecond NB _).comp r)
  let n : Program _ ℕ _ NB := (projectSecond NB NB).comp ((projectSecond NB _).comp r)
  mapWithProgram ((framedPrefixRange unitBitEncoding).comp (n.fanout B))
    (freshLetterProgram.comp ((inProgram p).fanout ((inProgram w).fanout (addP (inProgram s0) (entProgram NB)))))

/-- **The fresh letters of the intervals of copies up to the budget** as a program, input `(budget, (state,
intervals))`. -/
def freshLettersProgram : Program FreshIn (List (Letter × StrandStart)) FreshInB (listBitEncoding LabB) :=
  flatMapWithProgram ((projectSecond _ _).comp (projectSecond _ _)) freshRunProgram

/-- Under `hreps`, running the program `freshLettersProgram` on `(B, (p, reps))` returns `repFreshB B p
reps`. -/
theorem freshLettersProgram_run (B : List Unit) (p : MacroState) (reps : List (ℕ × ℕ × ℕ))
    (hreps : ∀ r ∈ reps, r.1 ∈ recipeAddrs p ∧ r.2.1 + r.2.2 ≤ (p.1.1.word r.1).length) :
    freshLettersProgram.run (B, (p, reps)) = repFreshB B p reps := by
  unfold freshLettersProgram repFreshB
  rw [flatMapWithProgram_run]
  refine List.flatMap_congr fun r hr => ?_
  obtain ⟨hw, hle⟩ := hreps r hr
  simp only [freshRunProgram, mapWithProgram_run, Program.comp_run, Program.fanout_run, framedPrefixRange_run, entProgram_run, inProgram_run,
    projectFirst_run, projectSecond_run, addP_run]
  refine List.map_congr_left fun j hj => ?_
  rw [List.mem_range] at hj
  exact freshLetterProgram_run p hw (by omega)

/-- The dual of a labelled letter, in a map body. -/
def dualLabelledProgram : Program ((Letter × StrandStart) × FreshIn) (Letter × StrandStart) (prodBitEncoding LabB FreshInB)
    LabB :=
  let t : Program _ (Letter × StrandStart) _ LabB := entProgram _
  let x : Program _ Letter _ PB := (projectFirst PB _).comp t
  (((projectFirst NB BB).comp x).fanout (notP ((projectSecond NB BB).comp x))).fanout ((projectSecond PB _).comp t)

/-- Running the program `dualLabelledProgram` on `(t, y)` returns `dualLabelled t`. -/
theorem dualLabelledProgram_run (t : Letter × StrandStart) (y : FreshIn) : dualLabelledProgram.run (t, y) = dualLabelled t := by
  simp [dualLabelledProgram, dualLabelled]

/-! ## The sources -/

/-- The ports of all nodes of a state. -/
def allPortsProgram : Program MacroState (List (ℕ × Bool)) macroStateBits PortsB :=
  flatMapWithProgram DerivedProg.verticesP ((projectSecond _ _).comp (entProgram _))

/-- Running the program `allPortsProgram` on `p` returns `allPorts p`. -/
theorem allPortsProgram_run (p : MacroState) : allPortsProgram.run p = allPorts p := by
  simp only [allPortsProgram, flatMapWithProgram_run, DerivedProg.verticesP_run, Program.comp_run, entProgram_run, projectSecond_run]
  rfl

/-- **The sources of the compressed program** as a program (Lemma 14.34), input `(budget, (state, intervals))`. -/
def slpSourcesP : Program FreshIn (DecoProgram × (ℕ × ℕ × ℕ × ℕ)) FreshInB (prodBitEncoding decoProgramBits
    (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB NB)))) :=
  let I := FreshInB
  let p : Program _ MacroState I macroStateBits := (projectFirst _ _).comp (projectSecond _ _)
  let R : Program _ DecoProgram I decoProgramBits := ribbonReplayP.comp p
  let tbl : Program _ (List (ℕ × ℕ)) I tableB := DerivedProg.wrapperTableProgram.comp p
  let qs : Program _ (List (ℕ × Bool)) I PortsB := allPortsProgram.comp p
  let s1 : Program _ (DecoProgram × ℕ) I (prodBitEncoding decoProgramBits NB) :=
    portCatProgram.comp ((withFlipProgram.comp R).fanout ((natProgram 0).fanout (tbl.fanout qs)))
  let s2 : Program _ (DecoProgram × ℕ) I (prodBitEncoding decoProgramBits NB) :=
    portCatProgram.comp (((projectFirst _ _).comp s1).fanout ((lengthProgram R).fanout (tbl.fanout qs)))
  let fr : Program _ (List (Letter × StrandStart)) I (listBitEncoding LabB) := freshLettersProgram
  let s3 : Program _ (DecoProgram × ℕ) I (prodBitEncoding decoProgramBits NB) :=
    pushLettersProgram.comp (((projectFirst _ _).comp s2).fanout fr)
  let s4 : Program _ (DecoProgram × ℕ) I (prodBitEncoding decoProgramBits NB) :=
    pushLettersProgram.comp (((projectFirst _ _).comp s3).fanout (mapWithProgram fr dualLabelledProgram))
  ((projectFirst _ _).comp s4).fanout (((projectSecond _ _).comp s1).fanout (((projectSecond _ _).comp s2).fanout
    (((projectSecond _ _).comp s3).fanout ((projectSecond _ _).comp s4))))

/-- **The program computes the sources** when the budget covers the intervals of copies and every interval lies in a
recipe word. -/
theorem slpSourcesProgram_run (B : List Unit) (p : MacroState) (reps : List (ℕ × ℕ × ℕ))
    (hreps : ∀ r ∈ reps, r.1 ∈ recipeAddrs p ∧ r.2.1 + r.2.2 ≤ (p.1.1.word r.1).length)
    (hB : (reps.map fun r => r.2.2).sum ≤ B.length) :
    slpSourcesP.run (B, (p, reps)) = slpSources p reps := by
  have hwa : (fun e => 0 + tableAddr (DerivedProg.wrapperTableProgram.run p) e) = wrapperAddr p := by
    funext e
    rw [Nat.zero_add, DerivedProg.wrapperAddr_program]
  have hwa' : (fun e => (ribbonProgram p).length + tableAddr (DerivedProg.wrapperTableProgram.run p) e) =
      fun e => (ribbonProgram p).length + wrapperAddr p e := by
    funext e
    rw [DerivedProg.wrapperAddr_program]
  have hfr : freshLettersProgram.run (B, (p, reps)) = repFresh p reps := by
    rw [freshLettersProgram_run B p reps hreps, repFreshB_eq hB]
  simp only [slpSourcesP, Program.fanout_run, Program.comp_run, projectFirst_run, projectSecond_run, natProgram_run,
    lengthProgram_run, ribbonReplayProgram_run, withFlipProgram_run, allPortsProgram_run, portCatProgram_run, hwa, hwa', mapWithProgram_run, hfr,
    dualLabelledProgram_run, pushLettersProgram_run]
  rfl

end KeyRuns

end SymPlGH.Record.Direct
