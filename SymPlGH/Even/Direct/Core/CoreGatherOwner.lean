module

public import SymPlGH.Even.Direct.Core.CoreGatherLink
public import SymPlGH.Even.Direct.Core.CoreFuseProg
public import SymPlGH.Even.Direct.Tag3.Tag3ProgClear
public import SymPlGH.Even.Direct.GatherBigonRun

/-!
# The gather of one owner as a program

Theorem 14.10 and Lemmas 14.11 and 14.23: the gather of a fused
disk (`ReplayTable.FoldedExtraction.ownerGatherD`) fuses the disk; when the fused owner has a vacuum of the bank
`false`, it unglues that factor onto the born wire of the step and moves the vacuum out through the last strip of the
stem of `Q`. Its writers are programs on any input: the ungluing of the last factor through the current cup of the
vacuum (`unglueWriteLastProgram`, `unglueWriteLast`, with the leg through the current cup `cupSnakeProgram`) and the exit of a
vacuum (`exitVacProgram`, `ReplayTable.exitVac`, with the strips of `stripAtProgram`), with the stem after the exit (`exitStemProgram`).

On a state, a drawing with a table of its drawing data, the gather of one owner is a function of the state, the context
of the fusion of its disk and the fused node (`ownGatherL`), and a program (`ownGatherProgram`, `ownGatherProgram_run`). On a disk
the fusion takes, it writes data with the drawing data of the gather, the step after it, the owner after it, its born
wires and its events, and a ledger of the scale of the fused node (`ownGatherL_spec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

/-- The first `y`-name of the last link is the entry at the last index of the first `y`-names, with
    default zero. -/
theorem lastLinkY₁_eq (L : List StripLink) : lastLinkY₁ L = (L.map fun l => l.1).getD (L.length - 1) 0 := by
  unfold lastLinkY₁
  rw [List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD, List.getElem?_map]

/-- The second `y`-name of the last link is the entry at the last index of the second `y`-names,
    with default zero. -/
theorem lastLinkY₂_eq (L : List StripLink) : lastLinkY₂ L = (L.map fun l => l.2.1).getD (L.length - 1) 0 := by
  unfold lastLinkY₂
  rw [List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD, List.getElem?_map]

namespace CoreProg

open SymPlGH SymPlGH.NativeOwner SymPlGH.UnitEquation SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record SymPlGH.Record.Direct
open SymPlGH.Record.Direct.CompileProg (NB BB RB ifProgram ifProgram_run optCase optCase_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run singleProgram singleProgram_run consP consP_run
  subP subP_run addP addP_run)

/-! ## The writers of the ungluing and of the exit -/

section Writers

variable {I : Type} {eI : BitEncoding I}

/-- The leg through the current cup (`cupSnake`). -/
def cupSnakeProgram (κ e₀ w z : Program I ℕ eI NB) : Program I Expr eI exprBits :=
  exprCompProgram (exprTensorProgram (exprCouponProgram κ e₀ w) (exprIdProgram z)) (exprTensorProgram (exprIdProgram z) (exprCapProgram z))

/-- Running the program `cupSnakeProgram κ e₀ w z` on `i` returns `cupSnake (κ.run i) (e₀.run i) (w.run i)
(z.run i)`. -/
@[simp] theorem cupSnakeProgram_run (κ e₀ w z : Program I ℕ eI NB) (i : I) :
    (cupSnakeProgram κ e₀ w z).run i = cupSnake (κ.run i) (e₀.run i) (w.run i) (z.run i) := by
  simp [cupSnakeProgram, cupSnake]

/-- The recipe of an owner with its last factor unglued (`unglueLast`). -/
def unglueLastProgram (κ e₀ w : Program I ℕ eI NB) (vb J : Program I Expr eI exprBits) (y z : Program I ℕ eI NB) :
    Program I Expr eI exprBits :=
  exprCompProgram (exprTensorProgram vb (exprCupProgram y)) (exprTensorProgram J (cupSnakeProgram κ e₀ w z))

/-- Running the program `unglueLastProgram κ e₀ w vb J y z` on `i` returns the value of `unglueLast` given
in the statement. -/
@[simp] theorem unglueLastProgram_run (κ e₀ w : Program I ℕ eI NB) (vb J : Program I Expr eI exprBits)
    (y z : Program I ℕ eI NB) (i : I) :
    (unglueLastProgram κ e₀ w vb J y z).run i =
      unglueLast (κ.run i) (e₀.run i) (w.run i) (vb.run i) (J.run i) (y.run i) (z.run i) := by
  simp [unglueLastProgram, unglueLast]

/-- **The owner with its last factor unglued** onto the wire `r` through the current cup `κ`, read flagged as a new
last port. -/
def ungluedOwner (κ e₀ w : ℕ) (vb J : Expr) (y z : ℕ) (v : MacroVertex) (r : ℕ) : MacroVertex :=
  (.inr (unglueLast κ e₀ w vb J y z), v.2 ++ [(r, true)])

/-- The owner with its last factor unglued (`ungluedOwner`). -/
def ungluedOwnerProgram (κ e₀ w : Program I ℕ eI NB) (vb J : Program I Expr eI exprBits) (y z : Program I ℕ eI NB)
    (v : Program I MacroVertex eI VB) (r : Program I ℕ eI NB) : Program I MacroVertex eI VB :=
  ((sumInr NB exprBits).comp (unglueLastProgram κ e₀ w vb J y z)).fanout
    (appP ((projectSecond _ _).comp v) (singleProgram (portP r true)))

/-- Running the program `ungluedOwnerProgram κ e₀ w vb J y z v r` on `i` returns the value of
`ungluedOwner` given in the statement. -/
@[simp] theorem ungluedOwnerProgram_run (κ e₀ w : Program I ℕ eI NB) (vb J : Program I Expr eI exprBits)
    (y z : Program I ℕ eI NB) (v : Program I MacroVertex eI VB) (r : Program I ℕ eI NB) (i : I) :
    (ungluedOwnerProgram κ e₀ w vb J y z v r).run i =
      ungluedOwner (κ.run i) (e₀.run i) (w.run i) (vb.run i) (J.run i) (y.run i) (z.run i) (v.run i) (r.run i) := by
  simp [ungluedOwnerProgram, ungluedOwner]

/-- **The letter node of a born wire as a program** (`unglueLetter`): the first letter of the word at an address, read
from the windows of width one of the words of the program (Lemmas 14.23 and 14.37: one forward pass
gives the bounded windows of all
words, no word being expanded), as a letter node in its own orientation. -/
def unglueLetterP (ws : Program I WordProgram eI WPB) (y : Program I ℕ eI NB) :
    Program I (WordNode ℕ ℕ) eI wordNodeBits :=
  let win : Program I CompileProg.WInfo eI CompileProg.WIB :=
    (selectFramedListGetD CompileProg.WIB (CompileProg.winfo 1 [])).comp
      (y.fanout ((CompileProg.windowsProgram 1).comp ws))
  let hd : Program I Letter eI cportBits :=
    (selectFramedListGetD cportBits ((0 : ℕ), false)).comp
      ((constant _ NB 0).fanout ((projectFirst RB _).comp win))
  ifProgram ((projectSecond NB BB).comp hd) (letterNodeP ((projectFirst NB BB).comp hd) true)
    (letterNodeP ((projectFirst NB BB).comp hd) false)

/-- Running the program `unglueLetterP ws y` on `i` returns `unglueLetter ((ws.run i).word (y.run
i))`. -/
@[simp] theorem unglueLetterProgram_run (ws : Program I WordProgram eI WPB) (y : Program I ℕ eI NB) (i : I) :
    (unglueLetterP ws y).run i = unglueLetter ((ws.run i).word (y.run i)) := by
  have key : ∀ (l : List Letter) (d : Letter), l.getD 0 d = l.headD d := fun l d => by cases l <;> rfl
  have hw : ((CompileProg.windowsOf 1 (ws.run i))[y.run i]?.getD (CompileProg.winfo 1 [])).1[0]?.getD
      ((0 : ℕ), false) = ((ws.run i).word (y.run i)).headD ((0 : ℕ), false) := by
    rw [← List.getD_eq_getElem?_getD, ← List.getD_eq_getElem?_getD, CompileProg.windowsOf_getD, key,
      CompileProg.headD_winfo le_rfl]
  simp only [unglueLetterP, ifProgram_run, Program.comp_run, Program.fanout_run, constant_run,
    CompileProg.windowsProgram_run, selectFramedListGetD_run, letterNodeP_run, projectFirst_run, projectSecond_run]
  rw [hw, unglueLetter]
  cases ((ws.run i).word (y.run i)).headD ((0 : ℕ), false) with
  | mk a b => cases b <;> rfl

/-- **The ungluing writer, last factor** (`unglueWriteLast`). -/
def unglueWriteLastProgram (m : Program I Macro eI MB) (v : Program I MacroVertex eI VB) (vb J : Program I Expr eI exprBits)
    (κ ω x y r : Program I ℕ eI NB) : Program I Macro eI MB :=
  let ext : Program I Macro eI MB :=
    (appP (wordsP m) (consP (dualNodeP y) (consP (catNodeP (lengthProgram (wordsP m)) y)
      (singleProgram (unglueLetterP (wordsP m) y))))).fanout ((projectSecond _ _).comp m)
  replaceProgram ext (singleProgram v)
    (consP (ungluedOwnerProgram κ x (addP (lengthProgram (wordsP m)) (natProgram 1)) vb J y (lengthProgram (wordsP m)) v r)
      (singleProgram (labelNodeProgram ω (singleProgram (portP r false)))))
    (constant _ nsB []) (singleProgram (r.fanout (addP (lengthProgram (wordsP m)) (natProgram 2))))

/-- Running the program `unglueWriteLastProgram m v vb J κ ω x y r` on `i` returns the value of
`unglueWriteLast` given in the statement. -/
@[simp] theorem unglueWriteLastProgram_run (m : Program I Macro eI MB) (v : Program I MacroVertex eI VB)
    (vb J : Program I Expr eI exprBits) (κ ω x y r : Program I ℕ eI NB) (i : I) :
    (unglueWriteLastProgram m v vb J κ ω x y r).run i =
      unglueWriteLast (m.run i) (v.run i) (vb.run i) (J.run i) (κ.run i) (ω.run i) (x.run i) (y.run i) (r.run i) := by
  simp [unglueWriteLastProgram, unglueWriteLast, ungluedOwner, Macro.extendWords, unglueWords]

/-- **The exit of a vacuum through the last strip of a stem** (`ReplayTable.exitVac`). -/
def exitVacProgram (C : CoreLabels) (m : Program I Macro eI MB) (s : Program I Bool eI BB)
    (ℓ prev y₁ y₂ ω r x r'' : Program I ℕ eI NB) : Program I Macro eI MB :=
  replaceProgram m (consP (stripAtProgram C s ℓ y₁ y₂ prev) (singleProgram (labelNodeProgram ω (singleProgram (portP r false)))))
    (consP (stripAtProgram C s x y₁ y₂ prev)
      (consP (stripAtProgram C s ℓ r r'' x) (singleProgram (labelNodeProgram ω (singleProgram (portP r'' false))))))
    (constant _ nsB []) (consP (x.fanout (addressProgram m ℓ)) (singleProgram (r''.fanout (addressProgram m r))))

/-- Running the program `exitVacProgram (ofTable T) m s ℓ prev y₁ y₂ ω r x r''` on `i` returns the value
of `T.exitVac` given in the statement. -/
theorem exitVacProgram_run {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (m : Program I Macro eI MB)
    (s : Program I Bool eI BB) (ℓ prev y₁ y₂ ω r x r'' : Program I ℕ eI NB) (i : I) :
    (exitVacProgram (ofTable T) m s ℓ prev y₁ y₂ ω r x r'').run i =
      T.exitVac (m.run i) (s.run i) (ℓ.run i) (prev.run i) (y₁.run i) (y₂.run i) (ω.run i) (r.run i) (x.run i)
        (r''.run i) := by
  simp [exitVacProgram, ReplayTable.exitVac, ReplayTable.exitOld, ReplayTable.exitNew, stripAtProgram_run]

/-- A link of a stem from its two `Y` ribbons, its leg and its flag. -/
def linkProgram (a b c : Program I ℕ eI NB) (f : Bool) : Program I StripLink eI LinkB :=
  a.fanout (b.fanout (c.fanout (constant _ BB f)))

/-- Running the program `linkProgram a b c f` on `i` returns `(a.run i, b.run i, c.run i, f)`. -/
@[simp] theorem linkProgram_run (a b c : Program I ℕ eI NB) (f : Bool) (i : I) :
    (linkProgram a b c f).run i = (a.run i, b.run i, c.run i, f) := rfl

/-- **The stem after the exit** (`exitStem`). -/
def exitStemProgram (pre : Program I (List StripLink) eI linksB) (y₁ y₂ x r r'' ℓ : Program I ℕ eI NB) :
    Program I (List StripLink) eI linksB :=
  appP pre (consP (linkProgram y₁ y₂ x false) (singleProgram (linkProgram r r'' ℓ false)))

/-- Running the program `exitStemProgram pre y₁ y₂ x r r'' ℓ` on `i` returns the value of `exitStem` given
in the statement. -/
@[simp] theorem exitStemProgram_run (pre : Program I (List StripLink) eI linksB) (y₁ y₂ x r r'' ℓ : Program I ℕ eI NB)
    (i : I) : (exitStemProgram pre y₁ y₂ x r r'' ℓ).run i =
      exitStem (pre.run i) (y₁.run i) (y₂.run i) (x.run i) (r.run i) (r''.run i) (ℓ.run i) := by
  simp [exitStemProgram, exitStem]

/-- A stem without its last link. -/
def dropLastProgram (l : Program I (List StripLink) eI linksB) : Program I (List StripLink) eI linksB :=
  takeP (subP (lengthProgram l) (natProgram 1)) l

/-- Running the program `dropLastProgram l` on `i` returns `(l.run i).dropLast`. -/
@[simp] theorem dropLastProgram_run (l : Program I (List StripLink) eI linksB) (i : I) :
    (dropLastProgram l).run i = (l.run i).dropLast := by
  simp [dropLastProgram, List.dropLast_eq_take]

/-- The first `Y` ribbon of the last link of a stem (`lastLinkY₁`). -/
def lastY₁P (l : Program I (List StripLink) eI linksB) : Program I ℕ eI NB :=
  getDP (subP (lengthProgram l) (natProgram 1)) (mapWithProgram l (linkY₁P.comp (entProgram LinkB))) 0

/-- Running the program `lastY₁P l` on `i` returns `lastLinkY₁ (l.run i)`. -/
@[simp] theorem lastY₁P_run (l : Program I (List StripLink) eI linksB) (i : I) :
    (lastY₁P l).run i = lastLinkY₁ (l.run i) := by
  simp [lastY₁P, lastLinkY₁_eq]

/-- The second `Y` ribbon of the last link of a stem (`lastLinkY₂`). -/
def lastY₂P (l : Program I (List StripLink) eI linksB) : Program I ℕ eI NB :=
  getDP (subP (lengthProgram l) (natProgram 1)) (mapWithProgram l (linkY₂P.comp (entProgram LinkB))) 0

/-- Running the program `lastY₂P l` on `i` returns `lastLinkY₂ (l.run i)`. -/
@[simp] theorem lastY₂P_run (l : Program I (List StripLink) eI linksB) (i : I) :
    (lastY₂P l).run i = lastLinkY₂ (l.run i) := by
  simp [lastY₂P, lastLinkY₂_eq]

end Writers

/-! ## The gather of one owner -/

section Owner

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (tab : FuseTables) {G : Type} [CommGroup G]
  [Fintype (CommGroup.torsion G)] {k : ℕ} (lt : ScaleLedgers G k)

/-- **The current cup of a vacuum** (`FuseTables.cupOf`). -/
def cupOfProgram {I : Type} {eI : BitEncoding I} (ω : Program I ℕ eI NB) : Program I ℕ eI NB :=
  lookupDP ω (constant eI (listBitEncoding (prodBitEncoding NB NB)) tab.currentCup) (natProgram 0)

/-- Running the program `cupOfProgram tab ω` on `i` returns `tab.cupOf (ω.run i)`. -/
@[simp] theorem cupOfProgram_run {I : Type} {eI : BitEncoding I} (ω : Program I ℕ eI NB) (i : I) :
    (cupOfProgram tab ω).run i = tab.cupOf (ω.run i) := by
  simp [cupOfProgram, FuseTables.cupOf]

/-- The disk of a fusion: its nodes, its internal ribbons and its boundary ports. -/
abbrev DiskIn := List MacroVertex × (List ℕ × List (ℕ × Bool))

/-- The encoding of the disk of a fusion. -/
abbrev diskInB : BitEncoding DiskIn := prodBitEncoding VsB (prodBitEncoding nsB RB)

/-- The dart `Q` of the exit, with its shore and its name. -/
abbrev QCtx := ℕ × (Bool × ℕ)

/-- The encoding of the dart of the exit. -/
abbrev qCB : BitEncoding QCtx := prodBitEncoding NB (prodBitEncoding BB NB)

/-- **The input of the gather of one owner**: the state, the dart `Q`, the base and the step, and the disk. -/
abbrev GOwnIn := CS × (QCtx × ((ℕ × ℕ) × DiskIn))

/-- The encoding of the input of the gather of one owner. -/
abbrev gOwnInB : BitEncoding GOwnIn := prodBitEncoding cSB (prodBitEncoding qCB (prodBitEncoding (prodBitEncoding NB NB)
  diskInB))

/-- The born wires of a gather with their words. -/
abbrev bornB : BitEncoding (List (ℕ × Word)) := listBitEncoding (prodBitEncoding NB (listBitEncoding PortB))

/-- **The output of the gather of one owner**: the state, the step after it, the owner after it, its born wires, its
events and a ledger of its scale. -/
abbrev GOwnOut (G : Type) [CommGroup G] (k : ℕ) :=
  CS × (ℕ × (MacroVertex × (List (ℕ × Word) × (List WiringEvent × ScalarLedger G k))))

/-- The encoding of the output of the gather of one owner. -/
abbrev gOwnOutB (G : Type) [CommGroup G] [Fintype (CommGroup.torsion G)] (k : ℕ) : BitEncoding (GOwnOut G k) :=
  prodBitEncoding cSB (prodBitEncoding NB (prodBitEncoding VB (prodBitEncoding bornB
    (prodBitEncoding (listBitEncoding wiringEventBits) (scalarLedgerBits G k)))))

/-- The data at a dart after the exit through it: the stem replaced. -/
def exitData (r : DartData) (stem : List StripLink) : DartData := (r.1, r.2.1, r.2.2.1, stem, r.2.2.2.2)

/-- **The gather of one owner on a state** (`ReplayTable.FoldedExtraction.ownerGatherD`), read off the context of the
fusion of its disk and the fused node: the fusion; when the fused node has a vacuum `ω` of the bank `false`, the
ungluing onto the wire `r` of the step `kk` through the current cup of `ω` and the exit of the vacuum through the last
strip of the stem of `Q`, of the shore `sQ` and the name `nQ`; the step after it, the owner after it, its born wires,
its events and the ledger of the scale. -/
def ownGatherL (m : Macro) (t : DataTab) (Q : ℕ) (sQ : Bool) (nQ b kk : ℕ) (O : List MacroVertex) (IO : List ℕ)
    (Bd : List (ℕ × Bool)) : GOwnOut G k :=
  match (fusedNodeL tab lt (fuseCtx tab m O IO Bd) O IO Bd).2.2.2.1 with
  | none => ((fuseWriteL tab lt m O IO Bd, t), kk, fusedOwnerL tab lt (fuseCtx tab m O IO Bd) O IO Bd, [], [],
      (fusedNodeL tab lt (fuseCtx tab m O IO Bd) O IO Bd).2.2.2.2)
  | some ω =>
    let c := fuseCtx tab m O IO Bd
    let node := fusedNodeL tab lt c O IO Bd
    let m₁ := fuseWriteL tab lt m O IO Bd
    let owner := fusedOwnerL tab lt c O IO Bd
    let vb := vexprL tab c node.2.2.1
    let e₀ := (c.addrs tab.vacLetters).e₀
    let y := (c.addrs tab.vacLetters).letter (tab.letterOf ω) true
    let κ := tab.cupOf ω
    let pre := (tabAt t Q).2.2.2.1.dropLast
    let y₁ := lastLinkY₁ (tabAt t Q).2.2.2.1
    let y₂ := lastLinkY₂ (tabAt t Q).2.2.2.1
    ((T.exitVac (unglueWriteLast m₁ owner vb node.2.1 κ ω e₀ y (sweepName b kk 0)) sQ (legName nQ)
        (linkEnd (tabAt t Q).2.2.1 pre) y₁ y₂ ω (sweepName b kk 0) (sweepName b (kk + 1) 0) (sweepName b (kk + 1) 1),
      tabUpdate t id [Q] fun j => if j = Q then exitData (tabAt t Q)
        (exitStem pre y₁ y₂ (sweepName b (kk + 1) 0) (sweepName b kk 0) (sweepName b (kk + 1) 1) (legName nQ))
        else tabAt t j),
      kk + 2, ungluedOwner κ e₀ (m₁.1.length + 1) vb node.2.1 y m₁.1.length owner (sweepName b kk 0),
      [(sweepName b kk 0, [(tab.letterOf ω, true)])], exitEvents (sweepName b kk 0) 1 (sweepName b (kk + 1) 1),
      node.2.2.2.2)

section Fields

variable {I : Type} {eI : BitEncoding I} (x : Program I GOwnIn eI gOwnInB)

/-- The state. -/
def goSt : Program I CS eI cSB := (projectFirst cSB _).comp x
/-- The drawing. -/
def goM : Program I Macro eI MB := (projectFirst MB dTB).comp (goSt x)
/-- The table of drawing data. -/
def goT : Program I DataTab eI dTB := (projectSecond MB dTB).comp (goSt x)
/-- The dart `Q`. -/
def goQ : Program I ℕ eI NB := (projectFirst NB _).comp ((projectFirst qCB _).comp ((projectSecond cSB _).comp x))
/-- The shore of `Q`. -/
def goS : Program I Bool eI BB :=
  (projectFirst BB NB).comp ((projectSecond NB _).comp ((projectFirst qCB _).comp ((projectSecond cSB _).comp x)))
/-- The name of `Q`. -/
def goN : Program I ℕ eI NB :=
  (projectSecond BB NB).comp ((projectSecond NB _).comp ((projectFirst qCB _).comp ((projectSecond cSB _).comp x)))
/-- The base. -/
def goB : Program I ℕ eI NB :=
  (projectFirst NB NB).comp ((projectFirst _ diskInB).comp ((projectSecond qCB _).comp ((projectSecond cSB _).comp x)))
/-- The step. -/
def goK : Program I ℕ eI NB :=
  (projectSecond NB NB).comp ((projectFirst _ diskInB).comp ((projectSecond qCB _).comp ((projectSecond cSB _).comp x)))
/-- The input of the fusion: the drawing and the disk. -/
def goX : Program I FuseIn eI fuseInB :=
  (goM x).fanout ((projectSecond _ diskInB).comp ((projectSecond qCB _).comp ((projectSecond cSB _).comp x)))

/-- Running the program `goM x` on `i` returns `(x.run i).1.1`. -/
@[simp] theorem goM_run (i : I) : (goM x).run i = (x.run i).1.1 := rfl
/-- Running the program `goT x` on `i` returns `(x.run i).1.2`. -/
@[simp] theorem goT_run (i : I) : (goT x).run i = (x.run i).1.2 := rfl
/-- Running the program `goQ x` on `i` returns `(x.run i).2.1.1`. -/
@[simp] theorem goQ_run (i : I) : (goQ x).run i = (x.run i).2.1.1 := rfl
/-- Running the program `goS x` on `i` returns `(x.run i).2.1.2.1`. -/
@[simp] theorem goS_run (i : I) : (goS x).run i = (x.run i).2.1.2.1 := rfl
/-- Running the program `goN x` on `i` returns `(x.run i).2.1.2.2`. -/
@[simp] theorem goN_run (i : I) : (goN x).run i = (x.run i).2.1.2.2 := rfl
/-- Running the program `goB x` on `i` returns `(x.run i).2.2.1.1`. -/
@[simp] theorem goB_run (i : I) : (goB x).run i = (x.run i).2.2.1.1 := rfl
/-- Running the program `goK x` on `i` returns `(x.run i).2.2.1.2`. -/
@[simp] theorem goK_run (i : I) : (goK x).run i = (x.run i).2.2.1.2 := rfl
/-- Running the program `goX x` on `i` returns `((x.run i).1.1, (x.run i).2.2.2)`. -/
@[simp] theorem goX_run (i : I) : (goX x).run i = ((x.run i).1.1, (x.run i).2.2.2) := rfl

end Fields

/-- The context of the fusion of the disk. -/
def goCtxProgram : Program GOwnIn FCtx gOwnInB fCtxBits := (fuseCtxProgram tab).comp (goX (Program.identity gOwnInB))

/-- The fused node of the disk. -/
def goNodeProgram : Program GOwnIn (NodeL G k) gOwnInB (nodeLB G k) :=
  (fusedNodeLP tab lt).comp ((goCtxProgram tab).fanout (goX (Program.identity gOwnInB)))

/-- The fusion of the disk. -/
def goOutProgram : Program GOwnIn (FuseOut G k) gOwnInB (fuseOutB G k) := (fuseP tab lt).comp (goX (Program.identity gOwnInB))

/-- **The gather of one owner when its vacuum leaves**: the input with the vacuum `ω`. -/
def ownSomeProgram (C : CoreLabels) : Program (ℕ × GOwnIn) (GOwnOut G k) (prodBitEncoding NB gOwnInB) (gOwnOutB G k) :=
  let y : Program (ℕ × GOwnIn) GOwnIn (prodBitEncoding NB gOwnInB) gOwnInB := projectSecond NB gOwnInB
  let ω : Program (ℕ × GOwnIn) ℕ (prodBitEncoding NB gOwnInB) NB := projectFirst NB gOwnInB
  let c := (goCtxProgram tab).comp y
  let node := (goNodeProgram tab lt).comp y
  let out := (goOutProgram tab lt).comp y
  let m₁ : Program (ℕ × GOwnIn) Macro (prodBitEncoding NB gOwnInB) MB := (projectFirst _ _).comp out
  let owner : Program (ℕ × GOwnIn) MacroVertex (prodBitEncoding NB gOwnInB) VB :=
    (projectFirst _ _).comp ((projectSecond _ _).comp out)
  let pay : Program (ℕ × GOwnIn) (PayL G k) (prodBitEncoding NB gOwnInB) (payLB G k) := (projectSecond _ _).comp node
  let vb := vexprLP tab c (payFbProgram pay)
  let J := payMapProgram pay
  let wy := letterAddrProgram c tab.vacLetters (vacLetterProgram tab ω) (constant _ BB true)
  let e₀ := ctxLenProgram c
  let κ := cupOfProgram tab ω
  let b := goB y
  let kk := goK y
  let r := sweepNameProgram b kk (natProgram 0)
  let x := sweepNameProgram b (addP kk (natProgram 1)) (natProgram 0)
  let r'' := sweepNameProgram b (addP kk (natProgram 1)) (natProgram 1)
  let dQ := tabAtProgram (goT y) (goQ y)
  let stem := ddStemProgram dQ
  let pre := dropLastProgram stem
  let ℓ := legNameProgram (goN y)
  let m₃ := exitVacProgram C (unglueWriteLastProgram m₁ owner vb J κ ω e₀ wy r) (goS y) ℓ (linkEndProgram (ddRootProgram dQ) pre)
    (lastY₁P stem) (lastY₂P stem) ω r x r''
  let newStem := exitStemProgram pre (lastY₁P stem) (lastY₂P stem) x r r'' ℓ
  let F : Program (ℕ × (ℕ × GOwnIn)) DartData (prodBitEncoding NB (prodBitEncoding NB gOwnInB)) dDB :=
    ifEqProgram (entProgram NB) (inProgram (goQ y))
      (mkDDP (ddHostInProgram (inProgram dQ)) (ddLegsProgram (inProgram dQ)) (ddRootProgram (inProgram dQ)) (inProgram newStem) (ddFringeProgram (inProgram dQ)))
      (tabAtProgram (inProgram (goT y)) (entProgram NB))
  let t₃ := tabUpdateProgram (goT y) idDD (singleProgram (goQ y)) F
  let letter : Program (ℕ × GOwnIn) Letter (prodBitEncoding NB gOwnInB) PortB :=
    (vacLetterProgram tab ω).fanout (constant _ BB true)
  (m₃.fanout t₃).fanout ((addP kk (natProgram 2)).fanout
    ((ungluedOwnerProgram κ e₀ (addP (lengthProgram (wordsP m₁)) (natProgram 1)) vb J wy (lengthProgram (wordsP m₁)) owner r).fanout
      ((singleProgram (r.fanout (singleProgram letter))).fanout ((contEventsProgram r (natProgram 1) (singleProgram r'')).fanout
        ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
          out))))))))

/-- **The gather of one owner as a program** (`ownGatherL`). -/
def ownGatherProgram (C : CoreLabels) : Program GOwnIn (GOwnOut G k) gOwnInB (gOwnOutB G k) :=
  let out := goOutProgram tab lt
  let fa : Program GOwnIn (Option ℕ) gOwnInB optNB :=
    (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp out)))
  optCase fa 0 (ownSomeProgram tab lt C)
    ((((projectFirst _ _).comp out).fanout (goT (Program.identity gOwnInB))).fanout
      ((goK (Program.identity gOwnInB)).fanout (((projectFirst _ _).comp ((projectSecond _ _).comp out)).fanout
        ((constant _ bornB []).fanout ((constant _ (listBitEncoding wiringEventBits) []).fanout
          ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
            out)))))))))

/-- Running the program `goOutProgram tab lt` on `y` returns `(fuseP tab lt).run (y.1.1, y.2.2.2)`. -/
theorem goOutProgram_run (y : GOwnIn) : (goOutProgram tab lt).run y = (fuseP tab lt).run (y.1.1, y.2.2.2) := by
  simp only [goOutProgram, Program.comp_run, goX_run, Program.identity_run]

/-- Running the program `goCtxProgram tab` on `(st, (q, (nums, (O, (IO, Bd)))))` returns `fuseCtx tab st.1
O IO Bd`. -/
theorem goCtxProgram_run (st : CS) (q : QCtx) (nums : ℕ × ℕ) (O : List MacroVertex) (IO : List ℕ)
    (Bd : List (ℕ × Bool)) : (goCtxProgram tab).run (st, (q, (nums, (O, (IO, Bd))))) = fuseCtx tab st.1 O IO Bd :=
  fuseCtxProgram_run tab (st.1, (O, (IO, Bd)))

/-- Running the program `goNodeProgram tab lt` on `(st, (q, (nums, (O, (IO, Bd)))))` returns `fusedNodeL
tab lt (fuseCtx tab st.1 O IO Bd) O IO Bd`. -/
theorem goNodeProgram_run (st : CS) (q : QCtx) (nums : ℕ × ℕ) (O : List MacroVertex) (IO : List ℕ)
    (Bd : List (ℕ × Bool)) : (goNodeProgram tab lt).run (st, (q, (nums, (O, (IO, Bd))))) =
    fusedNodeL tab lt (fuseCtx tab st.1 O IO Bd) O IO Bd := by
  simp only [goNodeProgram, Program.comp_run, Program.fanout_run, goCtxProgram_run, goX_run, Program.identity_run]
  exact fusedNodeLP_run tab lt _ _ _ _ _

/-- **The program of the gather of one owner computes it.** -/
theorem ownGatherProgram_run (st : CS) (q : QCtx) (nums : ℕ × ℕ) (O : List MacroVertex) (IO : List ℕ)
    (Bd : List (ℕ × Bool)) :
    (ownGatherProgram tab lt (ofTable T)).run (st, (q, (nums, (O, (IO, Bd))))) =
      ownGatherL T tab lt st.1 st.2 q.1 q.2.1 q.2.2 nums.1 nums.2 O IO Bd := by
  obtain ⟨m, t⟩ := st
  obtain ⟨Q, sQ, nQ⟩ := q
  obtain ⟨b, kk⟩ := nums
  unfold ownGatherProgram ownGatherL
  rw [optCase_run]
  simp only [Program.comp_run, goOutProgram_run, fuseProgram_run_eq, projectFirst_run, projectSecond_run]
  cases hfa : (fusedNodeL tab lt (fuseCtx tab m O IO Bd) O IO Bd).2.2.2.1 with
  | none =>
    simp [goT_run, goK_run, Program.identity_run, goOutProgram_run, fuseProgram_run_eq]
  | some ω =>
    simp only [ownSomeProgram, Program.comp_run, Program.fanout_run, goOutProgram_run, fuseProgram_run_eq, goNodeProgram_run, goCtxProgram_run,
      projectFirst_run, projectSecond_run, exitVacProgram_run, unglueWriteLastProgram_run, vexprLP_run, payFbProgram_run, payMapProgram_run,
      letterAddrProgram_run, vacLetterProgram_run, constant_run, sweepNameProgram_run, addP_run, natProgram_run, goB_run, goK_run, goT_run,
      goQ_run, goS_run, goN_run, tabAtProgram_run, ddStemProgram_run, ddRootProgram_run, dropLastProgram_run, legNameProgram_run, linkEndProgram_run,
      lastY₁P_run, lastY₂P_run, tabUpdateProgram_run, idDD_run, singleProgram_run, ifEqProgram_run, entProgram_run, inProgram_run, mkDDP_run,
      ddHostInProgram_run, ddLegsProgram_run, ddFringeProgram_run, exitStemProgram_run, ungluedOwnerProgram_run, lengthProgram_run, wordsP_run,
      contEventsProgram_run, Program.identity_run, cupOfProgram_run, ctxLenProgram_run]
    rfl

/-! ## The gather of one owner is the gather -/

variable {T}

omit [Fintype (CommGroup.torsion G)] in
/-- **The gather of one owner on a state is the gather of the owner** (Section 14):
on a disk the fusion takes, with tables and ledgers of the folded extraction, it writes data with the drawing data of
the gather of the owner on the data of the state, at the dart `Q` of the bigon; it gives the step after the gather, the
owner after it, its born wires and its events; and the value of its ledger is the scale of the fused node. -/
theorem ownGatherL_spec (X : T.FoldedExtraction) (val : ScalarLedger G k →* K) (htab : tab.Correct T X)
    (hlt : lt.Correct X val) (M : LiveMap) (d : ℕ) (m : Macro) (t : DataTab) (b kk : ℕ) (O rest : List MacroVertex)
    (IO : List ℕ) (Bd : List (ℕ × Bool)) (wf : m.WellFormed) {Z : List MacroVertex} (hn : m.2.2.Perm (O ++ Z))
    (kinds : ∀ v ∈ O, X.FuseNode m.1 (macroWord m) v)
    (port_in : ∀ v ∈ O, ∀ q ∈ v.2, q.1 ∈ IO ++ Bd.map Prod.fst)
    (in_names : ∀ e ∈ IO ++ Bd.map Prod.fst, e ∈ m.2.1.map Prod.fst)
    (oldBased : ∀ e ∈ IO ++ Bd.map Prod.fst, (∀ a ∈ macroWord m e, a.1 ∈ T.oldLetters) ∧
      PathChain T.letterPath 1 (macroWord m e)) :
    let r := ownGatherL T tab lt m t (M.bigonQ d) (M.shore (M.bigonQ d)) (M.name (M.bigonQ d)) b kk O IO Bd
    (X.ownerGatherD M (toClear m t) d b kk O rest IO Bd).1.SameCore (toClearS r.1) ∧
      r.2.1 = (X.ownerGatherD M (toClear m t) d b kk O rest IO Bd).2 ∧
      r.2.2.1 = X.ownerAfter (toClear m t) b kk O rest IO Bd ∧
      r.2.2.2.1 = X.ownerBorn (toClear m t) b kk O IO Bd ∧
      r.2.2.2.2.1 = X.ownerEvents (toClear m t) b kk O IO Bd ∧
      val r.2.2.2.2.2 = (X.fusedNode m O IO Bd).2.scale := by
  dsimp only
  obtain ⟨e, ok⟩ := fusedNodeL_eq (val := val) htab hlt m O IO Bd wf hn kinds port_in in_names oldBased
  have L := fuse_loop_env htab hlt m O IO Bd wf hn in_names oldBased
  have hW := fuseWriteL_eq (val := val) htab hlt m O IO Bd wf hn kinds port_in in_names oldBased
  have hO := fusedOwnerL_eq (val := val) htab hlt m O IO Bd wf hn kinds port_in in_names oldBased
  have e2 : toNF val (fusedNodeL tab lt (fuseCtx tab m O IO Bd) O IO Bd).2 = (X.fusedNode m O IO Bd).2 :=
    congrArg Prod.snd e
  have hfa : (X.fusedNode m O IO Bd).2.fa = (fusedNodeL tab lt (fuseCtx tab m O IO Bd) O IO Bd).2.2.2.1 := by
    rw [← e2]; rfl
  have hfb : (X.fusedNode m O IO Bd).2.fb = (fusedNodeL tab lt (fuseCtx tab m O IO Bd) O IO Bd).2.2.1 := by
    rw [← e2]; rfl
  have hmap : (X.fusedNode m O IO Bd).2.map = (fusedNodeL tab lt (fuseCtx tab m O IO Bd) O IO Bd).2.1 := by
    rw [← e2]; rfl
  have hsc : (X.fusedNode m O IO Bd).2.scale = val (fusedNodeL tab lt (fuseCtx tab m O IO Bd) O IO Bd).2.2.2.2 := by
    rw [← e2]; rfl
  have okfb : T.FactorOK true (fusedNodeL tab lt (fuseCtx tab m O IO Bd) O IO Bd).2.2.1 := hfb ▸ ok.2.1
  have okfa : T.FactorOK false (fusedNodeL tab lt (fuseCtx tab m O IO Bd) O IO Bd).2.2.2.1 := hfa ▸ ok.2.2
  have hvb : vexprL tab (fuseCtx tab m O IO Bd) (fusedNodeL tab lt (fuseCtx tab m O IO Bd) O IO Bd).2.2.1 =
      X.vexprE (X.fuseF m O IO Bd) (X.fusedNode m O IO Bd).2.fb := by
    rw [hfb]
    exact L.env.vexprL_eq okfb
  unfold ReplayTable.FoldedExtraction.ownerGatherD ReplayTable.FoldedExtraction.ownerAfter
    ReplayTable.FoldedExtraction.ownerBorn ReplayTable.FoldedExtraction.ownerEvents ownGatherL
  simp only [toClear_m]
  rw [hfa]
  have hF : ∀ (F : ℕ → DartData), (∀ j, j ≠ M.bigonQ d → F j = tabAt t j) →
      ∀ j, j ∉ [M.bigonQ d] → F j = id (tabAt t j) :=
    fun F hF j hj => hF j (fun h => hj (h ▸ List.mem_singleton_self _))
  cases hω : (fusedNodeL tab lt (fuseCtx tab m O IO Bd) O IO Bd).2.2.2.1 with
  | none =>
    dsimp only
    refine ⟨⟨?_, rfl, rfl, rfl, rfl, rfl⟩, rfl, hO, rfl, rfl, hsc.symm⟩
    show X.fuseWrite m O IO Bd = fuseWriteL tab lt m O IO Bd
    exact hW.symm
  | some ω =>
    have hωv : ω ∈ T.vacua false := okfa ω hω
    have hy : ((fuseCtx tab m O IO Bd).addrs tab.vacLetters).letter (tab.letterOf ω) true =
        (X.fuseF m O IO Bd).letter (X.vacLetter ω) true := by
      rw [L.env.addrs, htab.letterOf_eq hωv]
    have hlet : tab.letterOf ω = X.vacLetter ω := htab.letterOf_eq hωv
    have he₀ : ((fuseCtx tab m O IO Bd).addrs tab.vacLetters).e₀ = (X.fuseF m O IO Bd).e₀ := by rw [L.env.addrs]
    have hκ : tab.cupOf ω = X.currentCup ω := htab.cupOf_eq hωv
    dsimp only
    rw [hvb, hy, hlet, he₀, hκ, hW, hO, ← hmap]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, rfl, rfl, rfl, hsc.symm⟩
    · rfl
    all_goals
      funext j
      simp only [toClearS, toClear_hostIn, toClear_legs, toClear_root, toClear_stem, toClear_fringe]
      rw [tabAt_tabUpdate _ _ _ _ (hF _ fun j hj => by simp [hj])]
      by_cases hj : j = M.bigonQ d
      · subst hj
        simp [ReplayTable.exitD, ReplayTable.unglueD, ReplayTable.FoldedExtraction.fuseD, exitData]
      · simp [ReplayTable.exitD, ReplayTable.unglueD, ReplayTable.FoldedExtraction.fuseD, hj]

end Owner

end CoreProg

end SymPlGH.Record.Direct
