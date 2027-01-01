module

public import SymPlGH.Even.Direct.Cut.CutKeySegsC2
public import SymPlGH.Even.Direct.Cut.CutSysProgram
public import SymPlGH.Even.Direct.Compile.CompileProgramWindowsFold
public import SymPlGH.Complexity.Structured.NaturalDivision
public import SymPlGH.Complexity.Structured.FramedListOptionalLookup

/-!
# The segments of a leaf as programs

Lemma 14.23 (prefix counts and selection by retained index descend one path). The segments at the word
nodes of a leaf of an owner recipe are computed from the context of the recipe, the first coordinate of the block of
the owner, the windows of the words and the table of word nodes (`LCx`, `leafSegsProgram`, `leafSegsProgram_run`): a run by the
number of letters off the rails before its word and in the prefix of its word (`runKP`), a letter by the difference
of two prefix counts (`letterKP`), the segments of the other tables by a lookup in a finite table at the windows
(`lookupGP`). The segment at the input of a leaf likewise (`leafInSegsProgram`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CutGraph

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Algorithm.Bands SymPlGH.Evaluation.Odd.Record
open SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB RB WPB ifProgram ifProgram_run andP andP_run optCase optCase_run prefOffProgram
  prefOffProgram_run WInfo winfo windowsOf WIB wIsB)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run flatMapWithProgram
  flatMapWithProgram_run filterWithProgram filterWithProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run addP addP_run subP subP_run ltP ltP_run singleProgram
  singleProgram_run consP consP_run appP appP_run isNatProgram isNatProgram_run notP notP_run slotBits)
open SymPlGH.Record.Direct.JoinProg (jCtxB cDeco cDeco_run cNret cNret_run cBaseProgram cBaseProgram_run cLenProgram cLenProgram_run cCntProgram
  cCntProgram_run)

/-! ## Small programs -/

section Small

variable {L : ExactFieldPresentation} {R : RecordDatum L} {I : Type} {eI : BitEncoding I}

/-- **A run segment from its fields.** -/
def mkRunSegProgram (st len : Program I ℕ eI NB) (rev d : Program I Bool eI BB) (g : Program I AccTerm eI accTermBits) :
    Program I (ReadSeg R) eI (readSegBits R) :=
  Program.ofEncodedWord (readSegBits R)
    ((encodeAsBits (rSCB R)).comp ((constant eI (optionBitEncoding (slotBits (R := R))) none).fanout
      (st.fanout (len.fanout (rev.fanout (d.fanout g))))))
    (fun i => .run (st.run i) (len.run i) (rev.run i) (d.run i) (g.run i))
    (fun i => by simp only [Program.comp_run, encodeAsBits_run, Program.fanout_run, constant_run]; rfl)

/-- Running the program `mkRunSegProgram st len rev d g` on `i` returns `.run (st.run i) (len.run i)
(rev.run i) (d.run i) (g.run i)`. -/
@[simp] theorem mkRunSegProgram_run (st len : Program I ℕ eI NB) (rev d : Program I Bool eI BB)
    (g : Program I AccTerm eI accTermBits) (i : I) :
    (mkRunSegProgram (R := R) st len rev d g).run i = .run (st.run i) (len.run i) (rev.run i) (d.run i) (g.run i) := rfl

/-- Half of a number, rounded down. -/
def half2Program (x : Program I ℕ eI NB) : Program I ℕ eI NB :=
  (projectFirst NB NB).comp (naturalDivMod.comp (x.fanout (natProgram 2)))

/-- Running the program `half2Program x` on `i` returns `x.run i / 2`. -/
@[simp] theorem half2Program_run (x : Program I ℕ eI NB) (i : I) : (half2Program x).run i = x.run i / 2 := by
  simp [half2Program]

/-- Equality of two numbers. -/
abbrev eqNP := @SymPlGH.Record.Direct.CompileProg.eqP

/-- Running the program `eqNP x y` on `i` returns `decide (x.run i = y.run i)`. -/
@[simp] theorem eqNP_run (x y : Program I ℕ eI NB) (i : I) : (eqNP x y).run i = decide (x.run i = y.run i) := by
  simp [eqNP, CompileProg.eqP, equal_run]

/-- **The first value of a key in a table**, none when it is absent. -/
def lookupGP {K V : Type} [BEq K] [LawfulBEq K] {eK : BitEncoding K} {eV : BitEncoding V} (k : Program I K eI eK)
    (tbl : Program I (List (K × V)) eI (listBitEncoding (prodBitEncoding eK eV))) :
    Program I (Option V) eI (optionBitEncoding eV) :=
  (firstOptionalValueForKey eK eV).comp (k.fanout (((mapFramedList (projectFirst eK eV)).comp tbl).fanout
    ((mapFramedList (projectSecond eK eV)).comp tbl)))

/-- Running the program `lookupGP k tbl` on `i` returns `(tbl.run i).lookup (k.run i)`. -/
@[simp] theorem lookupGP_run {K V : Type} [BEq K] [LawfulBEq K] {eK : BitEncoding K} {eV : BitEncoding V}
    (k : Program I K eI eK) (tbl : Program I (List (K × V)) eI (listBitEncoding (prodBitEncoding eK eV))) (i : I) :
    (lookupGP k tbl).run i = (tbl.run i).lookup (k.run i) := by
  have h1 : (projectFirst eK eV).run = Prod.fst := funext fun _ => rfl
  have h2 : (projectSecond eK eV).run = Prod.snd := funext fun _ => rfl
  simp only [lookupGP, Program.comp_run, Program.fanout_run, mapFramedList_run, firstOptionalValueForKey_run, h1, h2]
  exact (CoreProg.lookup_eq_getElem?_idxOf _ _).symm

end Small

/-! ## Runs and letters of words -/

section Runs

variable {L : ExactFieldPresentation} {R : RecordDatum L} {I : Type} {eI : BitEncoding I}

/-- **The run of the first `n` letters of a word as a program** (`runK`). -/
def runKP (c : Program I JCtx eI jCtxB) (base0 w n : Program I ℕ eI NB) (b rev d : Program I Bool eI BB) :
    Program I (ReadSeg R) eI (readSegBits R) :=
  mkRunSegProgram (addP (addP base0 (ifProgram b (cNret c) (natProgram 0))) (cBaseProgram c w))
    (prefOffProgram.comp ((cDeco c).fanout (w.fanout n))) rev d (constant eI accTermBits .one)

/-- Running the program `runKP c base0 w n b rev d` on `i` returns `runK (c.run i) (base0.run i)
(w.run i) (n.run i) (b.run i) (rev.run i) (d.run i)`. -/
@[simp] theorem runKP_run (c : Program I JCtx eI jCtxB) (base0 w n : Program I ℕ eI NB) (b rev d : Program I Bool eI BB)
    (i : I) :
    (runKP (R := R) c base0 w n b rev d).run i =
      runK (c.run i) (base0.run i) (w.run i) (n.run i) (b.run i) (rev.run i) (d.run i) := by
  simp only [runKP, mkRunSegProgram_run, addP_run, ifProgram_run, cNret_run, natProgram_run, cBaseProgram_run, Program.comp_run,
    Program.fanout_run, cDeco_run, prefOffProgram_run, constant_run, runK]

/-- **A letter of a word read as a run of one value as a program** (`letterK`). -/
def letterKP (rail0 : Program I Bool eI BB) (c : Program I JCtx eI jCtxB) (base0 t j : Program I ℕ eI NB)
    (b d : Program I Bool eI BB) : Program I (List (ReadSeg R)) eI (listBitEncoding (readSegBits R)) :=
  let off : Program I ℕ eI NB := addP base0 (ifProgram b (cNret c) (natProgram 0))
  let pre (k : Program I ℕ eI NB) : Program I ℕ eI NB := prefOffProgram.comp ((cDeco c).fanout (t.fanout k))
  ifProgram (ltP j (cLenProgram c t))
    (ifProgram (eqNP (pre (addP j (natProgram 1))) (pre j)) (constant _ _ [])
      (singleProgram (mkRunSegProgram (addP (addP off (cBaseProgram c t)) (pre j)) (natProgram 1) (constant _ BB false) d
        (constant _ accTermBits .one))))
    (ifProgram rail0 (constant _ _ [])
      (singleProgram (mkRunSegProgram (addP off (cNret c)) (natProgram 1) (constant _ BB false) d (constant _ accTermBits .one))))

/-- Running the program `letterKP rail0 c base0 t j b d` on `i` returns the value of `letterK` given
in the statement. -/
@[simp] theorem letterKP_run (rail0 : Program I Bool eI BB) (c : Program I JCtx eI jCtxB)
    (base0 t j : Program I ℕ eI NB) (b d : Program I Bool eI BB) (i : I) :
    (letterKP (R := R) rail0 c base0 t j b d).run i =
      letterK (rail0.run i) (c.run i) (base0.run i) (t.run i) (j.run i) (b.run i) (d.run i) := by
  simp only [letterKP, ifProgram_run, ltP_run, cLenProgram_run, eqNP_run, Program.comp_run, Program.fanout_run, cDeco_run,
    addP_run, natProgram_run, prefOffProgram_run, constant_run, singleProgram_run, mkRunSegProgram_run, cNret_run, cBaseProgram_run, letterK]
  by_cases h1 : j.run i < (c.run i).len (t.run i)
  · simp only [h1, decide_true, ↓reduceIte]
    by_cases h2 : prefOff (c.run i).1 (t.run i) (j.run i + 1) = prefOff (c.run i).1 (t.run i) (j.run i)
    · simp only [h2, decide_true, ↓reduceIte]
    · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
  · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]

end Runs

/-! ## The segments of a leaf -/

section Leaf

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The context of the leaves of an owner**: the context of its recipe, the first coordinate of its block, the
windows of the words, the table of word nodes and the table of the word nodes of the readers of the read inputs. -/
abbrev LCx := (JCtx × ℕ) × (List WInfo × (List (ℕ × ℕ) × List (ℕ × ℕ)))
/-- The encoding of the context of the leaves. -/
abbrev lCxB : BitEncoding LCx :=
  prodBitEncoding (prodBitEncoding jCtxB NB) (prodBitEncoding wIsB (prodBitEncoding PLB PLB))

/-- The encoding of the finite table of the segments of the tables. -/
abbrev xTB (R : RecordDatum L) : BitEncoding ((ℕ × (Word × Word)) × List (ReadSeg R)) :=
  prodBitEncoding (prodBitEncoding NB (prodBitEncoding RB RB)) (listBitEncoding (readSegBits R))

/-- The encoding of the segments at the word nodes. -/
abbrev kSB (R : RecordDatum L) : BitEncoding (List (ℕ × List (ReadSeg R))) :=
  listBitEncoding (prodBitEncoding NB (listBitEncoding (readSegBits R)))

/-- The input of the programs of a leaf: its token with its offset, and the context. -/
abbrev LIn := (Token × ℕ) × LCx
/-- The encoding of the input of the programs of a leaf. -/
abbrev lInB : BitEncoding LIn := prodBitEncoding (prodBitEncoding tokenBits NB) lCxB

section Access

variable {I : Type} {eI : BitEncoding I} (y : Program I LIn eI lInB)

/-- The tag of the token. -/
def lTag : Program I ℕ eI NB := fstK (fstK (fstK y))
/-- The first number of the token. -/
def lA : Program I ℕ eI NB := fstK (sndK (fstK (fstK y)))
/-- The second number of the token. -/
def lS : Program I ℕ eI NB := fstK (sndK (sndK (fstK (fstK y))))
/-- The third number of the token. -/
def lT : Program I ℕ eI NB := sndK (sndK (sndK (fstK (fstK y))))
/-- The offset. -/
def lO : Program I ℕ eI NB := sndK (fstK y)
/-- The context of the recipe. -/
def lC : Program I JCtx eI jCtxB := fstK (fstK (sndK y))
/-- The first coordinate of the block of the owner. -/
def lB : Program I ℕ eI NB := sndK (fstK (sndK y))
/-- The windows of the words. -/
def lWins : Program I (List WInfo) eI wIsB := fstK (sndK (sndK y))
/-- The table of word nodes. -/
def lWct : Program I (List (ℕ × ℕ)) eI PLB := fstK (sndK (sndK (sndK y)))
/-- The table of the numbers of word nodes of the readers of the read inputs of the coupons, by their targets. -/
def lIwt : Program I (List (ℕ × ℕ)) eI PLB := sndK (sndK (sndK (sndK y)))

/-- Running the program `lTag y` on `i` returns `(y.run i).1.1.1`. -/
@[simp] theorem lTag_run (i : I) : (lTag y).run i = (y.run i).1.1.1 := rfl
/-- Running the program `lA y` on `i` returns `(y.run i).1.1.2.1`. -/
@[simp] theorem lA_run (i : I) : (lA y).run i = (y.run i).1.1.2.1 := rfl
/-- Running the program `lS y` on `i` returns `(y.run i).1.1.2.2.1`. -/
@[simp] theorem lS_run (i : I) : (lS y).run i = (y.run i).1.1.2.2.1 := rfl
/-- Running the program `lT y` on `i` returns `(y.run i).1.1.2.2.2`. -/
@[simp] theorem lT_run (i : I) : (lT y).run i = (y.run i).1.1.2.2.2 := rfl
/-- Running the program `lO y` on `i` returns `(y.run i).1.2`. -/
@[simp] theorem lO_run (i : I) : (lO y).run i = (y.run i).1.2 := rfl
/-- Running the program `lC y` on `i` returns `(y.run i).2.1.1`. -/
@[simp] theorem lC_run (i : I) : (lC y).run i = (y.run i).2.1.1 := rfl
/-- Running the program `lB y` on `i` returns `(y.run i).2.1.2`. -/
@[simp] theorem lB_run (i : I) : (lB y).run i = (y.run i).2.1.2 := rfl
/-- Running the program `lWins y` on `i` returns `(y.run i).2.2.1`. -/
@[simp] theorem lWins_run (i : I) : (lWins y).run i = (y.run i).2.2.1 := rfl
/-- Running the program `lWct y` on `i` returns `(y.run i).2.2.2.1`. -/
@[simp] theorem lWct_run (i : I) : (lWct y).run i = (y.run i).2.2.2.1 := rfl
/-- Running the program `lIwt y` on `i` returns `(y.run i).2.2.2.2`. -/
@[simp] theorem lIwt_run (i : I) : (lIwt y).run i = (y.run i).2.2.2.2 := rfl

end Access

/-- The bounded word at an address as a program (`winWord`). -/
def winWordProgram {I : Type} {eI : BitEncoding I} (bw : ℕ) (wins : Program I (List WInfo) eI wIsB)
    (a : Program I ℕ eI NB) : Program I Word eI RB :=
  fstK ((selectFramedListGetD WIB (winfo bw [])).comp (a.fanout wins))

/-- Running the program `winWordProgram bw wins a` on `i` returns `winWord bw (wins.run i) (a.run i)`. -/
@[simp] theorem winWordProgram_run {I : Type} {eI : BitEncoding I} (bw : ℕ) (wins : Program I (List WInfo) eI wIsB)
    (a : Program I ℕ eI NB) (i : I) : (winWordProgram bw wins a).run i = winWord bw (wins.run i) (a.run i) := by
  simp [winWordProgram, winWord, selectFramedListGetD_run, List.getD_eq_getElem?_getD]

/-- The number of word nodes of a cap, from the table (`wcL`). -/
def capWcProgram {I : Type} {eI : BitEncoding I} (wct : Program I (List (ℕ × ℕ)) eI PLB) (w : Program I ℕ eI NB) :
    Program I ℕ eI NB :=
  CoreProg.lookupDP w wct (natProgram 0)

/-- Running the program `capWcProgram wct w` on `i` returns `((wct.run i).lookup (w.run i)).getD 0`. -/
@[simp] theorem capWcProgram_run {I : Type} {eI : BitEncoding I} (wct : Program I (List (ℕ × ℕ)) eI PLB)
    (w : Program I ℕ eI NB) (i : I) : (capWcProgram wct w).run i = ((wct.run i).lookup (w.run i)).getD 0 := by
  simp [capWcProgram]

variable (railP : Program (ℕ × Bool) Bool (prodBitEncoding NB BB) BB) (listOneP : Program ℕ Bool NB BB)
  (kdP : Program ℕ ℕ NB NB) (tl : ℕ) (xt : List ((ℕ × (Word × Word)) × List (ReadSeg R))) (bw K : ℕ)

section Parts

variable {I : Type} {eI : BitEncoding I} (y : Program I LIn eI lInB)

/-- The letter `(0, false)` read by the rails. -/
def rail0Program : Program I Bool eI BB := railP.comp (constant eI (prodBitEncoding NB BB) (0, false))

/-- Running the program `rail0Program railP (eI := eI)` on `i` returns `railP.run (0, false)`. -/
@[simp] theorem rail0Program_run (i : I) : (rail0Program railP (eI := eI)).run i = railP.run (0, false) := by
  simp [rail0Program]

/-- The four letters of a target letter of a leaf of a core at an index. -/
def coreLetterProgram : Program (ℕ × I) (List (ReadSeg R)) (prodBitEncoding NB eI) (listBitEncoding (readSegBits R)) :=
  let j : Program (ℕ × I) ℕ (prodBitEncoding NB eI) NB := entProgram NB
  let lk (b d : Bool) := letterKP (R := R) (inProgram (rail0Program railP)) (inProgram (lC y)) (inProgram (lB y)) (inProgram (lT y)) j
    (constant _ BB b) (constant _ BB d)
  appP (appP (appP (lk true false) (lk true true)) (lk true true)) (lk true false)

/-- **The segments of a coupon leaf.** -/
def couponSegsProgram : Program I (List (ℕ × List (ReadSeg R))) eI (kSB R) :=
  let l := lA y
  let s := lS y
  let t := lT y
  let o := addP (lO y) (capWcProgram (lIwt y) t)
  let c := lC y
  let base0 := lB y
  let n : Program I ℕ eI NB := half2Program (subP (cLenProgram c t) (cLenProgram c s))
  let entry (segs : Program I (List (ReadSeg R)) eI (listBitEncoding (readSegBits R))) :
      Program I (List (ℕ × List (ReadSeg R))) eI (kSB R) := singleProgram (o.fanout segs)
  let strip : Program I (List (ReadSeg R)) eI (listBitEncoding (readSegBits R)) :=
    consP (runKP c base0 t n (constant _ BB true) (constant _ BB false) (constant _ BB false))
      (singleProgram (runKP c base0 t n (constant _ BB true) (constant _ BB true) (constant _ BB true)))
  let range : Program I (List ℕ) eI (listBitEncoding NB) :=
    filterWithProgram (constant _ (listBitEncoding NB) (List.range K)) (ltP (entProgram NB) (inProgram (cLenProgram c t)))
  let leaf : Program I (List (ReadSeg R)) eI (listBitEncoding (readSegBits R)) :=
    flatMapWithProgram range (coreLetterProgram railP y)
  let generic : Program I (List (ℕ × List (ReadSeg R))) eI (kSB R) :=
    optCase (lookupGP (l.fanout ((winWordProgram bw (lWins y) s).fanout (winWordProgram bw (lWins y) t)))
      (constant _ (listBitEncoding (xTB R)) xt)) [] (singleProgram ((inProgram o).fanout (entProgram _))) (constant _ _ [])
  ifProgram (listOneP.comp l)
    (ifProgram (eqNP l (natProgram tl))
      (entry (letterKP (rail0Program railP) c base0 t (natProgram 0) (constant _ BB true) (constant _ BB false)))
      (ifProgram (isNatProgram (kdP.comp l) 1) (entry strip)
        (ifProgram (isNatProgram (kdP.comp l) 2) (entry leaf) generic)))
    (constant _ _ [])

/-- **The segments of a cup leaf.** -/
def cupSegsProgram : Program I (List (ℕ × List (ReadSeg R))) eI (kSB R) :=
  let w := lA y
  let c := lC y
  singleProgram ((lO y).fanout (consP (runKP c (lB y) w (cLenProgram c w) (constant _ BB true) (constant _ BB false)
    (constant _ BB false)) (singleProgram (runKP c (lB y) w (cLenProgram c w) (constant _ BB false) (constant _ BB true)
      (constant _ BB true)))))

/-- **The segments of a cap leaf.** -/
def capSegsProgram : Program I (List (ℕ × List (ReadSeg R))) eI (kSB R) :=
  let w := lA y
  let c := lC y
  ifProgram (andP (notP (isNatProgram (cLenProgram c w) 0)) (isNatProgram (cCntProgram c w) 0)) (constant _ _ [])
    (singleProgram ((subP (addP (lO y) (capWcProgram (lWct y) w)) (natProgram 1)).fanout
      (consP (runKP c (lB y) w (cLenProgram c w) (constant _ BB true) (constant _ BB true) (constant _ BB true))
        (singleProgram (runKP c (lB y) w (cLenProgram c w) (constant _ BB false) (constant _ BB false) (constant _ BB false))))))

/-- Running the program `coreLetterProgram railP y` on `(j, i)` returns the value of `letterK` given in
the statement. -/
theorem coreLetterProgram_run (j : ℕ) (i : I) :
    (coreLetterProgram (R := R) railP y).run (j, i) =
      letterK (railP.run (0, false)) (y.run i).2.1.1 (y.run i).2.1.2 (y.run i).1.1.2.2.2 j true false ++
        letterK (railP.run (0, false)) (y.run i).2.1.1 (y.run i).2.1.2 (y.run i).1.1.2.2.2 j true true ++
        letterK (railP.run (0, false)) (y.run i).2.1.1 (y.run i).2.1.2 (y.run i).1.1.2.2.2 j true true ++
        letterK (railP.run (0, false)) (y.run i).2.1.1 (y.run i).2.1.2 (y.run i).1.1.2.2.2 j true false := by
  simp only [coreLetterProgram, appP_run, letterKP_run, inProgram_run, rail0Program_run, lC_run, lB_run, lT_run, entProgram_run,
    constant_run]

/-- Running the program `couponSegsProgram railP listOneP kdP tl xt bw K y` on `i` returns the value of
`leafSegsK` given in the statement. -/
theorem couponSegsProgram_run (i : I) :
    (couponSegsProgram railP listOneP kdP tl xt bw K y).run i =
      leafSegsK (railP.run (0, false)) (y.run i).2.1.1 (y.run i).2.1.2 listOneP.run kdP.run tl xt bw K
        (y.run i).2.2.1 (y.run i).2.2.2.1 (fun _ _ t => ((y.run i).2.2.2.2.lookup t).getD 0) (y.run i).1.2
        (.coupon (y.run i).1.1.2.1 (y.run i).1.1.2.2.1 (y.run i).1.1.2.2.2) := by
  simp only [couponSegsProgram, leafSegsK, ifProgram_run, Program.comp_run, lA_run, lS_run, lT_run, lO_run, lC_run, lB_run,
    lWins_run, lIwt_run, capWcProgram_run, addP_run, eqNP_run, natProgram_run, isNatProgram_run, singleProgram_run, Program.fanout_run,
    letterKP_run, rail0Program_run,
    constant_run, consP_run, runKP_run, half2Program_run, subP_run, cLenProgram_run, flatMapWithProgram_run, filterWithProgram_run,
    ltP_run, entProgram_run, inProgram_run, coreLetterProgram_run, optCase_run, lookupGP_run, winWordProgram_run]
  by_cases h1 : listOneP.run (y.run i).1.1.2.1 = true
  · rw [ite_eq_left h1, ite_eq_left h1]
    by_cases h2 : (y.run i).1.1.2.1 = tl
    · simp only [h2, decide_true, ↓reduceIte]
    · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : kdP.run (y.run i).1.1.2.1 = 1
      · simp only [h3, decide_true, ↓reduceIte]
      · simp only [h3, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases h4 : kdP.run (y.run i).1.1.2.1 = 2
        · simp only [h4, decide_true, ↓reduceIte]
        · simp only [h4, decide_false, Bool.false_eq_true, ↓reduceIte]
          cases xt.lookup ((y.run i).1.1.2.1, (winWord bw (y.run i).2.2.1 (y.run i).1.1.2.2.1,
            winWord bw (y.run i).2.2.1 (y.run i).1.1.2.2.2)) <;> rfl
  · rw [ite_eq_right h1, ite_eq_right h1]

/-- Running the program `cupSegsProgram y` on `i` returns the value of `leafSegsK` given in the statement. -/
theorem cupSegsProgram_run (i : I) :
    (cupSegsProgram (R := R) y).run i =
      leafSegsK (railP.run (0, false)) (y.run i).2.1.1 (y.run i).2.1.2 listOneP.run kdP.run tl xt bw K
        (y.run i).2.2.1 (y.run i).2.2.2.1 (fun _ _ t => ((y.run i).2.2.2.2.lookup t).getD 0) (y.run i).1.2
        (.cup (y.run i).1.1.2.1) := by
  simp only [cupSegsProgram, leafSegsK, singleProgram_run, Program.fanout_run, consP_run, runKP_run, lA_run, lO_run, lC_run,
    lB_run, cLenProgram_run, constant_run]

/-- Running the program `capSegsProgram y` on `i` returns the value of `leafSegsK` given in the statement. -/
theorem capSegsProgram_run (i : I) :
    (capSegsProgram (R := R) y).run i =
      leafSegsK (railP.run (0, false)) (y.run i).2.1.1 (y.run i).2.1.2 listOneP.run kdP.run tl xt bw K
        (y.run i).2.2.1 (y.run i).2.2.2.1 (fun _ _ t => ((y.run i).2.2.2.2.lookup t).getD 0) (y.run i).1.2
        (.cap (y.run i).1.1.2.1) := by
  simp only [capSegsProgram, leafSegsK, wcL, ifProgram_run, andP_run, notP_run, isNatProgram_run, cLenProgram_run, cCntProgram_run, lA_run,
    lC_run, constant_run, singleProgram_run, Program.fanout_run, subP_run, addP_run, lO_run, capWcProgram_run, lWct_run,
    natProgram_run, consP_run, runKP_run, lB_run]
  by_cases h : (y.run i).2.1.1.len (y.run i).1.1.2.1 ≠ 0 ∧ (y.run i).2.1.1.cnt (y.run i).1.1.2.1 = 0
  · rw [ite_eq_left h]
    simp [h.1, h.2]
  · rw [ite_eq_right h]
    have : ¬ ((!decide ((y.run i).2.1.1.len (y.run i).1.1.2.1 = 0)) && decide ((y.run i).2.1.1.cnt
        (y.run i).1.1.2.1 = 0)) = true := by
      simpa [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] using h
    rw [ite_eq_right this]

end Parts

/-- **The segments of a leaf as a program**, input `((token, offset), context)` (`leafSegsK`). -/
def leafSegsProgram : Program LIn (List (ℕ × List (ReadSeg R))) lInB (kSB R) :=
  let y : Program LIn LIn lInB lInB := Program.identity _
  ifProgram (isNatProgram (lTag y) 0) (couponSegsProgram railP listOneP kdP tl xt bw K y)
    (ifProgram (isNatProgram (lTag y) 1) (constant _ _ [])
      (ifProgram (isNatProgram (lTag y) 2) (cupSegsProgram y) (capSegsProgram y)))

/-- **The run of the program of the segments of a leaf.** -/
theorem leafSegsProgram_run (t : Token) (o : ℕ) (c : JCtx) (base0 : ℕ) (wins : List WInfo) (wct iwt : List (ℕ × ℕ)) :
    (leafSegsProgram railP listOneP kdP tl xt bw K).run ((t, o), ((c, base0), (wins, (wct, iwt)))) =
      leafSegsK (railP.run (0, false)) c base0 listOneP.run kdP.run tl xt bw K wins wct
        (fun _ _ t => (iwt.lookup t).getD 0) o (leafExpr t) := by
  obtain ⟨tg, a, s, u⟩ := t
  have hy : ∀ x : LIn, (Program.identity lInB).run x = x := fun _ => rfl
  simp only [leafSegsProgram, ifProgram_run, isNatProgram_run, lTag_run, hy]
  by_cases h0 : tg = 0
  · subst h0
    simp only [decide_true, ↓reduceIte]
    rw [couponSegsProgram_run]
    rfl
  · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : tg = 1
    · subst h1
      simp only [decide_true, ↓reduceIte, constant_run]
      rfl
    · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : tg = 2
      · subst h2
        simp only [decide_true, ↓reduceIte]
        rw [cupSegsProgram_run railP listOneP kdP tl xt bw K]
        rfl
      · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [capSegsProgram_run railP listOneP kdP tl xt bw K]
        have hl : leafExpr (tg, a, s, u) = .cap a := by
          unfold leafExpr
          match tg, h0, h1, h2 with
          | n + 3, _, _, _ => rfl
        rw [hl]
        rfl

end Leaf

end SymPlGH.Record.Direct.CutGraph
