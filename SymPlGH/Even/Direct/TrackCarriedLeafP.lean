module

public import SymPlGH.Even.Direct.TrackCarriedLeafK
public import SymPlGH.Even.Direct.TrackRunsProgram
public import SymPlGH.Even.Direct.TrackNodesExprProg
public import SymPlGH.Even.Direct.TrackElimMoves
public import SymPlGH.Even.Direct.Cut.CutSysPrograms3
public import SymPlGH.Even.Direct.Cut.CutLeafTable

/-!
# The positions carried by the owners and their members as programs

Lemmas 14.34 and 14.36 (the decorated word program has polynomial size and is computed in polynomial time; no
expansion into letters of the long words is involved). The positions carried by a leaf of an owner
recipe and the members they read
(`leafCarriedK`, `leafReadsK`) are computed from a context holding the state, the context of its starts, the tables
of the expressions and the cuts of the circles inside the owners (`CarCtx`), and from a program of the letter keys
(`lkP`): the words of the occurrences and the legs of the decoders are read off the windows (`occInfoProgram`), the cut
letters of a cap off the cuts (`cutLettersProgram`), the lengths of the words off the context of the starts, and the letters
of an occurrence are listed below the bound of the windows (`letterRowProgram`). Over an owner, the leaves are the postfix
tokens of its recipe below the composites, every leaf from the number of variables of the expressions of the leaves
before it, read off the translations of their tokens (`ownerCarriedProgram`, `ownerReadsProgram`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CutGraph

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB RB TB LNB tableB cutsB tableAddr transTokC ifProgram ifProgram_run andP andP_run
  optCase optCase_run notP notP_run memConst memConst_run exprTokensProgram exprTokensProgram_run NodeTablePrograms)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run flatMapWithProgram flatMapWithProgram_run entProgram entProgram_run inProgram inProgram_run
  natProgram natProgram_run enumProgram enumProgram_run filterWithProgram filterWithProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (addP addP_run subP subP_run appP appP_run singleProgram singleProgram_run isNatProgram
  isNatProgram_run ltP ltP_run consP consP_run)
open SymPlGH.Record.Direct.TrackW (ExprTables exprTablesBits raProgram raProgram_run winsProgram winsProgram_run nodesP nodesP_run spinesProgram
  spinesProgram_run cutsP cutsP_run tableAddrP tableAddrP_run occPairWP occPairWP_run decLegTNP decLegTNP_run decLegTN
  transTokCWP transTokCWP_run occPairW winAt couponExprW capW spineAt cutsAtT NodeWindowPrograms)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

/-! ## The context -/

/-- **The context of the carried positions**: the context of the runs, the tables of the expressions and the cuts of
the circles inside the owners. -/
abbrev CarCtx := RunsCtx × (ExprTables × List (ℕ × ℕ))

/-- The encoding of the context of the carried positions. -/
abbrev carCtxB : BitEncoding CarCtx := prodBitEncoding runsCtxB (prodBitEncoding exprTablesBits cutsB)

/-- The encoding of a letter key. -/
abbrev KeyB : BitEncoding (ℕ × Bool × Bool) := prodBitEncoding NB (prodBitEncoding BB BB)

/-- The encoding of a list of carried positions without their members. -/
abbrev entryLB : BitEncoding (List ((ℕ × ℕ × Bool) × ℕ)) := listBitEncoding (prodBitEncoding cellBits NB)

/-- The encoding of a list of member reads. -/
abbrev readLB : BitEncoding (List MemberRead) := listBitEncoding memberReadBits

section Fields

variable {I : Type} {eI : BitEncoding I} (c : Program I CarCtx eI carCtxB)

/-- The context of the runs of the context. -/
def ccRc : Program I RunsCtx eI runsCtxB := (projectFirst _ _).comp c

/-- The tables of the expressions of the context. -/
def ccEt : Program I ExprTables eI exprTablesBits := (projectFirst _ _).comp ((projectSecond _ _).comp c)

/-- The cuts of the context. -/
def ccCuts : Program I (List (ℕ × ℕ)) eI cutsB := (projectSecond _ _).comp ((projectSecond _ _).comp c)

/-- Running the program `ccRc c` on `i` returns `(c.run i).1`. -/
@[simp] theorem ccRc_run (i : I) : (ccRc c).run i = (c.run i).1 := rfl
/-- Running the program `ccEt c` on `i` returns `(c.run i).2.1`. -/
@[simp] theorem ccEt_run (i : I) : (ccEt c).run i = (c.run i).2.1 := rfl
/-- Running the program `ccCuts c` on `i` returns `(c.run i).2.2`. -/
@[simp] theorem ccCuts_run (i : I) : (ccCuts c).run i = (c.run i).2.2 := rfl

end Fields

/-! ## Small programs -/

section Small

variable {I : Type} {eI : BitEncoding I}

/-- The length of a word of the drawing from the context of the starts, as a program (`wordLenT`). -/
def wordLenTP (sc : Program I SCtx eI sCtxB) (w : Program I ℕ eI NB) : Program I ℕ eI NB :=
  let tail : Program I ((List ℕ × List (ℕ × ℕ)) × ℕ) eI (prodBitEncoding (prodBitEncoding LNB tableB) NB) :=
    (projectSecond _ _).comp ((projectSecond _ _).comp sc)
  (selectFramedListGetD NB 0).comp ((minNatural.comp (w.fanout ((projectSecond _ NB).comp tail))).fanout
    ((projectFirst LNB tableB).comp ((projectFirst _ NB).comp tail)))

/-- Running the program `wordLenTP sc w` on `i` returns `wordLenT (sc.run i) (w.run i)`. -/
@[simp] theorem wordLenTP_run (sc : Program I SCtx eI sCtxB) (w : Program I ℕ eI NB) (i : I) :
    (wordLenTP sc w).run i = wordLenT (sc.run i) (w.run i) := by
  simp only [wordLenTP, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    selectFramedListGetD_run, minNatural_run, wordLenT, List.getD_eq_getElem?_getD]

/-- The decorated letter of a letter key as a program (`keyRef`). -/
def keyRefProgram (k : Program I (ℕ × Bool × Bool) eI KeyB) : Program I (ℕ × ℕ × Bool) eI cellBits :=
  ((projectFirst NB _).comp k).fanout ((natProgram 0).fanout ((projectFirst BB BB).comp ((projectSecond NB _).comp k)))

/-- Running the program `keyRefProgram k` on `i` returns `keyRef (k.run i)`. -/
@[simp] theorem keyRefProgram_run (k : Program I (ℕ × Bool × Bool) eI KeyB) (i : I) :
    (keyRefProgram k).run i = keyRef (k.run i) := rfl

/-- The turned decorated letter of a letter key as a program (`keyRefT`). -/
def keyRefTP (k : Program I (ℕ × Bool × Bool) eI KeyB) : Program I (ℕ × ℕ × Bool) eI cellBits :=
  ((projectFirst NB _).comp k).fanout ((natProgram 0).fanout (notP ((projectFirst BB BB).comp ((projectSecond NB _).comp k))))

/-- Running the program `keyRefTP k` on `i` returns `keyRefT (k.run i)`. -/
@[simp] theorem keyRefTP_run (k : Program I (ℕ × Bool × Bool) eI KeyB) (i : I) :
    (keyRefTP k).run i = keyRefT (k.run i) := rfl

/-- The positions below a number, listed below a bound, as a program (`rangeBelow`). -/
def rangeBelowProgram (Bo : ℕ) (n : Program I ℕ eI NB) : Program I (List ℕ) eI (listBitEncoding NB) :=
  filterWithProgram (constant eI (listBitEncoding NB) (List.range Bo)) (ltP (entProgram NB) (inProgram n))

/-- Running the program `rangeBelowProgram Bo n` on `i` returns `rangeBelow Bo (n.run i)`. -/
@[simp] theorem rangeBelowProgram_run (Bo : ℕ) (n : Program I ℕ eI NB) (i : I) :
    (rangeBelowProgram Bo n).run i = rangeBelow Bo (n.run i) := by
  unfold rangeBelowProgram rangeBelow
  rw [filterWithProgram_run]
  exact List.filter_congr fun a _ => by
    simp only [ltP_run, entProgram_run, inProgram_run]
    exact decide_eq_decide.mpr Iff.rfl

/-- The member read at an end of a letter of a recipe word, as a program. -/
def ownReadProgram (w j : Program I ℕ eI NB) (b : Program I Bool eI BB) : Program I MemberRead eI memberReadBits :=
  atReadProgram (ownEndProgram (w.fanout j) b) oneAccProgram

/-- Running the program `ownReadProgram w j b` on `i` returns `MemberRead.at (.own (w.run i, j.run i)
(b.run i)) .one`. -/
@[simp] theorem ownReadProgram_run (w j : Program I ℕ eI NB) (b : Program I Bool eI BB) (i : I) :
    (ownReadProgram w j b).run i = MemberRead.at (.own (w.run i, j.run i) (b.run i)) .one := rfl

end Small

/-- The length of the input word of a coupon of a signature, `0` off the coupons. -/
def couponInLen {n : ℕ} (S : CouponSignature n) (k : ℕ) : ℕ :=
  if h : k < S.coupons then (S.input ⟨k, h⟩).length else 0

/-- The length of the input word of a coupon as a program. -/
def couponInLenProgram {n : ℕ} (S : CouponSignature n) : Program ℕ ℕ NB NB :=
  fixedFiniteValueTableProgram NB NB (List.range S.coupons) (couponInLen S) 0

/-- Running the program `couponInLenProgram S` on `k` returns `couponInLen S k`. -/
@[simp] theorem couponInLenProgram_run {n : ℕ} (S : CouponSignature n) (k : ℕ) :
    (couponInLenProgram S).run k = couponInLen S k := by
  rw [couponInLenProgram, fixedFiniteValueTableProgram_run, CompileProg.lookup_range]
  split_ifs with h
  · rfl
  · simp [couponInLen, h]

/-! ## The data of the leaves from the context -/

section Data

variable {L : ExactFieldPresentation} {R : RecordDatum L} (NT : NodeTables R.signature) (b : ℕ)

/-- The length of a recipe word from the context. -/
def lenC (c : CarCtx) (a : ℕ) : ℕ := wordLenT c.1.2.2.1 a

/-- The cut letters of a cap word from the context. -/
def cutsWC (c : CarCtx) (w : ℕ) : List ℕ := (c.2.2.filter fun x => decide (x.1 = w)).map Prod.snd

/-- **The occurrence of a coupon from the windows of the context**: the length of the input word of its coupon and
whether it is a decoder with a leg. -/
def occKC (c : CarCtx) (l s t : ℕ) : Option (ℕ × Bool) :=
  ((occPairW NT (winAt b c.2.1.wins) l (tableAddr c.2.1.ra s) (tableAddr c.2.1.ra t)).map Fin.val).map fun k =>
    (couponInLen R.signature k,
      (decLegTN NT (winAt b c.2.1.wins) (TrackW.nodeAt c.2.1.nodes) l (tableAddr c.2.1.ra t) k).isSome)

/-- **The number of variables of a leaf token** from the tables of the context: of the translation of the token
(`leafToksW`). -/
def nvTokC (c : CarCtx) (t : Token) : ℕ := varCountT (leafToksW NT b c.2.1 t)

end Data

/-! ## The programs of the data of the leaves -/

section DataP

variable {L : ExactFieldPresentation} {R : RecordDatum L} {NT : NodeTables R.signature} {b : ℕ}
  (P : NodeTablePrograms NT b) (Q : NodeWindowPrograms NT b)
  (lkP : Program (MacroState × (ℕ × ℕ)) (ℕ × Bool × Bool) (prodBitEncoding macroStateBits (prodBitEncoding NB NB)) KeyB)

/-- The input of the occurrence of a coupon: its label, source and target with the context. -/
abbrev occInB : BitEncoding ((ℕ × (ℕ × ℕ)) × CarCtx) :=
  prodBitEncoding (prodBitEncoding NB (prodBitEncoding NB NB)) carCtxB

/-- **The occurrence of a coupon from the windows**, input `((l, (s, t)), ctx)` (`occKC`). -/
def occInfoProgram :
    Program ((ℕ × (ℕ × ℕ)) × CarCtx) (Option (ℕ × Bool)) occInB (optionBitEncoding (prodBitEncoding NB BB)) :=
  let I := occInB
  let l : Program _ ℕ I NB := (projectFirst NB _).comp (projectFirst _ _)
  let s : Program _ ℕ I NB := (projectFirst NB NB).comp ((projectSecond NB _).comp (projectFirst _ _))
  let t : Program _ ℕ I NB := (projectSecond NB NB).comp ((projectSecond NB _).comp (projectFirst _ _))
  let et : Program _ ExprTables I exprTablesBits := ccEt (projectSecond _ _)
  let sa : Program _ ℕ I NB := tableAddrP s (raProgram et)
  let ta : Program _ ℕ I NB := tableAddrP t (raProgram et)
  optCase (occPairWP P l sa ta (winsProgram et)) 0
    ((optionSome (prodBitEncoding NB BB)).comp (((couponInLenProgram R.signature).comp (entProgram NB)).fanout
      ((optionIsSome NB).comp (decLegTNP P (inProgram l) (inProgram ta) (entProgram NB) (inProgram (winsProgram et)) (inProgram (nodesP et))))))
    (constant I _ none)

/-- Running the program `occInfoProgram P` on `((l, (s, t)), c)` returns `occKC NT b c l s t`. -/
theorem occInfoProgram_run (l s t : ℕ) (c : CarCtx) : (occInfoProgram P).run ((l, (s, t)), c) = occKC NT b c l s t := by
  simp only [occInfoProgram]
  rw [optCase_run]
  simp only [occPairWP_run, tableAddrP_run, raProgram_run, winsProgram_run, ccEt_run, projectFirst_run, projectSecond_run,
    Program.comp_run]
  unfold occKC
  cases occPairW NT (winAt b c.2.1.wins) l (tableAddr c.2.1.ra s) (tableAddr c.2.1.ra t) with
  | none => simp [constant_run]
  | some k =>
      simp only [Option.map_some, Program.comp_run, Program.fanout_run, optionSome_run, couponInLenProgram_run, entProgram_run,
        optionIsSome_run, decLegTNP_run, inProgram_run, tableAddrP_run, raProgram_run, winsProgram_run, nodesP_run, ccEt_run,
        projectFirst_run, projectSecond_run, Program.comp_run]

/-- The input of a row of letters: the word, the number of letters and the base offset, with the context. -/
abbrev rowInB : BitEncoding ((ℕ × (ℕ × ℕ)) × CarCtx) := occInB

/-- **The letters of a word below a number**, input `((a, (n, base)), ctx)`: the decorated letter of the key of every
letter below `n`, listed below the bound `Bo`, under the variable `base` plus its place. -/
def letterRowProgram (Bo : ℕ) : Program ((ℕ × (ℕ × ℕ)) × CarCtx) (List ((ℕ × ℕ × Bool) × ℕ)) rowInB entryLB :=
  let I := rowInB
  let a : Program _ ℕ I NB := (projectFirst NB _).comp (projectFirst _ _)
  let n : Program _ ℕ I NB := (projectFirst NB NB).comp ((projectSecond NB _).comp (projectFirst _ _))
  let base : Program _ ℕ I NB := (projectSecond NB NB).comp ((projectSecond NB _).comp (projectFirst _ _))
  let st : Program _ MacroState I macroStateBits := rcSt (ccRc (projectSecond _ _))
  mapWithProgram (rangeBelowProgram Bo n)
    ((keyRefProgram (lkP.comp ((inProgram st).fanout ((inProgram a).fanout (entProgram NB))))).fanout (addP (inProgram base) (entProgram NB)))

/-- Running the program `letterRowProgram lkP Bo` on `((a, (n, base)), c)` returns `(rangeBelow Bo n).map
fun i => (keyRef (lkP.run (c.1.1, (a, i))), base + i)`. -/
theorem letterRowProgram_run (Bo a n base : ℕ) (c : CarCtx) :
    (letterRowProgram lkP Bo).run ((a, (n, base)), c) =
      (rangeBelow Bo n).map fun i => (keyRef (lkP.run (c.1.1, (a, i))), base + i) := by
  simp only [letterRowProgram, mapWithProgram_run, rangeBelowProgram_run, Program.fanout_run, Program.comp_run, keyRefProgram_run,
    inProgram_run, entProgram_run, addP_run, rcSt_run, ccRc_run, projectFirst_run, projectSecond_run]

/-- The members read at the letters of a word below a number, input `(a, (n, b))`: the end `b` of every letter below
`n`, listed below the bound `Bo`. -/
def letterReadsProgram (Bo : ℕ) : Program (ℕ × (ℕ × Bool)) (List MemberRead) (prodBitEncoding NB (prodBitEncoding NB BB))
    readLB :=
  mapWithProgram (rangeBelowProgram Bo ((projectFirst NB BB).comp (projectSecond NB _)))
    (ownReadProgram (inProgram (projectFirst NB _)) (entProgram NB)
      (inProgram ((projectSecond NB BB).comp (projectSecond NB (prodBitEncoding NB BB)))))

/-- Running the program `letterReadsProgram Bo` on `(a, (n, bf))` returns `(rangeBelow Bo n).map fun i =>
MemberRead.at (.own (a, i) bf) .one`. -/
theorem letterReadsProgram_run (Bo a n : ℕ) (bf : Bool) :
    (letterReadsProgram Bo).run (a, (n, bf)) = (rangeBelow Bo n).map fun i => MemberRead.at (.own (a, i) bf) .one := by
  simp only [letterReadsProgram, mapWithProgram_run, rangeBelowProgram_run, Program.comp_run, projectFirst_run, projectSecond_run,
    ownReadProgram_run, inProgram_run, entProgram_run]

/-- **The cut letters of a cap word**, input `(w, cuts)` (`cutsWC`). -/
def cutLettersProgram : Program (ℕ × List (ℕ × ℕ)) (List ℕ) (prodBitEncoding NB cutsB) (listBitEncoding NB) :=
  mapWithProgram (filterWithProgram (projectSecond NB cutsB)
      (equal.comp (((projectFirst NB NB).comp (entProgram (prodBitEncoding NB NB))).fanout (inProgram (projectFirst NB cutsB)))))
    ((projectSecond NB NB).comp (entProgram (prodBitEncoding NB NB)))

/-- Running the program `cutLettersProgram` on `(w, cuts)` returns `(cuts.filter fun x => decide (x.1 =
w)).map Prod.snd`. -/
theorem cutLettersProgram_run (w : ℕ) (cuts : List (ℕ × ℕ)) :
    cutLettersProgram.run (w, cuts) = (cuts.filter fun x => decide (x.1 = w)).map Prod.snd := by
  simp only [cutLettersProgram, mapWithProgram_run, filterWithProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, entProgram_run, inProgram_run, equal_run]

end DataP

/-! ## The leaves -/

section Leaf

variable {L : ExactFieldPresentation} {R : RecordDatum L} {NT : NodeTables R.signature} {b : ℕ}
  (P : NodeTablePrograms NT b) (Q : NodeWindowPrograms NT b)
  (lkP : Program (MacroState × (ℕ × ℕ)) (ℕ × Bool × Bool) (prodBitEncoding macroStateBits (prodBitEncoding NB NB)) KeyB)
  (heads : List ℕ) (tl : ℕ)

/-- The input of a leaf: its token and its variable offset, with the context. -/
abbrev CLIn := (Token × ℕ) × CarCtx

/-- The encoding of the input of a leaf. -/
abbrev cLInB : BitEncoding CLIn := prodBitEncoding (prodBitEncoding tokenBits NB) carCtxB

/-- **The positions carried by a leaf**, input `((token, o), ctx)` (`leafCarriedK` at the leaf of the token): a table
of list `1` from the letter keys at the ends of its words, an occurrence from the windows, a cap from its cuts. -/
def leafCarriedProgram : Program CLIn (List ((ℕ × ℕ × Bool) × ℕ)) cLInB entryLB :=
  let I := cLInB
  let tk : Program _ Token I tokenBits := (projectFirst tokenBits NB).comp (projectFirst _ _)
  let o : Program _ ℕ I NB := (projectSecond tokenBits NB).comp (projectFirst _ _)
  let c : Program _ CarCtx I carCtxB := projectSecond _ _
  let st : Program _ MacroState I macroStateBits := rcSt (ccRc c)
  let sc : Program _ SCtx I sCtxB := rcSc (ccRc c)
  let tag : Program _ ℕ I NB := fstK tk
  let l : Program _ ℕ I NB := fstK (sndK tk)
  let s : Program _ ℕ I NB := fstK (sndK (sndK tk))
  let t : Program _ ℕ I NB := sndK (sndK (sndK tk))
  let lenS : Program _ ℕ I NB := wordLenTP sc s
  let lenT : Program _ ℕ I NB := wordLenTP sc t
  let isTl : Program _ Bool I BB := isNatProgram l tl
  let inPart : Program _ (List ((ℕ × ℕ × Bool) × ℕ)) I entryLB :=
    ifProgram (andP isTl (ltP (natProgram 0) lenS))
      (singleProgram ((keyRefProgram (lkP.comp (st.fanout (s.fanout (subP lenS (natProgram 1)))))).fanout o)) (constant I _ [])
  let freshPart : Program _ (List ((ℕ × ℕ × Bool) × ℕ)) I entryLB :=
    ifProgram (andP (memConst l heads) (ltP (natProgram 0) lenT))
      (singleProgram ((keyRefProgram (lkP.comp (st.fanout (t.fanout (natProgram 0))))).fanout (addP o (ifProgram isTl (natProgram 1) (natProgram 0)))))
      (constant I _ [])
  let J := prodBitEncoding (prodBitEncoding NB BB) I
  let nb : Program ((ℕ × Bool) × CLIn) (ℕ × Bool) J (prodBitEncoding NB BB) := entProgram _
  let occPart : Program _ (List ((ℕ × ℕ × Bool) × ℕ)) J entryLB :=
    appP ((letterRowProgram lkP b).comp (((inProgram s).fanout ((inProgram lenS).fanout (inProgram o))).fanout (inProgram c)))
      ((letterRowProgram lkP b).comp (((inProgram t).fanout
        ((ifProgram ((projectSecond NB BB).comp nb) (subP (inProgram lenT) (natProgram 1)) (inProgram lenT)).fanout
          (addP (addP (inProgram o) ((projectFirst NB BB).comp nb)) (natProgram 1)))).fanout (inProgram c)))
  let couponPart : Program _ (List ((ℕ × ℕ × Bool) × ℕ)) I entryLB :=
    ifProgram (P.listOne.comp l) (appP inPart freshPart)
      (optCase ((occInfoProgram P).comp ((l.fanout (s.fanout t)).fanout c)) (0, false) occPart (constant I _ []))
  let K := prodBitEncoding (prodBitEncoding NB NB) I
  let ki : Program ((ℕ × ℕ) × CLIn) (ℕ × ℕ) K (prodBitEncoding NB NB) := entProgram _
  let capKey : Program ((ℕ × ℕ) × CLIn) (ℕ × Bool × Bool) K KeyB :=
    lkP.comp ((inProgram st).fanout ((inProgram l).fanout ((projectSecond NB NB).comp ki)))
  let capOff : Program ((ℕ × ℕ) × CLIn) ℕ K NB := addP (inProgram o) ((projectFirst NB NB).comp ki)
  let capPart : Program _ (List ((ℕ × ℕ × Bool) × ℕ)) I entryLB :=
    flatMapWithProgram (enumProgram (cutLettersProgram.comp (l.fanout (ccCuts c))))
      (consP ((keyRefProgram capKey).fanout capOff) (singleProgram ((keyRefTP capKey).fanout capOff)))
  ifProgram (isNatProgram tag 0) couponPart (ifProgram (ltP (natProgram 2) tag) capPart (constant I _ []))

/-- A flat map over an indexed list is a flat map over the zip with indices. -/
theorem mapIdx_pair_flatMap {α β : Type} (l : List α) (f : ℕ × α → List β) :
    (l.mapIdx fun k a => (k, a)).flatMap f = l.zipIdx.flatMap fun ci => f (ci.2, ci.1) := by
  have h : (l.mapIdx fun k a => (k, a)) = l.zipIdx.map fun ci => (ci.2, ci.1) :=
    List.ext_getElem (by simp) fun i h1 h2 => by simp
  rw [h, List.flatMap_map]

/-- **The program of the positions carried by a leaf computes them** from the context. -/
theorem leafCarriedProgram_run (tk : Token) (o : ℕ) (c : CarCtx) :
    (leafCarriedProgram P lkP heads tl).run ((tk, o), c) =
      leafCarriedK P.listOne.run tl (fun l => decide (l ∈ heads)) (occKC NT b c) (lenC c) (cutsWC c)
        (fun x => lkP.run (c.1.1, x)) b (leafExpr tk) o := by
  obtain ⟨tag, l, s, t⟩ := tk
  simp only [leafCarriedProgram]
  rcases tag with _ | _ | _ | tag
  · simp only [ifProgram_run, isNatProgram_run, fstK_run, projectFirst_run, decide_true, ↓reduceIte, Program.comp_run,
      sndK_run, leafExpr, leafCarriedK]
    rcases (Bool.eq_false_or_eq_true (P.listOne.run l)).symm with hL | hL
    · simp only [hL, Bool.false_eq_true, ↓reduceIte]
      rw [optCase_run]
      simp only [Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, fstK_run, sndK_run]
      rw [occInfoProgram_run]
      cases occKC NT b c l s t with
      | none => simp [constant_run]
      | some nb =>
          simp only [appP_run, Program.comp_run, Program.fanout_run, inProgram_run, entProgram_run, letterRowProgram_run, ifProgram_run,
            projectFirst_run, projectSecond_run, subP_run, natProgram_run, addP_run, wordLenTP_run, fstK_run, sndK_run,
            rcSc_run, ccRc_run, lenC]
    · simp only [hL, ↓reduceIte, appP_run, ifProgram_run, andP_run, isNatProgram_run, ltP_run, natProgram_run, Program.comp_run,
        Program.fanout_run, projectFirst_run, projectSecond_run, fstK_run, sndK_run, wordLenTP_run, rcSc_run,
        ccRc_run, rcSt_run, singleProgram_run, keyRefProgram_run, subP_run, addP_run, memConst_run, constant_run, lenC]
      congr 1
      · by_cases h : l = tl ∧ 0 < wordLenT c.1.2.2.1 s
        · simp [h.1, h.2]
        · rcases not_and_or.mp h with h | h
          · simp [h]
          · simp [h]
      · by_cases h : l ∈ heads ∧ 0 < wordLenT c.1.2.2.1 t
        · by_cases ht : l = tl <;> simp [h.1, h.2, ht]
        · rcases not_and_or.mp h with h | h
          · simp [h]
          · simp [h]
  · simp [ifProgram_run, isNatProgram_run, ltP_run, fstK_run, natProgram_run, constant_run, leafExpr, leafCarriedK]
  · simp [ifProgram_run, isNatProgram_run, ltP_run, fstK_run, natProgram_run, constant_run, leafExpr, leafCarriedK]
  · have h0 : ¬tag + 3 = 0 := by omega
    have h2 : 2 < tag + 3 := by omega
    simp only [ifProgram_run, isNatProgram_run, ltP_run, fstK_run, natProgram_run, projectFirst_run, Program.comp_run, h0, h2,
      decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, leafExpr, leafCarriedK]
    simp only [flatMapWithProgram_run, enumProgram_run, Program.comp_run, Program.fanout_run, cutLettersProgram_run, fstK_run,
      sndK_run, projectFirst_run, projectSecond_run, ccCuts_run, consP_run, singleProgram_run, keyRefProgram_run,
      keyRefTP_run, inProgram_run, entProgram_run, addP_run, rcSt_run, ccRc_run, cutsWC]
    rw [mapIdx_pair_flatMap]

/-- **The members read by the positions carried by a leaf**, input `((token, o), ctx)` (`leafReadsK` at the leaf of
the token). -/
def leafReadsProgram : Program CLIn (List MemberRead) cLInB readLB :=
  let I := cLInB
  let tk : Program _ Token I tokenBits := (projectFirst tokenBits NB).comp (projectFirst _ _)
  let c : Program _ CarCtx I carCtxB := projectSecond _ _
  let sc : Program _ SCtx I sCtxB := rcSc (ccRc c)
  let tag : Program _ ℕ I NB := fstK tk
  let l : Program _ ℕ I NB := fstK (sndK tk)
  let s : Program _ ℕ I NB := fstK (sndK (sndK tk))
  let t : Program _ ℕ I NB := sndK (sndK (sndK tk))
  let lenS : Program _ ℕ I NB := wordLenTP sc s
  let lenT : Program _ ℕ I NB := wordLenTP sc t
  let inPart : Program _ (List MemberRead) I readLB :=
    ifProgram (andP (isNatProgram l tl) (ltP (natProgram 0) lenS)) (singleProgram (ownReadProgram s (subP lenS (natProgram 1)) (constant I BB false)))
      (constant I _ [])
  let freshPart : Program _ (List MemberRead) I readLB :=
    ifProgram (andP (memConst l heads) (ltP (natProgram 0) lenT)) (singleProgram (ownReadProgram t (natProgram 0) (constant I BB true)))
      (constant I _ [])
  let J := prodBitEncoding (prodBitEncoding NB BB) I
  let nb : Program ((ℕ × Bool) × CLIn) (ℕ × Bool) J (prodBitEncoding NB BB) := entProgram _
  let occPart : Program _ (List MemberRead) J readLB :=
    appP ((letterReadsProgram b).comp ((inProgram s).fanout ((inProgram lenS).fanout (constant J BB false))))
      ((letterReadsProgram b).comp ((inProgram t).fanout
        ((ifProgram ((projectSecond NB BB).comp nb) (subP (inProgram lenT) (natProgram 1)) (inProgram lenT)).fanout (constant J BB true))))
  let couponPart : Program _ (List MemberRead) I readLB :=
    ifProgram (P.listOne.comp l) (appP inPart freshPart)
      (optCase ((occInfoProgram P).comp ((l.fanout (s.fanout t)).fanout c)) (0, false) occPart (constant I _ []))
  let capPart : Program _ (List MemberRead) I readLB :=
    flatMapWithProgram (cutLettersProgram.comp (l.fanout (ccCuts c)))
      (consP (ownReadProgram (inProgram l) (entProgram NB) (constant _ BB false))
        (singleProgram (ownReadProgram (inProgram l) (entProgram NB) (constant _ BB true))))
  ifProgram (isNatProgram tag 0) couponPart (ifProgram (ltP (natProgram 2) tag) capPart (constant I _ []))

/-- **The program of the members read by the positions carried by a leaf computes them** from the context. -/
theorem leafReadsProgram_run (tk : Token) (o : ℕ) (c : CarCtx) :
    (leafReadsProgram P heads tl).run ((tk, o), c) =
      leafReadsK P.listOne.run tl (fun l => decide (l ∈ heads)) (occKC NT b c) (lenC c) (cutsWC c) b (leafExpr tk) := by
  obtain ⟨tag, l, s, t⟩ := tk
  simp only [leafReadsProgram]
  rcases tag with _ | _ | _ | tag
  · simp only [ifProgram_run, isNatProgram_run, fstK_run, projectFirst_run, decide_true, ↓reduceIte, Program.comp_run,
      sndK_run, leafExpr, leafReadsK]
    rcases (Bool.eq_false_or_eq_true (P.listOne.run l)).symm with hL | hL
    · simp only [hL, Bool.false_eq_true, ↓reduceIte]
      rw [optCase_run]
      simp only [Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, fstK_run, sndK_run]
      rw [occInfoProgram_run]
      cases occKC NT b c l s t with
      | none => simp [constant_run]
      | some nb =>
          simp only [appP_run, Program.comp_run, Program.fanout_run, inProgram_run, entProgram_run, letterReadsProgram_run, ifProgram_run,
            projectFirst_run, projectSecond_run, subP_run, natProgram_run, constant_run, wordLenTP_run, fstK_run,
            sndK_run, rcSc_run, ccRc_run, lenC]
    · simp only [hL, ↓reduceIte, appP_run, ifProgram_run, andP_run, isNatProgram_run, ltP_run, natProgram_run, Program.comp_run,
        projectFirst_run, projectSecond_run, fstK_run, sndK_run, wordLenTP_run, rcSc_run,
        ccRc_run, singleProgram_run, ownReadProgram_run, subP_run, memConst_run, constant_run, lenC]
      congr 1
      · by_cases h : l = tl ∧ 0 < wordLenT c.1.2.2.1 s
        · simp [h.1, h.2]
        · rcases not_and_or.mp h with h | h
          · simp [h]
          · simp [h]
      · by_cases h : l ∈ heads ∧ 0 < wordLenT c.1.2.2.1 t
        · simp [h.1, h.2]
        · rcases not_and_or.mp h with h | h
          · simp [h]
          · simp [h]
  · simp [ifProgram_run, isNatProgram_run, ltP_run, fstK_run, natProgram_run, constant_run, leafExpr, leafReadsK]
  · simp [ifProgram_run, isNatProgram_run, ltP_run, fstK_run, natProgram_run, constant_run, leafExpr, leafReadsK]
  · have h0 : ¬tag + 3 = 0 := by omega
    have h2 : 2 < tag + 3 := by omega
    simp only [ifProgram_run, isNatProgram_run, ltP_run, fstK_run, natProgram_run, projectFirst_run, Program.comp_run, h0, h2,
      decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, leafExpr, leafReadsK]
    simp only [flatMapWithProgram_run, Program.comp_run, Program.fanout_run, cutLettersProgram_run, fstK_run, sndK_run,
      projectFirst_run, projectSecond_run, ccCuts_run, consP_run, singleProgram_run, ownReadProgram_run, inProgram_run, entProgram_run,
      constant_run, cutsWC]

end Leaf

/-! ## The owners -/

section Owner

variable {L : ExactFieldPresentation} {R : RecordDatum L} {NT : NodeTables R.signature} {b : ℕ}
  (P : NodeTablePrograms NT b) (Q : NodeWindowPrograms NT b)
  (lkP : Program (MacroState × (ℕ × ℕ)) (ℕ × Bool × Bool) (prodBitEncoding macroStateBits (prodBitEncoding NB NB)) KeyB)
  (heads : List ℕ) (tl : ℕ)

/-- The input of an owner: its recipe with the context. -/
abbrev cOInB : BitEncoding (Recipe × CarCtx) := prodBitEncoding exprBits carCtxB

/-- The leaf tokens of the recipe of an owner, input `(recipe, ctx)`. -/
def ownerLeafTokensProgram : Program (Recipe × CarCtx) (List Token) cOInB (listBitEncoding tokenBits) :=
  filterWithProgram (exprTokensProgram.comp (projectFirst _ _)) (ltP (fstK (entProgram tokenBits)) (natProgram 4))

/-- Running the program `ownerLeafTokensProgram` on `(r, c)` returns `leafToks r`. -/
@[simp] theorem ownerLeafTokensProgram_run (r : Recipe) (c : CarCtx) : ownerLeafTokensProgram.run (r, c) = leafToks r := by
  simp [ownerLeafTokensProgram, leafToks]

/-- The numbers of variables of the leaves of the recipe of an owner, input `(recipe, ctx)` (`nvTokC`). -/
def ownerLeafVarsProgram : Program (Recipe × CarCtx) (List ℕ) cOInB (listBitEncoding NB) :=
  let et : Program (Recipe × CarCtx) ExprTables cOInB exprTablesBits := ccEt (projectSecond _ _)
  mapWithProgram ownerLeafTokensProgram (varCountProgram (transTokCWP P Q (entProgram tokenBits) (inProgram (raProgram et)) (inProgram (winsProgram et))
    (inProgram (nodesP et)) (inProgram (spinesProgram et)) (inProgram (cutsP et))))

/-- Running the program `ownerLeafVarsProgram P Q` on `(r, c)` returns `(leafToks r).map (nvTokC NT b c)`. -/
theorem ownerLeafVarsProgram_run (r : Recipe) (c : CarCtx) :
    (ownerLeafVarsProgram P Q).run (r, c) = (leafToks r).map (nvTokC NT b c) := by
  simp only [ownerLeafVarsProgram, mapWithProgram_run, ownerLeafTokensProgram_run, varCountProgram_run, transTokCWP_run, entProgram_run, inProgram_run,
    raProgram_run, winsProgram_run, nodesP_run, spinesProgram_run, cutsP_run, ccEt_run, projectSecond_run]
  rfl

/-- The leaf at an enumerated place of an owner with its variable offset, and the context. -/
def ownerLeafAtProgram : Program ((ℕ × Token) × (Recipe × CarCtx)) CLIn (prodBitEncoding (prodBitEncoding NB tokenBits) cOInB)
    cLInB :=
  ((sndK (entProgram _)).fanout (sumTakeProgram (fstK (entProgram _)) (inProgram (ownerLeafVarsProgram P Q)))).fanout
    (inProgram (projectSecond exprBits carCtxB))

/-- Running the program `ownerLeafAtProgram P Q` on `((k, t), (r, c))` returns `((t, (((leafToks r).take
k).map (nvTokC NT b c)).sum), c)`. -/
theorem ownerLeafAtProgram_run (k : ℕ) (t : Token) (r : Recipe) (c : CarCtx) :
    (ownerLeafAtProgram P Q).run ((k, t), (r, c)) = ((t, (((leafToks r).take k).map (nvTokC NT b c)).sum), c) := by
  simp only [ownerLeafAtProgram, Program.fanout_run, sndK_run, fstK_run, entProgram_run, sumTakeProgram_run, inProgram_run,
    ownerLeafVarsProgram_run, projectSecond_run, List.map_take]

/-- **The positions carried by an owner**, input `(recipe, ctx)`: leaf by leaf, every leaf from the number of variables
of the leaves before it. -/
def ownerCarriedProgram : Program (Recipe × CarCtx) (List ((ℕ × ℕ × Bool) × ℕ)) cOInB entryLB :=
  flatMapWithProgram (enumProgram ownerLeafTokensProgram) ((leafCarriedProgram P lkP heads tl).comp (ownerLeafAtProgram P Q))

/-- Running the owner carried program returns the carried entries of the leaves. -/
theorem ownerCarriedProgram_run (r : Recipe) (c : CarCtx) :
    (ownerCarriedProgram P Q lkP heads tl).run (r, c) =
      (List.range (leafToks r).length).flatMap fun k =>
        leafCarriedK P.listOne.run tl (fun l => decide (l ∈ heads)) (occKC NT b c) (lenC c) (cutsWC c)
          (fun x => lkP.run (c.1.1, x)) b (leafExpr ((leafToks r).getD k (0, 0, 0, 0)))
          (((leafToks r).take k).map (nvTokC NT b c)).sum := by
  simp only [ownerCarriedProgram, flatMapWithProgram_run, enumProgram_run, ownerLeafTokensProgram_run, Program.comp_run]
  rw [mapIdx_pair_eq_range _ (0, 0, 0, 0), List.flatMap_map]
  refine List.flatMap_congr fun k _ => ?_
  rw [ownerLeafAtProgram_run, leafCarriedProgram_run]

/-- **The members read by the positions carried by an owner**, input `(recipe, ctx)`: leaf by leaf. -/
def ownerReadsProgram : Program (Recipe × CarCtx) (List MemberRead) cOInB readLB :=
  flatMapWithProgram ownerLeafTokensProgram ((leafReadsProgram P heads tl).comp
    (((entProgram tokenBits).fanout (natProgram 0)).fanout (inProgram (projectSecond exprBits carCtxB))))

/-- Running the owner reads program returns the reads of the leaves. -/
theorem ownerReadsProgram_run (r : Recipe) (c : CarCtx) :
    (ownerReadsProgram P heads tl).run (r, c) =
      (leafToks r).flatMap fun t =>
        leafReadsK P.listOne.run tl (fun l => decide (l ∈ heads)) (occKC NT b c) (lenC c) (cutsWC c) b
          (leafExpr t) := by
  simp only [ownerReadsProgram, flatMapWithProgram_run, ownerLeafTokensProgram_run, Program.comp_run, Program.fanout_run, entProgram_run,
    natProgram_run, inProgram_run, projectSecond_run]
  refine List.flatMap_congr fun t _ => ?_
  rw [leafReadsProgram_run]

end Owner

end SymPlGH.Record.Direct.CutGraph
