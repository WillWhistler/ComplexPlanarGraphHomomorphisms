module

public import SymPlGH.Even.Direct.TypingMarksTables
public import SymPlGH.Even.Direct.Cut.CutPositionsRouteP
public import SymPlGH.Even.Direct.Cut.CutVirtProgram
public import SymPlGH.Even.Direct.Cut.CutLetterProgram
public import SymPlGH.Even.Direct.Cut.CutStartLetterProgram
public import SymPlGH.Even.Direct.DerivedAddrsProgram
public import SymPlGH.Even.Direct.TrackNodesExprProg
public import SymPlGH.Even.Direct.TrackElimMoves

/-!
# The program of the typing starts of the route

Lemma 14.34 (the decorated word program has polynomial size and is computed in polynomial time; a start reader is
applied after the stored state, directly on its letter), Lemma 14.37 (no enumeration along expansion paths) and
Lemma 14.34 (every strand `τ` of the expansion (Lemma 14.23) has a chosen start, at
an end or at a cut of a circle, with a variable `x_τ`).

The typing starts of a vertex read off the context of the tables (`vertexMarksT`) are computed by one program
(`vertexMarksProgram`): the label of a node from its code in the replayed program of the starts (`nodeLabelProgram`), the label of
a read from one descent of the replayed program (`readLabelProgram`), the direction of a port place of a coupon node
(`couponEndProgram`) and the test at the end read by a carried position from the tokens of its member read (`ownTestProgram`). The
typing starts of the state are those of its vertices at the variable offsets of the tracking elimination
(`typingMarksTP`). The context is computed from the bound and the state (`tyCtxProgram`), the offsets by the program of the
tracking elimination (`rKtProgram`), so the program of the typing starts of the route (`routeTypingMarksP`) computes the
starts of the compiled respelled terminal state with the typing starts of its vertices (`routeTypingMarksP_run`), and
its version on a family of states reads the bound off the size of the input (`routeTypingMarksFamilyProgram`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CutGraph

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.Record.Direct.DecoProgram
open SymPlGH.Record.Direct.CompileProg hiding readsProgram readsProgram_run readEntryProgram readEntryProgram_run appP
  appP_run
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run flatMapWithProgram flatMapWithProgram_run entProgram entProgram_run inProgram inProgram_run
  filterWithProgram filterWithProgram_run lengthProgram lengthProgram_run takeP takeP_run dropP dropP_run zipP zipP_run natProgram natProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (appP appP_run getDP getDP_run subP subP_run addP addP_run)
open SymPlGH.Record.Direct.TrackW (TrackNodeTables trackNodeTablesBits TNTupleT tnTupleBits startsP startsP_run
  endsP endsP_run endAtP endAtP_run)

/-! ## The encodings -/

/-- The encoding of a start: a label and a variable. -/
abbrev MarkB : BitEncoding ((ℕ × ℕ) × ℕ) := prodBitEncoding (prodBitEncoding NB NB) NB

/-- The encoding of the context of the typing starts. -/
abbrev tyCtxB : BitEncoding TyCtx :=
  prodBitEncoding (listBitEncoding vertB) (prodBitEncoding trackNodeTablesBits
    (prodBitEncoding (listBitEncoding cEndBits) (prodBitEncoding cutsB (prodBitEncoding (listBitEncoding sSB)
      (prodBitEncoding sCtxB (prodBitEncoding NB NB))))))

/-! ## The parts of the starts of a vertex -/

section Parts

variable {I : Type} {eI : BitEncoding I}

/-- **Membership in a list read off the input.** -/
def memListProgram {A : Type} [BEq A] [LawfulBEq A] {eA : BitEncoding A} (x : Program I A eI eA)
    (l : Program I (List A) eI (listBitEncoding eA)) : Program I Bool eI BB :=
  lessThan.comp (((firstIndexFramedList eA).comp (x.fanout l)).fanout (lengthProgram l))

/-- Running the program `memListProgram x l` on `i` returns `decide (x.run i ∈ l.run i)`. -/
@[simp] theorem memListProgram_run {A : Type} [BEq A] [LawfulBEq A] {eA : BitEncoding A} (x : Program I A eI eA)
    (l : Program I (List A) eI (listBitEncoding eA)) (i : I) : (memListProgram x l).run i = decide (x.run i ∈ l.run i) := by
  simp only [memListProgram, Program.comp_run, Program.fanout_run, firstIndexFramedList_run, lengthProgram_run, lessThan_run]
  exact decide_eq_decide.mpr List.idxOf_lt_length_iff

/-- **The label of the node at an address** (`nodeLabelT`): the label of a letter node of the replayed program of the
starts below the length of the ribbon program, read off its code, the fresh label of the address above it. -/
def nodeLabelProgram (ps : Program I DecoProgram eI decoProgramBits) (rl fr a : Program I ℕ eI NB) :
    Program I (ℕ × ℕ) eI (prodBitEncoding NB NB) :=
  let code : Program I (ℕ × ℕ × ℕ × ℕ × Bool) eI dCB := decoCodeProgram.comp (getDP a ps DecoNode.empty)
  let tag : Program I ℕ eI NB := (projectFirst NB _).comp code
  let y : Program I ℕ eI NB := (projectFirst NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp code))
  let z : Program I ℕ eI NB :=
    (projectFirst NB BB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp code)))
  ifProgram (ltP a rl) (ifProgram (eqP tag (natProgram 1)) (y.fanout z) (constant eI _ (0, 0))) (fr.fanout a)

/-- Running the program `nodeLabelProgram ps rl fr a` on `i` returns `nodeLabelT (ps.run i) (rl.run i)
(fr.run i) (a.run i)`. -/
@[simp] theorem nodeLabelProgram_run (ps : Program I DecoProgram eI decoProgramBits) (rl fr a : Program I ℕ eI NB) (i : I) :
    (nodeLabelProgram ps rl fr a).run i = nodeLabelT (ps.run i) (rl.run i) (fr.run i) (a.run i) := by
  simp only [nodeLabelProgram, ifProgram_run, ltP_run, eqP_run, natProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, decoCodeProgram_run, getDP_run, constant_run, nodeLabelT, DecoProgram.node, decide_eq_true_eq]
  rfl

/-- **The label of a read** (`readLabelT`): the label of the letter at the place of its start in the replayed program
of the starts, by one descent. -/
def readLabelProgram (ts : Program I TableState eI (prodBitEncoding decoProgramBits tableB))
    (st : Program I (StrandStart × (ℕ × ℕ × ℕ)) eI StB) : Program I (ℕ × ℕ) eI (prodBitEncoding NB NB) :=
  let e : Program I ℕ eI NB := (projectFirst NB NB).comp ((projectFirst _ _).comp st)
  let j : Program I ℕ eI NB := (projectSecond NB NB).comp ((projectFirst _ _).comp st)
  let a : Program I ℕ eI NB := tableAddrProgram.comp (e.fanout ((projectSecond _ _).comp ts))
  let lt : Program I (Option (Letter × (ℕ × ℕ))) eI (optionBitEncoding LabB) :=
    decoLetterAtProgram.comp (((projectFirst _ _).comp ts).fanout (a.fanout j))
  optCase lt ((0, false), (0, 0)) ((projectSecond PB (prodBitEncoding NB NB)).comp (projectFirst LabB eI))
    (constant eI _ (0, 0))

/-- Running the program `readLabelProgram ts st` on `i` returns `readLabelT (ts.run i) (st.run i)`. -/
@[simp] theorem readLabelProgram_run (ts : Program I TableState eI (prodBitEncoding decoProgramBits tableB))
    (st : Program I (StrandStart × (ℕ × ℕ × ℕ)) eI StB) (i : I) :
    (readLabelProgram ts st).run i = readLabelT (ts.run i) (st.run i) := by
  simp only [readLabelProgram]
  rw [optCase_run]
  simp only [Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, tableAddrProgram_run,
    decoLetterAtProgram_run, constant_run]
  unfold readLabelT
  cases ((ts.run i).1.word (tableAddr (ts.run i).2 (st.run i).1.1))[(st.run i).1.2]? <;> rfl

/-- **The test at a port place of a coupon node** (`couponEndT`): the place leaves a coupon node not of list `1`, from
the vertices, the context of the starts and the program of the labels of list `1`. -/
def couponEndProgram (listOneP : Program ℕ Bool NB BB) (vs : Program I (List MacroVertex) eI (listBitEncoding vertB))
    (sc : Program I SCtx eI sCtxB) (v k j : Program I ℕ eI NB) : Program I Bool eI BB :=
  let vtx : Program I MacroVertex eI vertB := getDP v vs (.inl 0, [])
  let kinds : Program I (Option ℕ × Option SymPlGH.Record.Direct.Expr) eI _ :=
    kindProgram.comp ((projectFirst _ RB).comp vtx)
  let q : Program I (ℕ × Bool) eI PB := getDP k ((projectSecond _ RB).comp vtx) (0, false)
  let lt : Program I (List ℕ × List (ℕ × ℕ)) eI (prodBitEncoding LNB tableB) :=
    (projectFirst _ NB).comp ((projectSecond _ _).comp ((projectSecond _ _).comp sc))
  let len : Program I ℕ eI NB :=
    getDP (tableAddrProgram.comp (((projectFirst NB BB).comp q).fanout ((projectSecond LNB tableB).comp lt)))
      ((projectFirst LNB tableB).comp lt) 0
  let dir : Program I Bool eI BB := portDirProgram.comp (q.fanout (j.fanout (len.fanout ((projectFirst _ _).comp sc))))
  optCase ((projectFirst _ _).comp kinds) 0 (andP (notP (listOneP.comp (entProgram NB))) (inProgram dir)) (constant eI BB false)

/-- Under `hlo`, running the program `couponEndProgram listOneP vs sc v k j` on `i` returns `couponEndT
(vs.run i) lo (sc.run i) (v.run i) (k.run i) (j.run i)`. -/
theorem couponEndProgram_run (listOneP : Program ℕ Bool NB BB) {lo : ℕ → Bool} (hlo : ∀ l, listOneP.run l = lo l)
    (vs : Program I (List MacroVertex) eI (listBitEncoding vertB)) (sc : Program I SCtx eI sCtxB)
    (v k j : Program I ℕ eI NB) (i : I) :
    (couponEndProgram listOneP vs sc v k j).run i = couponEndT (vs.run i) lo (sc.run i) (v.run i) (k.run i) (j.run i) := by
  simp only [couponEndProgram]
  rw [optCase_run]
  simp only [Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, getDP_run, kindProgram,
    entProgram_run, inProgram_run, andP_run, notP_run, hlo, portDirProgram_run, tableAddrProgram_run, constant_run]
  unfold couponEndT portLenT
  cases ((vs.run i).getD (v.run i) (.inl 0, [])).1 with
  | inl l => simp [twoWaySumProgram_run_inl, optionSome_run, constant_run]
  | inr r => simp [twoWaySumProgram_run_inr, optionSome_run, constant_run]

/-- The tokens of a member read are never empty. -/
theorem MemberRead.tokens_ne_nil : ∀ m : MemberRead, m.tokens ≠ []
  | .at _ _ => by simp [MemberRead.tokens]
  | .ratio _ _ _ => by simp [MemberRead.tokens]

/-- A member read with one token reads one end. -/
theorem MemberRead.length_tokens_ratio (t a b : MemberRead) : 1 < (MemberRead.ratio t a b).tokens.length := by
  have ht := List.length_pos_of_ne_nil (MemberRead.tokens_ne_nil t)
  simp only [MemberRead.tokens, List.length_append, List.length_singleton]
  omega

/-- **The test at the end read by a carried position** (`ownEndTest`) from the tokens of its member read: at a port
place of a coupon node the direction of the place, at an end of a letter of an owner the free legs and the cuts. -/
def ownTestProgram (listOneP : Program ℕ Bool NB BB) (vs : Program I (List MacroVertex) eI (listBitEncoding vertB))
    (sc : Program I SCtx eI sCtxB) (legs : Program I (List CEnd) eI (listBitEncoding cEndBits))
    (cuts : Program I (List (ℕ × ℕ)) eI cutsB) (m : Program I MemberRead eI memberReadBits) : Program I Bool eI BB :=
  let tk : Program I (List (Option (CEnd × AccTerm))) eI (listBitEncoding readTokBits) := readToksProgram m
  let h : Program I (Option (CEnd × AccTerm)) eI readTokBits := getDP (natProgram 0) tk none
  let J := prodBitEncoding (prodBitEncoding cEndBits accTermBits) eI
  let code : Program ((CEnd × AccTerm) × I) (ℕ × ℕ × ℕ × ℕ) J cEndCodeBits :=
    cEndCodeProgram.comp ((projectFirst cEndBits accTermBits).comp (entProgram _))
  let tag : Program _ ℕ J NB := (projectFirst NB _).comp code
  let a : Program _ ℕ J NB := (projectFirst NB _).comp ((projectSecond NB _).comp code)
  let c : Program _ ℕ J NB := (projectFirst NB NB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp code))
  let d : Program _ ℕ J NB := (projectSecond NB NB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp code))
  let x : Program _ (ℕ × ℕ) J (prodBitEncoding NB NB) := a.fanout c
  let cutM : Program _ Bool J BB := memListProgram x (inProgram cuts)
  let legM (b : Bool) : Program _ Bool J BB := memListProgram (ownEndProgram x (constant J BB b)) (inProgram legs)
  let ownB : Program _ Bool J BB := ifProgram (eqP d (natProgram 1)) (andP (legM false) (notP cutM)) (orP cutM (legM true))
  let termB : Program _ Bool J BB := couponEndProgram listOneP (inProgram vs) (inProgram sc) a c d
  andP (eqP (lengthProgram tk) (natProgram 1)) (optCase h (.term 0 0 0, .one) (ifProgram (eqP tag (natProgram 0)) ownB termB)
    (constant eI BB false))

/-- Under `hlo`, running the program `ownTestProgram listOneP vs sc legs cuts m` on `i` returns the value
of `ownEndTest` given in the statement. -/
theorem ownTestProgram_run (listOneP : Program ℕ Bool NB BB) {lo : ℕ → Bool} (hlo : ∀ l, listOneP.run l = lo l)
    (vs : Program I (List MacroVertex) eI (listBitEncoding vertB)) (sc : Program I SCtx eI sCtxB)
    (legs : Program I (List CEnd) eI (listBitEncoding cEndBits)) (cuts : Program I (List (ℕ × ℕ)) eI cutsB)
    (m : Program I MemberRead eI memberReadBits) (i : I) :
    (ownTestProgram listOneP vs sc legs cuts m).run i =
      ownEndTest (couponEndT (vs.run i) lo (sc.run i)) (fun s => decide (s ∈ legs.run i))
        (fun x => decide (x ∈ cuts.run i)) (m.run i) := by
  simp only [ownTestProgram, andP_run, eqP_run, lengthProgram_run, readToksProgram_run, natProgram_run]
  cases hm : m.run i with
  | «at» e g =>
      simp only [MemberRead.tokens, List.length_singleton, decide_true, Bool.true_and]
      rw [optCase_run]
      simp only [getDP_run, readToksProgram_run, natProgram_run, hm, MemberRead.tokens, List.getD_cons_zero]
      cases e with
      | own x b =>
          simp only [ifProgram_run, eqP_run, natProgram_run, Program.comp_run, projectFirst_run, projectSecond_run, entProgram_run,
            cEndCodeProgram_run, CEnd.code, Program.fanout_run, memListProgram_run, inProgram_run, ownEndProgram_run, constant_run, andP_run,
            notP_run, orP_run, ownEndTest]
          cases b <;> simp
      | term v k j =>
          simp only [ifProgram_run, eqP_run, natProgram_run, Program.comp_run, projectFirst_run, entProgram_run, cEndCodeProgram_run,
            CEnd.code, ownEndTest]
          simp only [one_ne_zero, decide_false, Bool.false_eq_true, ↓reduceIte]
          rw [couponEndProgram_run listOneP hlo]
          rfl
  | ratio t a b =>
      have hlen := MemberRead.length_tokens_ratio t a b
      simp only [ownEndTest]
      rw [show decide ((MemberRead.ratio t a b).tokens.length = 1) = false from decide_eq_false (by omega)]
      rfl

end Parts

/-! ## The starts of a vertex and of the state -/

section Vertex

/-- The fields of the tables of the tracked nodes, from a program computing them. -/
def tbTupleProgram {I : Type} {eI : BitEncoding I} (t : Program I TrackNodeTables eI trackNodeTablesBits) :
    Program I TNTupleT eI tnTupleBits :=
  Program.ofEncodedWord tnTupleBits ((encodeAsBits trackNodeTablesBits).comp t) (fun i => (t.run i).toTuple)
    fun _ => rfl

/-- Running the program `tbTupleProgram t` on `i` returns `(t.run i).toTuple`. -/
@[simp] theorem tbTupleProgram_run {I : Type} {eI : BitEncoding I} (t : Program I TrackNodeTables eI trackNodeTablesBits)
    (i : I) : (tbTupleProgram t).run i = (t.run i).toTuple := rfl

/-- The input of the program of the starts of a vertex: the vertex with its variable offset, and the context. -/
abbrev vMInB : BitEncoding ((ℕ × ℕ) × TyCtx) := prodBitEncoding (prodBitEncoding NB NB) tyCtxB

/-- **The typing starts of a vertex at its variable offset** (`vertexMarksT`, shifted), input `((v, o), context)`. -/
def vertexMarksProgram (listOneP : Program ℕ Bool NB BB) :
    Program ((ℕ × ℕ) × TyCtx) (List ((ℕ × ℕ) × ℕ)) vMInB (listBitEncoding MarkB) :=
  let I := vMInB
  let v : Program _ ℕ I NB := (projectFirst NB NB).comp (projectFirst _ _)
  let o : Program _ ℕ I NB := (projectSecond NB NB).comp (projectFirst _ _)
  let c : Program _ TyCtx I tyCtxB := projectSecond _ _
  let vs : Program _ (List MacroVertex) I (listBitEncoding vertB) := (projectFirst _ _).comp c
  let c1 := (projectSecond _ _).comp c
  let tb : Program _ TrackNodeTables I trackNodeTablesBits := (projectFirst _ _).comp c1
  let c2 := (projectSecond _ _).comp c1
  let legs : Program _ (List CEnd) I (listBitEncoding cEndBits) := (projectFirst _ _).comp c2
  let c3 := (projectSecond _ _).comp c2
  let cuts : Program _ (List (ℕ × ℕ)) I cutsB := (projectFirst _ _).comp c3
  let c4 := (projectSecond _ _).comp c3
  let nsl : Program _ (List StrandStart) I (listBitEncoding sSB) := (projectFirst _ _).comp c4
  let c5 := (projectSecond _ _).comp c4
  let sc : Program _ SCtx I sCtxB := (projectFirst _ _).comp c5
  let rl : Program _ ℕ I NB := (projectFirst NB NB).comp ((projectSecond _ _).comp c5)
  let fr : Program _ ℕ I NB := (projectSecond NB NB).comp ((projectSecond _ _).comp c5)
  let tup : Program _ TNTupleT I tnTupleBits := tbTupleProgram tb
  let et : Program _ SymPlGH.Record.Direct.TrackW.ExprTables I SymPlGH.Record.Direct.TrackW.exprTablesBits :=
    (projectFirst _ _).comp tup
  let C : Program _ (List ((ℕ × ℕ × Bool) × ℕ)) I (listBitEncoding (prodBitEncoding cellBits NB)) :=
    getDP v ((projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp tup))) []
  let M : Program _ (List MemberRead) I (listBitEncoding memberReadBits) :=
    getDP v ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp tup))) []
  let row : Program _ (List (ℕ × Bool)) I RB := (projectSecond _ RB).comp (getDP v vs (.inl 0, []))
  let J := prodBitEncoding StB I
  let st : Program _ (StrandStart × (ℕ × ℕ × ℕ)) J StB := entProgram StB
  let port : Program _ (ℕ × Bool) J PB :=
    ((projectFirst NB NB).comp ((projectFirst _ _).comp st)).fanout
      (endAtP ((projectFirst NB _).comp ((projectSecond NB _).comp ((projectSecond _ _).comp st)))
        (inProgram (endsP et)))
  let S : Program _ (List (StrandStart × (ℕ × ℕ × ℕ))) I (listBitEncoding StB) :=
    filterWithProgram (startsP et) (memRow.comp (port.fanout (inProgram row)))
  let n : Program _ ℕ I NB := subP (lengthProgram C) (lengthProgram S)
  let ps : Program _ DecoProgram I decoProgramBits := (projectFirst _ _).comp ((projectFirst _ _).comp sc)
  let ts : Program _ TableState I (prodBitEncoding decoProgramBits tableB) := (projectFirst _ _).comp sc
  let K := prodBitEncoding (prodBitEncoding (prodBitEncoding cellBits NB) memberReadBits) I
  let cm := entProgram (eI := I) (prodBitEncoding (prodBitEncoding cellBits NB) memberReadBits)
  let pos : Program _ (ℕ × ℕ × Bool) K cellBits := (projectFirst cellBits NB).comp ((projectFirst _ _).comp cm)
  let var : Program _ ℕ K NB := (projectSecond cellBits NB).comp ((projectFirst _ _).comp cm)
  let mr : Program _ MemberRead K memberReadBits := (projectSecond _ memberReadBits).comp cm
  let lab : Program _ (ℕ × ℕ) K (prodBitEncoding NB NB) :=
    ifProgram (eqP ((projectFirst NB _).comp ((projectSecond NB _).comp pos)) (natProgram 0))
      (nodeLabelProgram (inProgram ps) (inProgram rl) (inProgram fr) ((projectFirst NB _).comp pos)) (constant K _ (0, 0))
  let ownBody : Program _ (Option ((ℕ × ℕ) × ℕ)) K (optionBitEncoding MarkB) :=
    ifProgram (ownTestProgram listOneP (inProgram vs) (inProgram sc) (inProgram legs) (inProgram cuts) mr) ((optionSome MarkB).comp (lab.fanout var))
      (constant K _ none)
  let ownPart : Program _ (List ((ℕ × ℕ) × ℕ)) I (listBitEncoding MarkB) :=
    (compactOptionFramedList MarkB ((0, 0), 0)).comp
      (mapWithProgram (zipP (.at (.term 0 0 0) .one) (takeP n C) (takeP n M)) ownBody)
  let L := prodBitEncoding (prodBitEncoding StB (prodBitEncoding cellBits NB)) I
  let sc' := entProgram (eI := I) (prodBitEncoding StB (prodBitEncoding cellBits NB))
  let rst : Program _ (StrandStart × (ℕ × ℕ × ℕ)) L StB := (projectFirst _ _).comp sc'
  let rvar : Program _ ℕ L NB := (projectSecond cellBits NB).comp ((projectSecond StB _).comp sc')
  let rlab : Program _ (ℕ × ℕ) L (prodBitEncoding NB NB) := readLabelProgram (inProgram ts) rst
  let readBody : Program _ (Option ((ℕ × ℕ) × ℕ)) L (optionBitEncoding MarkB) :=
    ifProgram (notP (memListProgram rlab (inProgram nsl))) ((optionSome MarkB).comp (rlab.fanout rvar)) (constant L _ none)
  let readPart : Program _ (List ((ℕ × ℕ) × ℕ)) I (listBitEncoding MarkB) :=
    (compactOptionFramedList MarkB ((0, 0), 0)).comp
      (mapWithProgram (zipP ((0, 0, false), 0) S (dropP n C)) readBody)
  mapWithProgram (appP ownPart readPart)
    (((projectFirst _ NB).comp (entProgram MarkB)).fanout (addP ((projectSecond _ NB).comp (entProgram MarkB)) (inProgram o)))

/-- Under `hlo`, running the program `vertexMarksProgram listOneP` on `((v, o), c)` returns `(vertexMarksT
lo c v).map fun s => (s.1, s.2 + o)`. -/
theorem vertexMarksProgram_run (listOneP : Program ℕ Bool NB BB) {lo : ℕ → Bool} (hlo : ∀ l, listOneP.run l = lo l)
    (v o : ℕ) (c : TyCtx) :
    (vertexMarksProgram listOneP).run ((v, o), c) = (vertexMarksT lo c v).map fun s => (s.1, s.2 + o) := by
  simp only [vertexMarksProgram, mapWithProgram_run, appP_run, Program.comp_run, compactOptionFramedList_run, zipP_run,
    takeP_run, dropP_run, subP_run, lengthProgram_run, getDP_run, projectFirst_run, projectSecond_run, tbTupleProgram_run,
    filterWithProgram_run, Program.fanout_run, entProgram_run, inProgram_run, addP_run, memRow_run, endAtP_run, startsP_run,
    endsP_run, TrackW.TrackNodeTables.toTuple]
  unfold vertexMarksT vertexMarksData marksOfData readsOfData rowStartsT readPort
  simp only [List.filterMap_map]
  congr 2
  · refine List.filterMap_congr rfl fun cm _ => ?_
    simp only [Function.comp_apply, id_eq, ifProgram_run, ownTestProgram_run listOneP hlo, Program.comp_run, projectFirst_run,
      projectSecond_run, entProgram_run, inProgram_run, eqP_run, natProgram_run, nodeLabelProgram_run, constant_run, optionSome_run,
      Program.fanout_run, decide_eq_true_eq]
    rfl
  · refine List.filterMap_congr rfl fun sc _ => ?_
    simp only [Function.comp_apply, id_eq, ifProgram_run, notP_run, memListProgram_run, readLabelProgram_run, Program.comp_run,
      projectFirst_run, projectSecond_run, entProgram_run, inProgram_run, optionSome_run, constant_run, Program.fanout_run]

/-- **The typing starts of a state at the variable offsets** (`typingMarksT`), input `(context, offsets)`. -/
def typingMarksTP (listOneP : Program ℕ Bool NB BB) :
    Program (TyCtx × List (ℕ × ℕ)) (List ((ℕ × ℕ) × ℕ))
      (prodBitEncoding tyCtxB (listBitEncoding (prodBitEncoding NB NB))) (listBitEncoding MarkB) :=
  flatMapWithProgram (projectSecond _ _) ((vertexMarksProgram listOneP).comp ((entProgram _).fanout ((projectFirst _ _).comp
    (projectSecond (prodBitEncoding NB NB) _))))

/-- Under `hlo`, running the program `typingMarksTP listOneP` on `(c, offs)` returns `typingMarksT
lo c offs`. -/
theorem typingMarksTP_run (listOneP : Program ℕ Bool NB BB) {lo : ℕ → Bool} (hlo : ∀ l, listOneP.run l = lo l)
    (c : TyCtx) (offs : List (ℕ × ℕ)) :
    (typingMarksTP listOneP).run (c, offs) = typingMarksT lo c offs := by
  simp only [typingMarksTP, flatMapWithProgram_run, projectSecond_run, Program.comp_run, Program.fanout_run, entProgram_run,
    projectFirst_run]
  unfold typingMarksT marksAtOffsets
  refine List.flatMap_congr fun vo _ => ?_
  exact vertexMarksProgram_run listOneP hlo vo.1 vo.2 c

end Vertex

/-! ## The program of the route -/

section Program

open SymPlGH.Evaluation.Odd.Record (RecordDatum)

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {NT : NodeTables R.signature}
  {b : ℕ} (P : NodeTablePrograms NT b) (Q : TrackW.NodeWindowPrograms NT b) (Xc : CompressedExpansion R.signature)
  (letterP : Program (ℕ × Bool) ℕ PB NB) (hletter : ∀ x, letterP.run x = (Xc.letterOf x).val)
  {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool} {I : OrbitIds listOne tsrc rail}
  (O : OrbitIdPrograms I) (legsRP : Program MacroState (List (CEnd × StartRep)) macroStateBits cERLB)
  (nslP : Program (MacroState × List (CEnd × StartRep)) (List StrandStart) (prodBitEncoding macroStateBits cERLB)
    (listBitEncoding sSB))
  (ttP : Program (List Unit × MacroState) TrackTables circleInB trackTablesBits)
  (tbP : Program (List Unit × MacroState) TrackNodeTables circleInB trackNodeTablesBits)
  (listOneP : Program ℕ Bool NB BB)

/-- **The context of the typing starts of the respelled state** (`tyCtxOf`), input `(bound, state)`: its vertices, the
tables of its tracked nodes at the bound, its free legs, the cuts of its circles at the bound, the labels its nodes
start, the context of its starts, the length of its ribbon program and its fresh ribbon. -/
def tyCtxProgram : Program (List Unit × MacroState) TyCtx circleInB tyCtxB :=
  let vs : Program _ (List MacroVertex) circleInB (listBitEncoding vertB) :=
    (projectSecond _ _).comp ((projectSecond _ _).comp ((projectFirst macroBits _).comp rStProgram))
  let legsR : Program _ (List (CEnd × StartRep)) circleInB cERLB := legsRP.comp rStProgram
  let legs : Program _ (List CEnd) circleInB (listBitEncoding cEndBits) :=
    mapWithProgram legsR ((projectFirst cEndBits startRepBits).comp (entProgram _))
  vs.fanout ((tbP.comp rBP).fanout (legs.fanout (((circleCutsProgram O).comp rBP).fanout
    ((nslP.comp (rStProgram.fanout legsR)).fanout ((sCtxProgram.comp rStProgram).fanout
      ((DerivedProg.ribbonLenProgram.comp rStProgram).fanout (freshRibbonProgram.comp rStProgram)))))))

/-- Running the program `tyCtxProgram O legsRP nslP tbP` on `(B, p)` returns the value of `tyCtxOf` given
in the statement. -/
theorem tyCtxProgram_run (B : List Unit) (p : MacroState) :
    (tyCtxProgram O legsRP nslP tbP).run (B, p) = tyCtxOf (respellState p) (tbP.run (B, respellState p))
      (legsRP.run (respellState p)) ((circleCutsProgram O).run (B, respellState p))
      (nslP.run (respellState p, legsRP.run (respellState p))) := by
  simp only [tyCtxProgram, rStProgram, rBP, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    respellStateProgram_run, mapWithProgram_run, entProgram_run, sCtxProgram_run, DerivedProg.ribbonLenProgram_run,
    freshRibbonProgram_run]
  rfl

/-- The variable offsets of the vertices in the tracking elimination of the respelled state. -/
def offsProgram : Program (List Unit × MacroState) (List (ℕ × ℕ)) circleInB (listBitEncoding (prodBitEncoding NB NB)) :=
  (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
    (rKtProgram P Q Xc letterP hletter ttP tbP))))

/-- **The program of the typing starts of the route** (Lemma 14.34), input `(bound, state)`: the typing starts
read off the context of the respelled state at the variable offsets of its tracking elimination. -/
def routeTypingMarksP : Program (List Unit × MacroState) (List ((ℕ × ℕ) × ℕ)) circleInB (listBitEncoding MarkB) :=
  (typingMarksTP listOneP).comp ((tyCtxProgram O legsRP nslP tbP).fanout (offsProgram P Q Xc letterP hletter ttP tbP))

/-- Running the route typing marks program returns the typing marks of the route. -/
theorem routeTypingMarksProgram_eq {lo : ℕ → Bool} (hlo : ∀ l, listOneP.run l = lo l) (B : List Unit) (p : MacroState) :
    (routeTypingMarksP P Q Xc letterP hletter O legsRP nslP ttP tbP listOneP).run (B, p) =
      typingMarksT lo (tyCtxOf (respellState p) (tbP.run (B, respellState p)) (legsRP.run (respellState p))
        ((circleCutsProgram O).run (B, respellState p)) (nslP.run (respellState p, legsRP.run (respellState p))))
        ((rKtProgram P Q Xc letterP hletter ttP tbP).run (B, p)).2.2.2.2 := by
  simp only [routeTypingMarksP, offsProgram, Program.comp_run, Program.fanout_run, projectSecond_run]
  rw [typingMarksTP_run listOneP hlo, tyCtxProgram_run]

/-- **The program of the typing starts on a family of states** (as `positionsFamilyProgram`), input `x`: the unary bound
`c · (size + 1)^e` of the input and the state of the input, then the typing starts of that state. -/
def routeTypingMarksFamilyProgram {Xi : Type} (enc : BitEncoding Xi) (stP : Program Xi MacroState enc macroStateBits)
    (c e : ℕ) : Program Xi (List ((ℕ × ℕ) × ℕ)) enc (listBitEncoding MarkB) :=
  (routeTypingMarksP P Q Xc letterP hletter O legsRP nslP ttP tbP listOneP).comp
    ((budgetProgram enc c e).fanout stP)

/-- Running the family of route typing marks programs returns the route typing marks. -/
theorem routeTypingMarksFamilyProgram_run {Xi : Type} (enc : BitEncoding Xi)
    (stP : Program Xi MacroState enc macroStateBits) (c e : ℕ) (x : Xi) :
    (routeTypingMarksFamilyProgram P Q Xc letterP hletter O legsRP nslP ttP tbP listOneP enc stP c e).run x =
      (routeTypingMarksP P Q Xc letterP hletter O legsRP nslP ttP tbP listOneP).run
        (List.replicate (c * (enc.size x + 1) ^ e) (), stP.run x) := by
  simp only [routeTypingMarksFamilyProgram, Program.comp_run, Program.fanout_run, budgetProgram_run]

end Program

/-! ## At the route -/

section Route

open SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.NativeOwner

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

open Classical in
/-- **The program of the typing starts of the route computes the typing starts of the compiled respelled terminal
state** (Lemma 14.34): at a terminal state of the route with the hypotheses of the positions of the route,
with a bound above the number of the cuts of its circles, with programs listing its free legs at which strands start,
the labels its nodes start (at the labels of the places of the drawing), its tracked tables and its tables of the
tracking elimination, the program computes the starts of the compiled respelled state with the typing starts of its
vertices. -/
theorem routeTypingMarksP_run {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hs : routeShapes X p) {K : Type} [Field K] [StarRing K]
    (X' : CompressedExpansion ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).signature) (T' : ReplayTable K)
    (hpos : ∀ a, 0 < ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).readerCount a)
    {b : ℕ} (P : NodeTablePrograms (routeTableSide X).NT b) (hb : 1 ≤ b)
    (Q : TrackW.NodeWindowPrograms (routeTableSide X).NT b) (letterP : Program (ℕ × Bool) ℕ PB NB)
    (hletter : ∀ x, letterP.run x = (X'.letterOf x).val)
    {I : OrbitIds (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (routeRail X)}
    (O : OrbitIdPrograms I) (legsRP : Program MacroState (List (CEnd × StartRep)) macroStateBits cERLB)
    (nslP : Program (MacroState × List (CEnd × StartRep)) (List StrandStart) (prodBitEncoding macroStateBits cERLB)
      (listBitEncoding sSB))
    (ttP : Program (List Unit × MacroState) TrackTables circleInB trackTablesBits)
    (tbP : Program (List Unit × MacroState) TrackNodeTables circleInB trackNodeTablesBits)
    (listOneP : Program ℕ Bool NB BB) (hL : ∀ l, listOneP.run l = (routeTableSide X).NT.listOne l)
    (B : List Unit)
    (hB : (circleCuts (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (routeRail X)
        (respellState p)).length ≤ B.length)
    (hlegs : ∀ s, s ∈ (legsRP.run (respellState p)).map Prod.fst ↔ LegStart (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (routeRail X)
      (respellState p) s)
    (hnsl : ∀ lab, (∃ y ∈ drawingStarts (respellState p), positionLabel (respellState p) y = some lab) →
      (lab ∈ nslP.run (respellState p, legsRP.run (respellState p)) ↔
        (routeDeco X p).NodeStarted (routeTableSide X).NT (respellState p) lab))
    (htt : ttP.run (B, respellState p) = tracksOf (routeTableSide X).NT (routeDeco X p) (respellState p))
    (htb : (tbP.run (B, respellState p)).Of X' (routeTableSide X).NT T' (routeDeco X p) hpos
      (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X) b
      (respellState p))
    (nodePorts : MacroState → MacroVertex → List (List AccTerm))
    (nodeTurns : MacroState → MacroVertex → List (ℕ × DecoSel ((routeDatumAt X (routeTyping X)).datum
      (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)) AccTerm))
    (nodeCarried : MacroState → MacroVertex → List (AccTerm × (ℕ × ℕ × Bool) × ℕ)) :
    (routeTypingMarksP P Q X' letterP hletter O legsRP nslP ttP tbP listOneP).run (B, p) =
      (finalM X' (routeTableSide X).NT T' (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
        (decoCapOf (routeTableSide X).NT (routeDeco X p)) (routeDeco X p).segsOf (routeDeco X p).entOf nodePorts
        nodeTurns nodeCarried (decoTypingNodeMarks (routeTableSide X).NT T' (routeDeco X p)) (respellState p)).2.1 := by
  rw [routeTypingMarksProgram_eq P Q X' letterP hletter O legsRP nslP ttP tbP listOneP hL B p,
    rKtProgram_run P Q X' letterP hletter ttP tbP hb B p htt htb]
  have hB0 := CutGraph.baseFacts_route X hT hprobes typed hlabels hLC
  have hcuts := circleCutsProgram_run O (routeRail_dual X) (circleTyped_of_segFacts hB0.segs hB0.once) hB
  exact typingMarksT_route hT hprobes typed hlabels hLC hs X' T' hpos b htb hlegs hcuts hnsl nodePorts nodeTurns
    nodeCarried

end Route

end SymPlGH.Record.Direct.CutGraph
